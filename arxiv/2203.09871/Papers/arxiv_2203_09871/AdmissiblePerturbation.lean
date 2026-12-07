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

public import Papers.arxiv_2203_09871.RegularSystem

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Duhamel Convolution, Ball's Weak-to-Mild Theorem, and Admissible Controller Outputs

Operator-theoretic foundations used in Sections 3 and 4 of Paunonen and Humaloja (2022),
*On Robust Regulation of PDEs: from Abstract Methods to PDE Controllers* (`arXiv:2203.09871v2`):
- **Duhamel integrals and Ball's weak-to-mild theorem**: equivalence of weak adjoint solutions
  against $D(G^*)$ and mild Duhamel trajectories for complex-linear $C_0$-semigroups on Hilbert
  spaces, yielding existence and uniqueness of mild/weak trajectories for `AbstractController`,
  `RegularLinearSystem`, and `PlantWithDisturbance`.
- **Bounded control channels**: `AdmissibleControlOperator.ofBounded` for distributed inputs
  $B_0 \in \mathcal{L}(W, X)$ on a regular linear system.
- **Admissible controller output operators and Weiss's regularity theorem (`[Wei94, Thm. 5.5]`)**:
  `AdmissibleControllerOutput`, its $\Lambda$-extension `lambdaExtension`, and $L^2_{\mathrm{loc}}$
  output regularity along mild controller trajectories.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Inner-Product Integral Helpers, AE Shift, and Duhamel Convolution -/

/-- Real-linear continuous functional $x \mapsto \langle x, w \rangle_{\mathbb{C}}$ on a complex
Hilbert space, used to commute Bochner integrals with the left slot of the inner product. -/
def innerLeftCLM {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] (w : Z) :
    Z →L[ℝ] ℂ :=
  (Complex.conjCLE.toContinuousLinearMap).comp ((innerSL ℂ w).restrictScalars ℝ)

@[simp]
theorem innerLeftCLM_apply {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (w x : Z) : innerLeftCLM w x = ⟪x, w⟫_ℂ := by
  simp [innerLeftCLM]

theorem integrable_inner_left {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {μ : Measure ℝ} {g : ℝ → Z} (hg : Integrable g μ) (w : Z) :
    Integrable (fun s ↦ ⟪g s, w⟫_ℂ) μ := by
  simpa only [innerLeftCLM_apply] using (innerLeftCLM w).integrable_comp hg

theorem inner_integral_left {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    [CompleteSpace Z] {μ : Measure ℝ} {g : ℝ → Z} (hg : Integrable g μ) (w : Z) :
    ⟪∫ s, g s ∂μ, w⟫_ℂ = ∫ s, ⟪g s, w⟫_ℂ ∂μ := by
  simpa only [innerLeftCLM_apply] using ((innerLeftCLM w).integral_comp_comm hg).symm

/-- Shifting an almost-everywhere property on $(0, \infty)$ forward by $\tau \ge 0$. -/
theorem ae_restrict_Ioi_shift {P : ℝ → Prop} {τ : ℝ} (hτ : 0 ≤ τ)
    (hP : ∀ᵐ t ∂(volume.restrict (Ioi 0)), P t) :
    ∀ᵐ s ∂(volume.restrict (Ioi 0)), P (s + τ) := by
  have h0 : volume {t : ℝ | ¬ (0 < t → P t)} = 0 :=
    ae_iff.mp (ae_imp_of_ae_restrict hP)
  obtain ⟨E, hsub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null h0
  have hpre_null : volume ((fun s : ℝ ↦ s + τ) ⁻¹' E) = 0 := by
    have hpre_meas : MeasurableSet ((fun s : ℝ ↦ s + τ) ⁻¹' E) :=
      hE_meas.preimage (measurable_id.add_const τ)
    rw [← lintegral_indicator_one hpre_meas]
    have heq : (∀ s : ℝ,
        ((fun r : ℝ ↦ r + τ) ⁻¹' E).indicator (1 : ℝ → ℝ≥0∞) s =
          E.indicator (1 : ℝ → ℝ≥0∞) (s + τ)) := fun _ ↦ rfl
    simp_rw [heq]
    rw [lintegral_add_right_eq_self (E.indicator (1 : ℝ → ℝ≥0∞)) τ,
      lintegral_indicator_one hE_meas]
    exact hE_null
  have hae_E : ∀ᵐ s ∂volume, s + τ ∉ E := by
    rw [ae_iff]
    simpa only [Set.preimage, not_not] using hpre_null
  filter_upwards [ae_restrict_of_ae hae_E, ae_restrict_mem measurableSet_Ioi] with s hsE hs_pos
  have hnot : ¬ ¬ (0 < s + τ → P (s + τ)) := fun hc ↦ hsE (hsub hc)
  exact (not_not.mp hnot) (by linarith [Set.mem_Ioi.mp hs_pos])

/-- Indicator truncation on $(0, t]$ preserves `MemL2Loc`. -/
theorem MemL2Loc.indicator_Ioc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemL2Loc f) (t : ℝ) : MemL2Loc (Set.indicator (Ioc 0 t) f) := by
  refine ⟨hf.1.indicator measurableSet_Ioc, fun T hT ↦ ?_⟩
  refine (hf.2 T hT).mono'
    ((hf.1.indicator measurableSet_Ioc).norm.pow 2 |>.mono_set Ioc_subset_Ioi_self) ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self f s) 2

/-- Cauchy–Schwarz on $(0, t]$: $\left(\int_{Ioc\ 0\ t} g(s)\,ds\right)^2 \le t \int_{Ioc\ 0\ t}
g(s)^2\,ds$ for any integrable $g : \mathbb{R} \to \mathbb{R}$ with $g^2$ integrable on $(0, t]$. -/
theorem sq_integral_Ioc_le_mul_integral_sq {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn g (Ioc 0 t) volume)
    (hg2 : IntegrableOn (fun s ↦ g s ^ 2) (Ioc 0 t) volume) :
    (∫ s in Ioc 0 t, g s) ^ 2 ≤ t * ∫ s in Ioc 0 t, g s ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · let m : ℝ := (∫ s in Ioc 0 t, g s) / t
    have hconst : IntegrableOn (fun _ : ℝ ↦ m ^ 2) (Ioc 0 t) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hlin : IntegrableOn (fun s ↦ 2 * m * g s) (Ioc 0 t) volume :=
      hg.const_mul (2 * m)
    have hnn : 0 ≤ ∫ s in Ioc 0 t, (g s - m) ^ 2 :=
      integral_nonneg fun s ↦ sq_nonneg (g s - m)
    have hexpand : (∫ s in Ioc 0 t, (g s - m) ^ 2) =
        (∫ s in Ioc 0 t, g s ^ 2) - 2 * m * (∫ s in Ioc 0 t, g s) + t * m ^ 2 := by
      have hdiff_int : IntegrableOn (fun s ↦ g s ^ 2 - 2 * m * g s) (Ioc 0 t) volume :=
        hg2.sub hlin
      have heq : (∫ s in Ioc 0 t, (g s - m) ^ 2) =
          ∫ s in Ioc 0 t, ((g s ^ 2 - 2 * m * g s) + m ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
      rw [heq, integral_add hdiff_int hconst, integral_sub hg2 hlin, integral_const_mul]
      have hm_int : (∫ _ in Ioc 0 t, m ^ 2) = t * m ^ 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht_pos.le, smul_eq_mul]
      rw [hm_int]
    have hm_mul : t * m = ∫ s in Ioc 0 t, g s := mul_div_cancel₀ _ ht_pos.ne'
    nlinarith [sq_nonneg m]

/-- Norm-squared Cauchy–Schwarz bound on $(0, t]$ for Bochner integrals of $L^2_{\mathrm{loc}}$
functions. -/
theorem norm_integral_Ioc_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MemL2Loc f) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ioc 0 t, f s‖ ^ 2 ≤ t * ∫ s in Ioc 0 t, ‖f s‖ ^ 2 := by
  have hint := hf.integrableOn ht
  have hnorm_le : ‖∫ s in Ioc 0 t, f s‖ ≤ ∫ s in Ioc 0 t, ‖f s‖ :=
    norm_integral_le_integral_norm f
  have hsq : ‖∫ s in Ioc 0 t, f s‖ ^ 2 ≤ (∫ s in Ioc 0 t, ‖f s‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact hsq.trans (sq_integral_Ioc_le_mul_integral_sq ht hint.norm (hf.integrableOn_norm_sq ht))

/-- Duhamel convolution $\int_{Ioc\ 0\ t} S(t - s) f(s)\,ds$ of a $C_0$-semigroup $S$ with an input
$f : \mathbb{R} \to Z$. -/
@[expose] def duhamelIntegral {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup Z) (f : ℝ → Z) (t : ℝ) : Z :=
  ∫ s in Ioc 0 t, S.realOperator (t - s) (f s)

theorem duhamelIntegral_def {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup Z) (f : ℝ → Z) (t : ℝ) :
    duhamelIntegral S f t = ∫ s in Ioc 0 t, S.realOperator (t - s) (f s) := rfl

section DuhamelProperties

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  (S : TauCeti.Semigroups.StronglyContinuousSemigroup Z)

omit [CompleteSpace Z] in
theorem duhamelIntegral_nonpos (f : ℝ → Z) {t : ℝ} (ht : t ≤ 0) :
    duhamelIntegral S f t = 0 := by
  simp [duhamelIntegral, Ioc_eq_empty (not_lt.mpr ht)]

omit [CompleteSpace Z] in
@[simp]
theorem duhamelIntegral_zero_time (f : ℝ → Z) : duhamelIntegral S f 0 = 0 :=
  duhamelIntegral_nonpos S f le_rfl

omit [CompleteSpace Z] in
theorem duhamelIntegral_congr {t : ℝ} {f1 f2 : ℝ → Z}
    (h : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), f1 s = f2 s) :
    duhamelIntegral S f1 t = duhamelIntegral S f2 t := by
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_imp_of_ae_restrict h] with s hs hst
  rw [hs hst]

/-- Joint continuity of $(r, z) \mapsto S(r) z$ on $\mathbb{R} \times Z$. -/
theorem continuous_realOperator_uncurry :
    Continuous (fun p : ℝ × Z ↦ S.realOperator p.1 p.2) :=
  continuousOn_univ.mp
    (S.continuousOn_realOperator_apply continuous_fst.continuousOn continuous_snd.continuousOn)

/-- Integrability of the Duhamel integrand $s \mapsto S(t - s) f(s)$ on $(0, t]$ for
$f \in L^2_{\mathrm{loc}}(0, \infty; Z)$. -/
theorem integrableOn_duhamel_integrand {f : ℝ → Z} (hf : MemL2Loc f) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Ioc 0 t) volume := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let B : ℝ := M * Real.exp (max ω 0 * t)
  have hint_f : IntegrableOn f (Ioc 0 t) volume := hf.integrableOn ht
  have h_ts : AEStronglyMeasurable (fun s : ℝ ↦ t - s) (volume.restrict (Ioc 0 t)) :=
    (continuous_const.sub continuous_id).aestronglyMeasurable
  have haesm : AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (f s))
      (volume.restrict (Ioc 0 t)) :=
    (continuous_realOperator_uncurry S).comp_aestronglyMeasurable
      (h_ts.prodMk hint_f.aestronglyMeasurable)
  refine (hint_f.norm.const_mul B).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hts_le : t - s ≤ t := by linarith [hs.1]
  calc ‖S.realOperator (t - s) (f s)‖
      ≤ ‖S.realOperator (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ B * ‖f s‖ :=
        mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le hts_nn hts_le)
          (norm_nonneg _)

theorem duhamelIntegral_add (t : ℝ) {f1 f2 : ℝ → Z} (hf1 : MemL2Loc f1) (hf2 : MemL2Loc f2) :
    duhamelIntegral S (fun s ↦ f1 s + f2 s) t =
      duhamelIntegral S f1 t + duhamelIntegral S f2 t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [duhamelIntegral_nonpos S _ ht]
  · dsimp only [duhamelIntegral]
    have heq : (fun s ↦ S.realOperator (t - s) (f1 s + f2 s)) =
        (fun s ↦ S.realOperator (t - s) (f1 s)) + (fun s ↦ S.realOperator (t - s) (f2 s)) :=
      funext fun s ↦ map_add _ _ _
    rw [heq]
    exact integral_add (integrableOn_duhamel_integrand S hf1 ht.le)
      (integrableOn_duhamel_integrand S hf2 ht.le)

omit [CompleteSpace Z] in
theorem duhamelIntegral_smul (hS : S.IsComplexLinear) (t : ℝ) (c : ℂ) (f : ℝ → Z) :
    duhamelIntegral S (fun s ↦ c • f s) t = c • duhamelIntegral S f t := by
  dsimp only [duhamelIntegral]
  have heq : (fun s ↦ S.realOperator (t - s) (c • f s)) =
      fun s ↦ c • S.realOperator (t - s) (f s) :=
    funext fun s ↦ hS.realOperator_map_smul (t - s) c (f s)
  rw [heq, integral_smul]

theorem duhamelIntegral_sub (hS : S.IsComplexLinear) (t : ℝ) {f1 f2 : ℝ → Z}
    (hf1 : MemL2Loc f1) (hf2 : MemL2Loc f2) :
    duhamelIntegral S (fun s ↦ f1 s - f2 s) t =
      duhamelIntegral S f1 t - duhamelIntegral S f2 t := by
  have hneg : duhamelIntegral S (fun s ↦ -f2 s) t = -duhamelIntegral S f2 t := by
    simpa only [neg_one_smul] using duhamelIntegral_smul S hS t (-1) f2
  simpa only [sub_eq_add_neg, hneg] using duhamelIntegral_add S t hf1 hf2.neg

/-- Cocycle property of `duhamelIntegral`. -/
theorem duhamelIntegral_cocycle {s t : ℝ} {f : ℝ → Z} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : MemL2Loc f) :
    duhamelIntegral S f (s + t) =
      S.realOperator s (duhamelIntegral S f t) + duhamelIntegral S (fun r ↦ f (r + t)) s := by
  have hint_st := integrableOn_duhamel_integrand S hf (add_nonneg hs ht)
  have h1 : IntervalIntegrable (fun r ↦ S.realOperator (s + t - r) (f r)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hint_st.mono_set (Ioc_subset_Ioc_right (by linarith))
  have h2 : IntervalIntegrable (fun r ↦ S.realOperator (s + t - r) (f r)) volume t (s + t) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hint_st.mono_set (Ioc_subset_Ioc ht le_rfl)
  dsimp only [duhamelIntegral]
  rw [← intervalIntegral.integral_of_le (add_nonneg hs ht),
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_of_le ht]
  congr 1
  · rw [← ContinuousLinearMap.integral_comp_comm (S.realOperator s)
      (integrableOn_duhamel_integrand S hf ht)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have htr : 0 ≤ t - r := sub_nonneg.mpr hr.2
    have harg : s + (t - r) = s + t - r := by ring
    rw [← harg, S.realOperator_add_apply s (t - r) hs htr (f r)]
  · have hsh := intervalIntegral.integral_comp_add_right
      (fun r ↦ S.realOperator (s + t - r) (f r)) t (a := 0) (b := s)
    rw [zero_add] at hsh
    rw [← hsh, intervalIntegral.integral_of_le hs]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    have harg : s + t - (r + t) = s - r := by ring
    rw [harg]

/-- Norm-squared bound on `duhamelIntegral` on $[0, T]$. -/
theorem duhamelIntegral_bound_of_le {T : ℝ} (hT : 0 ≤ T) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ {t : ℝ} {f : ℝ → Z}, 0 ≤ t → t ≤ T → MemL2Loc f →
      ‖duhamelIntegral S f t‖ ^ 2 ≤ C_T ^ 2 * ∫ s in Ioc 0 t, ‖f s‖ ^ 2 := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let B : ℝ := M * Real.exp (max ω 0 * T)
  have hB_nn : 0 ≤ B := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let C_T : ℝ := B * Real.sqrt T
  refine ⟨C_T, mul_nonneg hB_nn (Real.sqrt_nonneg T), fun {t f} ht htT hf ↦ ?_⟩
  have hint_du := integrableOn_duhamel_integrand S hf ht
  have hint_f := hf.integrableOn ht
  have hnorm1 : ‖duhamelIntegral S f t‖ ≤ B * ∫ s in Ioc 0 t, ‖f s‖ := by
    calc ‖duhamelIntegral S f t‖
        ≤ ∫ s in Ioc 0 t, ‖S.realOperator (t - s) (f s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t, B * ‖f s‖ := by
          refine integral_mono_ae hint_du.norm (hint_f.norm.const_mul B) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
          have hts_leT : t - s ≤ T := by linarith [hs.1]
          calc ‖S.realOperator (t - s) (f s)‖
              ≤ ‖S.realOperator (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ B * ‖f s‖ :=
                mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le hts_nn hts_leT)
                  (norm_nonneg _)
      _ = B * ∫ s in Ioc 0 t, ‖f s‖ := integral_const_mul _ _
  have hsq : ‖duhamelIntegral S f t‖ ^ 2 ≤ B ^ 2 * (∫ s in Ioc 0 t, ‖f s‖) ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
  have hCT_sq : C_T ^ 2 = B ^ 2 * T := by
    dsimp [C_T]; rw [mul_pow, Real.sq_sqrt hT]
  rw [hCT_sq]
  calc ‖duhamelIntegral S f t‖ ^ 2
      ≤ B ^ 2 * (t * ∫ s in Ioc 0 t, ‖f s‖ ^ 2) :=
        hsq.trans (mul_le_mul_of_nonneg_left
          (sq_integral_Ioc_le_mul_integral_sq ht hint_f.norm (hf.integrableOn_norm_sq ht))
          (sq_nonneg B))
    _ ≤ B ^ 2 * (T * ∫ s in Ioc 0 t, ‖f s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right htT (integral_nonneg fun _ ↦ sq_nonneg _))
          (sq_nonneg B)
    _ = (B ^ 2 * T) * ∫ s in Ioc 0 t, ‖f s‖ ^ 2 := by ring

/-- Unit-interval $L^2$ admissibility bound for `duhamelIntegral`. -/
theorem duhamelIntegral_bound_unit :
    ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ {t : ℝ} {f : ℝ → Z}, 0 ≤ t → t ≤ 1 → MemL2Loc f →
      ‖duhamelIntegral S f t‖ ^ 2 ≤ C_d ^ 2 * ∫ s in Ioc 0 t, ‖f s‖ ^ 2 :=
  duhamelIntegral_bound_of_le S zero_le_one

/-- Continuity of `duhamelIntegral S f` on $[0, \infty)$ for $f \in L^2_{\mathrm{loc}}$. -/
theorem duhamelIntegral_continuousOn {f : ℝ → Z} (hf : MemL2Loc f) :
    ContinuousOn (duhamelIntegral S f) (Ici 0) := by
  obtain ⟨C_d, hC_nn, hbound⟩ := duhamelIntegral_bound_unit S
  intro t0 ht0
  have hint_big : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume 0 (t0 + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Set.mem_Ici.mp ht0])).mpr
      (hf.2 (t0 + 1) (by linarith [Set.mem_Ici.mp ht0]))
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) (Icc 0 (t0 + 1)) := by
    simpa only [uIcc_of_le (by linarith [Set.mem_Ici.mp ht0] : (0 : ℝ) ≤ t0 + 1)] using
      intervalIntegral.continuousOn_primitive_interval' hint_big
        (left_mem_uIcc (a := (0 : ℝ)) (b := t0 + 1))
  rcases (Set.mem_Ici.mp ht0).eq_or_lt with rfl | ht0_pos
  · rw [ContinuousWithinAt, duhamelIntegral_zero_time, Metric.tendsto_nhds]
    intro ε hε
    have hc0 : ContinuousWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) (Icc 0 1) 0 := by
      have hmem0 : (0 : ℝ) ∈ Icc 0 (0 + 1) := ⟨le_rfl, by norm_num⟩
      simpa only [zero_add] using hprim_cont 0 hmem0
    have hc0' : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
      have h1 : nhdsWithin (0 : ℝ) (Ici 0) ≤ nhdsWithin 0 (Icc 0 1) :=
        nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr
          ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩)
      simpa only [intervalIntegral.integral_same] using hc0.tendsto.mono_left h1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      Metric.tendsto_nhds.mp hc0' ((ε / (C_d + 1)) ^ 2) (by positivity)] with t ht_nn ht_lt1 ht_int
    rw [dist_zero_right]
    rw [intervalIntegral.integral_of_le ht_nn, Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at ht_int
    have hb := hbound ht_nn ht_lt1.le hf
    have hsq : ‖duhamelIntegral S f t‖ ^ 2 < ε ^ 2 := by
      calc ‖duhamelIntegral S f t‖ ^ 2
          ≤ (C_d + 1) ^ 2 * ∫ s in Ioc 0 t, ‖f s‖ ^ 2 :=
            hb.trans (mul_le_mul_of_nonneg_right (by nlinarith)
              (integral_nonneg fun _ ↦ sq_nonneg _))
        _ < (C_d + 1) ^ 2 * (ε / (C_d + 1)) ^ 2 := mul_lt_mul_of_pos_left ht_int (by positivity)
        _ = ε ^ 2 := by field_simp [(by positivity : C_d + 1 ≠ 0)]
    nlinarith [norm_nonneg (duhamelIntegral S f t)]
  · apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_at_t0 : ContinuousAt (fun t ↦ ∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) t0 :=
      (hprim_cont t0 ⟨ht0_pos.le, by linarith⟩).continuousAt (Icc_mem_nhds ht0_pos (by linarith))
    let η : ℝ := (ε / (3 * (C_d + 1))) ^ 2 / 2
    obtain ⟨r0, hr0_pos, hr0_int⟩ :=
      Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hcont_at_t0.tendsto η (by positivity))
    let δ : ℝ := min (min (t0 / 2) (1 / 3)) (r0 / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
    have hδ_le_t0 : δ ≤ t0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_third : δ ≤ 1 / 3 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_lt_r0 : δ < r0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let a : ℝ := t0 - δ
    have ha_nn : 0 ≤ a := by dsimp [a]; linarith
    have ha_dist : dist a t0 < r0 := by
      rw [Real.dist_eq]; dsimp [a]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_r0
    have htail_small : ∀ {t : ℝ}, a ≤ t → t ≤ t0 + δ →
        ‖duhamelIntegral S (fun r ↦ f (r + a)) (t - a)‖ < ε / 3 := by
      intro t hta htt0
      have ht_dist : dist t t0 < r0 := by
        rw [Real.dist_eq, abs_lt]; constructor <;> dsimp [a] at hta <;> linarith
      have hsh : (∫ s in Ioc 0 (t - a), ‖f (s + a)‖ ^ 2) = ∫ s in a..t, ‖f s‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hta)]
        simpa only [zero_add, sub_add_cancel] using
          intervalIntegral.integral_comp_add_right (fun s ↦ ‖f s‖ ^ 2) a (a := 0) (b := t - a)
      have ha_sub : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume 0 a := by
        refine hint_big.mono_set ?_
        rw [uIcc_of_le ha_nn, uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)]
        exact Icc_subset_Icc le_rfl (by dsimp [a]; linarith)
      have hat_sub : IntervalIntegrable (fun s ↦ ‖f s‖ ^ 2) volume a t := by
        refine hint_big.mono_set ?_
        rw [uIcc_of_le hta, uIcc_of_le (by linarith : (0 : ℝ) ≤ t0 + 1)]
        exact Icc_subset_Icc ha_nn (by linarith)
      have hi : ∫ s in Ioc 0 (t - a), ‖f (s + a)‖ ^ 2 < (ε / (3 * (C_d + 1))) ^ 2 := by
        rw [hsh]
        have hdiff := intervalIntegral.integral_add_adjacent_intervals ha_sub hat_sub
        have h1 := hr0_int ht_dist
        have h2 := hr0_int ha_dist
        rw [Real.dist_eq] at h1 h2
        have habs1 := le_abs_self ((∫ s in (0 : ℝ)..t, ‖f s‖ ^ 2) - ∫ s in (0 : ℝ)..t0, ‖f s‖ ^ 2)
        have habs2 := neg_le_abs ((∫ s in (0 : ℝ)..a, ‖f s‖ ^ 2) - ∫ s in (0 : ℝ)..t0, ‖f s‖ ^ 2)
        dsimp [η] at h1 h2
        linarith
      have hb := hbound (sub_nonneg.mpr hta) (by dsimp [a]; linarith) (hf.shift ha_nn)
      have hsq : ‖duhamelIntegral S (fun r ↦ f (r + a)) (t - a)‖ ^ 2 < (ε / 3) ^ 2 := by
        calc ‖duhamelIntegral S (fun r ↦ f (r + a)) (t - a)‖ ^ 2
            ≤ (C_d + 1) ^ 2 * ∫ s in Ioc 0 (t - a), ‖f (s + a)‖ ^ 2 :=
              hb.trans (mul_le_mul_of_nonneg_right (by nlinarith)
                (integral_nonneg fun _ ↦ sq_nonneg _))
          _ < (C_d + 1) ^ 2 * (ε / (3 * (C_d + 1))) ^ 2 := mul_lt_mul_of_pos_left hi (by positivity)
          _ = (ε / 3) ^ 2 := by field_simp [(by positivity : C_d + 1 ≠ 0)]
      nlinarith [norm_nonneg (duhamelIntegral S (fun r ↦ f (r + a)) (t - a))]
    let za : Z := duhamelIntegral S f a
    have horb_cont : ContinuousAt (fun t : ℝ ↦ S.realOperator (t - a) za) t0 :=
      ((S.continuous_realOperator_apply za).comp
        (continuous_id.sub continuous_const)).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp horb_cont.tendsto (ε / 3) (by positivity),
      Ioo_mem_nhds (by dsimp [a]; linarith : a < t0) (by linarith : t0 < t0 + δ)] with t horb htI
    have hc1 := duhamelIntegral_cocycle S (sub_nonneg.mpr htI.1.le) ha_nn hf
    have hc2 := duhamelIntegral_cocycle S (by dsimp [a]; linarith : 0 ≤ t0 - a) ha_nn hf
    rw [sub_add_cancel] at hc1 hc2
    rw [dist_eq_norm, hc1, hc2]
    rw [dist_eq_norm] at horb
    have hsplit : (S.realOperator (t - a) za + duhamelIntegral S (fun r ↦ f (r + a)) (t - a)) -
        (S.realOperator (t0 - a) za + duhamelIntegral S (fun r ↦ f (r + a)) (t0 - a)) =
        (S.realOperator (t - a) za - S.realOperator (t0 - a) za) +
          (duhamelIntegral S (fun r ↦ f (r + a)) (t - a) -
            duhamelIntegral S (fun r ↦ f (r + a)) (t0 - a)) := by abel
    rw [hsplit]
    calc ‖(S.realOperator (t - a) za - S.realOperator (t0 - a) za) +
          (duhamelIntegral S (fun r ↦ f (r + a)) (t - a) -
            duhamelIntegral S (fun r ↦ f (r + a)) (t0 - a))‖
        ≤ ‖S.realOperator (t - a) za - S.realOperator (t0 - a) za‖ +
            ‖duhamelIntegral S (fun r ↦ f (r + a)) (t - a)‖ +
            ‖duhamelIntegral S (fun r ↦ f (r + a)) (t0 - a)‖ := by
          linarith [norm_add_le (S.realOperator (t - a) za - S.realOperator (t0 - a) za)
              (duhamelIntegral S (fun r ↦ f (r + a)) (t - a) -
                duhamelIntegral S (fun r ↦ f (r + a)) (t0 - a)),
            norm_sub_le (duhamelIntegral S (fun r ↦ f (r + a)) (t - a))
              (duhamelIntegral S (fun r ↦ f (r + a)) (t0 - a))]
      _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add (add_lt_add horb (htail_small htI.1.le htI.2.le))
            (htail_small (by dsimp [a]; linarith) (by linarith))
      _ = ε := by ring

/-- Weak integral identity for an unforced semigroup orbit $S(t) z_0$ against $\psi \in D(G^*)$. -/
theorem realOperator_weak (hS : S.IsComplexLinear) (z0 : Z) (t : ℝ)
    (psi : (S.complexGenerator hS).adjoint.domain) (ht : 0 ≤ t) :
    ⟪S.realOperator t z0 - z0, (psi : Z)⟫_ℂ =
      ∫ s in Ioc 0 t, ⟪S.realOperator s z0, (S.complexGenerator hS).adjoint psi⟫_ℂ := by
  have hmild := S.isMildSolution_realOperator z0
  have hmem_real := hmild.integral_mem_domain ht
  have hmap_real := hmild.map_integral_eq_sub ht
  have hmem_c : (∫ s in Ioc 0 t, S.realOperator s z0) ∈ (S.complexGenerator hS).domain := by
    rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff, ← S.generator_domain]
    exact hmem_real
  have hmap_c : S.complexGenerator hS ⟨∫ s in Ioc 0 t, S.realOperator s z0, hmem_c⟩ =
      S.realOperator t z0 - z0 := by
    rw [S.complexGenerator_apply hS]
    exact hmap_real
  have hdense : Dense ((S.complexGenerator hS).domain : Set Z) := by
    rw [S.complexGenerator_domain hS]
    exact S.dense_complexDomain hS
  have hadj := LinearPMap.adjoint_isFormalAdjoint hdense psi
    ⟨∫ s in Ioc 0 t, S.realOperator s z0, hmem_c⟩
  have hconj := congrArg (starRingEnd ℂ) hadj
  simp only [inner_conj_symm] at hconj
  rw [← hmap_c, ← hconj]
  have hint_orb : IntegrableOn (fun s ↦ S.realOperator s z0) (Ioc 0 t) volume :=
    ((S.realOperator_continuousOn_Ici z0 |>.mono Icc_subset_Ici_self).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  exact inner_integral_left hint_orb _

/-- Weak integral identity for `duhamelIntegral S f` against $\psi \in D(G^*)$. -/
theorem duhamelIntegral_weak (hS : S.IsComplexLinear) {f : ℝ → Z} (hf : MemL2Loc f)
    (t : ℝ) (psi : (S.complexGenerator hS).adjoint.domain) (ht : 0 ≤ t) :
    ⟪duhamelIntegral S f t, (psi : Z)⟫_ℂ =
      ∫ s in Ioc 0 t,
        (⟪duhamelIntegral S f s, (S.complexGenerator hS).adjoint psi⟫_ℂ + ⟪f s, (psi : Z)⟫_ℂ) := by
  let G := S.complexGenerator hS
  let g_adj : Z := G.adjoint psi
  have hcont_du : ContinuousOn (duhamelIntegral S f) (Ici 0) := duhamelIntegral_continuousOn S hf
  have hint_du : IntegrableOn (duhamelIntegral S f) (Ioc 0 t) volume :=
    ((hcont_du.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_term1 : IntegrableOn (fun s ↦ ⟪duhamelIntegral S f s, g_adj⟫_ℂ) (Ioc 0 t) volume :=
    integrable_inner_left hint_du g_adj
  have hint_term2 : IntegrableOn (fun s ↦ ⟪f s, (psi : Z)⟫_ℂ) (Ioc 0 t) volume :=
    integrable_inner_left (hf.integrableOn ht) (psi : Z)
  change ⟪duhamelIntegral S f t, (psi : Z)⟫_ℂ =
    ∫ s in Ioc 0 t, (⟪duhamelIntegral S f s, g_adj⟫_ℂ + ⟪f s, (psi : Z)⟫_ℂ)
  rw [integral_add hint_term1 hint_term2]
  let μt : Measure ℝ := volume.restrict (Ioc 0 t)
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have htri_meas : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  let K0 : ℝ × ℝ → ℂ := fun p ↦ ⟪S.realOperator (p.1 - p.2) (f p.2), g_adj⟫_ℂ
  let K2 : ℝ → ℝ → ℂ := fun s r ↦ tri.indicator K0 (s, r)
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let B : ℝ := M * Real.exp (max ω 0 * t)
  have hK0_aesm : AEStronglyMeasurable K0 (μt.prod μt) := by
    have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2) (μt.prod μt) :=
      (hf.integrableOn ht).aestronglyMeasurable.comp_snd
    have hdiff : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 - p.2) (μt.prod μt) :=
      (continuous_fst.sub continuous_snd).aestronglyMeasurable
    have horb := (continuous_realOperator_uncurry S).comp_aestronglyMeasurable (hdiff.prodMk hf2)
    have hcomp := (innerLeftCLM g_adj).continuous.comp_aestronglyMeasurable horb
    exact hcomp.congr (Eventually.of_forall fun p ↦ by simp [K0])
  have hK_aesm : AEStronglyMeasurable (Function.uncurry K2) (μt.prod μt) :=
    hK0_aesm.indicator htri_meas
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ (B * ‖g_adj‖) * ‖f p.2‖) (μt.prod μt) := by
    have h1 : Integrable (fun _ : ℝ ↦ B * ‖g_adj‖) μt :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    exact h1.mul_prod (hf.integrableOn ht).norm
  have hK_int : Integrable (Function.uncurry K2) (μt.prod μt) := by
    refine hdom_prod.mono' hK_aesm ?_
    have hp1 : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), p.1 ∈ Ioc 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioc)
    have hp2 : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), p.2 ∈ Ioc 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp1, hp2] with p hp_fst hp_snd
    change ‖tri.indicator K0 p‖ ≤ _
    by_cases hle : p ∈ tri
    · rw [Set.indicator_of_mem hle K0]
      dsimp only [K0]
      have hnn : 0 ≤ p.1 - p.2 := sub_nonneg.mpr hle
      have hle_t : p.1 - p.2 ≤ t := by linarith [hp_fst.2, hp_snd.1]
      calc ‖⟪S.realOperator (p.1 - p.2) (f p.2), g_adj⟫_ℂ‖
          ≤ ‖S.realOperator (p.1 - p.2) (f p.2)‖ * ‖g_adj‖ := norm_inner_le_norm _ _
        _ ≤ (‖S.realOperator (p.1 - p.2)‖ * ‖f p.2‖) * ‖g_adj‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (B * ‖f p.2‖) * ‖g_adj‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le hnn hle_t)
                (norm_nonneg _))
              (norm_nonneg _)
        _ = (B * ‖g_adj‖) * ‖f p.2‖ := by ring
    · rw [Set.indicator_of_notMem hle K0, norm_zero]
      exact mul_nonneg (mul_nonneg
        (mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)) (norm_nonneg _))
        (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap (f := K2) hK_int
  have hlhs_eq : (∫ s in Ioc 0 t, ⟪duhamelIntegral S f s, g_adj⟫_ℂ) =
      ∫ s, (∫ r, K2 s r ∂μt) ∂μt := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [duhamelIntegral, inner_integral_left (integrableOn_duhamel_integrand S hf hs.1.le)]
    have hset : Ioc 0 t ∩ Iic s = Ioc 0 s := by
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨hr0, _⟩, hrs⟩ ↦ ⟨hr0, hrs⟩, fun ⟨hr0, hrs⟩ ↦ ⟨⟨hr0, hrs.trans hs.2⟩, hrs⟩⟩
    have hind : (∫ r, K2 s r ∂μt) =
        ∫ r in Ioc 0 t ∩ Iic s, ⟪S.realOperator (s - r) (f r), g_adj⟫_ℂ := by
      have h_eq : ∀ r : ℝ, K2 s r =
          (Iic s).indicator (fun r ↦ ⟪S.realOperator (s - r) (f r), g_adj⟫_ℂ) r := fun _ ↦ rfl
      simp_rw [h_eq]
      rw [integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, inter_comm]
    rw [hind, hset]
  have hrhs_eq : (∫ r, (∫ s, K2 s r ∂μt) ∂μt) =
      ∫ r in Ioc 0 t, (⟪S.realOperator (t - r) (f r), (psi : Z)⟫_ℂ - ⟪f r, (psi : Z)⟫_ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hset : Ioc 0 t ∩ Ici r = Icc r t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, hst⟩, hrs⟩ ↦ ⟨hrs, hst⟩,
        fun ⟨hrs, hst⟩ ↦ ⟨⟨lt_of_lt_of_le hr.1 hrs, hst⟩, hrs⟩⟩
    have hind : (∫ s, K2 s r ∂μt) =
        ∫ s in Ioc 0 t ∩ Ici r, ⟪S.realOperator (s - r) (f r), g_adj⟫_ℂ := by
      have h_eq : ∀ s : ℝ, K2 s r =
          (Ici r).indicator (fun s ↦ ⟪S.realOperator (s - r) (f r), g_adj⟫_ℂ) s := fun _ ↦ rfl
      simp_rw [h_eq]
      rw [integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, inter_comm]
    rw [hind, hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.2]
    have hsh := intervalIntegral.integral_comp_add_right
      (fun s ↦ ⟪S.realOperator (s - r) (f r), g_adj⟫_ℂ) r (a := 0) (b := t - r)
    rw [zero_add, sub_add_cancel] at hsh
    rw [← hsh, intervalIntegral.integral_of_le (sub_nonneg.mpr hr.2)]
    have hcongr : (∫ u in Ioc 0 (t - r), ⟪S.realOperator (u + r - r) (f r), g_adj⟫_ℂ) =
        ∫ u in Ioc 0 (t - r), ⟪S.realOperator u (f r), g_adj⟫_ℂ :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [add_sub_cancel_right]
    rw [hcongr, ← realOperator_weak S hS (f r) (t - r) psi (sub_nonneg.mpr hr.2), inner_sub_left]
  rw [hlhs_eq, hswap, hrhs_eq]
  have hint_orb_f : IntegrableOn (fun r ↦ ⟪S.realOperator (t - r) (f r), (psi : Z)⟫_ℂ)
      (Ioc 0 t) volume :=
    integrable_inner_left (integrableOn_duhamel_integrand S hf ht) (psi : Z)
  rw [integral_sub hint_orb_f hint_term2, sub_add_cancel, duhamelIntegral,
    inner_integral_left (integrableOn_duhamel_integrand S hf ht)]

end DuhamelProperties

/-! ### 2. Ball's Weak-to-Mild Theorem and Trajectory Uniqueness -/

section BallsTheorem

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  (S : TauCeti.Semigroups.StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear)

/-- **Ball's integrated domain identity**: if $z \in C([0, \infty); Z)$ satisfies $z(0) = z_0$ and
$\langle z(t) - z_0, \psi \rangle = \int_0^t (\langle z(s), G^* \psi \rangle +
\langle f(s), \psi \rangle)\,ds$ for all $\psi \in D(G^*)$, then for all $t \ge 0$,
$\int_{Ioc\ 0\ t} z(s)\,ds \in D(G)$ and
$G\left(\int_{Ioc\ 0\ t} z(s)\,ds\right) = z(t) - z_0 - \int_{Ioc\ 0\ t} f(s)\,ds$. -/
theorem integral_mem_domain_of_weak {z0 : Z} {z f : ℝ → Z}
    (hz_cont : ContinuousOn z (Ici 0)) (hf : MemL2Loc f)
    (hweak : ∀ (t : ℝ) (psi : (S.complexGenerator hS).adjoint.domain), 0 ≤ t →
      ⟪z t - z0, (psi : Z)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪z s, (S.complexGenerator hS).adjoint psi⟫_ℂ + ⟪f s, (psi : Z)⟫_ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ hmem : (∫ s in Ioc 0 t, z s) ∈ (S.complexGenerator hS).domain,
      S.complexGenerator hS ⟨∫ s in Ioc 0 t, z s, hmem⟩ =
        z t - z0 - ∫ s in Ioc 0 t, f s := by
  let G := S.complexGenerator hS
  have hdense : Dense (G.domain : Set Z) := by
    dsimp [G]
    rw [S.complexGenerator_domain hS]
    exact S.dense_complexDomain hS
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let lam : ℝ := max ω 0 + 1
  have hlam : ω < ((lam : ℂ)).re := by simp [lam]; linarith [le_max_left ω 0]
  have hres : (lam : ℂ) ∈ LinearPMap.resolventSet G :=
    S.mem_resolventSet_complexGenerator hS hb hlam
  let Rlam : Z →L[ℂ] Z := LinearPMap.resolvent G (lam : ℂ)
  let Radj : Z →L[ℂ] Z := Rlam.adjoint
  have hRadj_dom : ∀ y : Z, ∃ hmem : Radj y ∈ G.adjoint.domain,
      G.adjoint ⟨Radj y, hmem⟩ = (lam : ℂ) • Radj y - y := by
    intro y
    have hrel : ∀ w : G.domain, ⟪(lam : ℂ) • Radj y - y, (w : Z)⟫_ℂ = ⟪Radj y, G w⟫_ℂ := by
      intro w
      have hleft := LinearPMap.resolvent_smul_sub_apply hres w
      rw [map_sub, map_smul] at hleft
      have hRw : Rlam (G w) = (lam : ℂ) • Rlam (w : Z) - (w : Z) :=
        eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp hleft).symm
      calc ⟪(lam : ℂ) • Radj y - y, (w : Z)⟫_ℂ
          = (lam : ℂ) * ⟪Radj y, (w : Z)⟫_ℂ - ⟪y, (w : Z)⟫_ℂ := by
            rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
        _ = (lam : ℂ) * ⟪y, Rlam (w : Z)⟫_ℂ - ⟪y, (w : Z)⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪y, (lam : ℂ) • Rlam (w : Z) - (w : Z)⟫_ℂ := by
            rw [inner_sub_right, inner_smul_right]
        _ = ⟪y, Rlam (G w)⟫_ℂ := by rw [hRw]
        _ = ⟪Radj y, G w⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left Rlam (G w) y).symm
    have hmem : Radj y ∈ G.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists (Radj y) ⟨(lam : ℂ) • Radj y - y, hrel⟩
    exact ⟨hmem, LinearPMap.adjoint_apply_eq hdense ⟨Radj y, hmem⟩ hrel⟩
  let W : Z := ∫ s in Ioc 0 t, z s
  let F : Z := ∫ s in Ioc 0 t, f s
  have hint_z : IntegrableOn z (Ioc 0 t) volume :=
    ((hz_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_f : IntegrableOn f (Ioc 0 t) volume := hf.integrableOn ht
  have hW_eq : W = Rlam ((lam : ℂ) • W - (z t - z0) + F) := by
    refine ext_inner_right ℂ fun y ↦ ?_
    obtain ⟨hmem_y, happly_y⟩ := hRadj_dom y
    have hw := hweak t ⟨Radj y, hmem_y⟩ ht
    change ⟪z t - z0, Radj y⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪z s, G.adjoint ⟨Radj y, hmem_y⟩⟫_ℂ + ⟪f s, Radj y⟫_ℂ) at hw
    rw [integral_add (integrable_inner_left hint_z _) (integrable_inner_left hint_f _),
      ← inner_integral_left hint_z _, ← inner_integral_left hint_f _, happly_y] at hw
    change ⟪z t - z0, Radj y⟫_ℂ = ⟪W, (lam : ℂ) • Radj y - y⟫_ℂ + ⟪F, Radj y⟫_ℂ at hw
    rw [inner_sub_right, inner_smul_right] at hw
    have hWy : ⟪W, y⟫_ℂ = (lam : ℂ) * ⟪W, Radj y⟫_ℂ - ⟪z t - z0, Radj y⟫_ℂ + ⟪F, Radj y⟫_ℂ := by
      linear_combination hw
    rw [hWy, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← Complex.conj_ofReal lam, ← inner_smul_left,
      ← inner_sub_left, ← inner_add_left, ← map_smul, ← map_sub, ← map_add,
      Complex.conj_ofReal]
  have hmem_W : W ∈ G.domain := hW_eq ▸ LinearPMap.resolvent_mem_domain hres _
  refine ⟨hmem_W, ?_⟩
  have happly_R := LinearPMap.apply_resolvent hres ((lam : ℂ) • W - (z t - z0) + F)
  have hsub_eq : (⟨W, hmem_W⟩ : G.domain) =
      ⟨Rlam ((lam : ℂ) • W - (z t - z0) + F),
        LinearPMap.resolvent_mem_domain hres _⟩ := Subtype.ext hW_eq
  rw [hsub_eq, happly_R, ← hW_eq]
  abel

/-- **Ball's weak-to-mild uniqueness theorem**: any continuous weak solution against $D(G^*)$ on
$[0, \infty)$ coincides with the mild Duhamel trajectory $S(t) z_0 + \int_0^t S(t - s) f(s)\,ds$. -/
theorem weak_solution_eq_duhamel {z0 : Z} {z f : ℝ → Z}
    (hz_cont : ContinuousOn z (Ici 0)) (hz0 : z 0 = z0) (hf : MemL2Loc f)
    (hweak : ∀ (t : ℝ) (psi : (S.complexGenerator hS).adjoint.domain), 0 ≤ t →
      ⟪z t - z0, (psi : Z)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪z s, (S.complexGenerator hS).adjoint psi⟫_ℂ + ⟪f s, (psi : Z)⟫_ℂ)) :
    EqOn z (fun t ↦ S.realOperator t z0 + duhamelIntegral S f t) (Ici 0) := by
  let zm : ℝ → Z := fun t ↦ S.realOperator t z0 + duhamelIntegral S f t
  let d : ℝ → Z := fun t ↦ z t - zm t
  have hzm_cont : ContinuousOn zm (Ici 0) :=
    (S.realOperator_continuousOn_Ici z0).add (duhamelIntegral_continuousOn S hf)
  have hd_cont : ContinuousOn d (Ici 0) := hz_cont.sub hzm_cont
  have hd0 : d 0 = 0 := by simp [d, zm, hz0]
  have hd_weak : ∀ (t : ℝ) (psi : (S.complexGenerator hS).adjoint.domain), 0 ≤ t →
      ⟪d t - 0, (psi : Z)⟫_ℂ =
        ∫ s in Ioc 0 t,
          (⟪d s, (S.complexGenerator hS).adjoint psi⟫_ℂ + ⟪(0 : Z), (psi : Z)⟫_ℂ) := by
    intro t psi ht
    have h1 := hweak t psi ht
    have h2 := realOperator_weak S hS z0 t psi ht
    have h3 := duhamelIntegral_weak S hS hf t psi ht
    have hint_z : IntegrableOn z (Ioc 0 t) volume :=
      ((hz_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint_orb : IntegrableOn (fun s ↦ S.realOperator s z0) (Ioc 0 t) volume :=
      ((S.realOperator_continuousOn_Ici z0 |>.mono Icc_subset_Ici_self).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_du : IntegrableOn (duhamelIntegral S f) (Ioc 0 t) volume :=
      ((duhamelIntegral_continuousOn S hf |>.mono Icc_subset_Ici_self).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_f : IntegrableOn f (Ioc 0 t) volume := hf.integrableOn ht
    let g_adj : Z := (S.complexGenerator hS).adjoint psi
    change ⟪z t - z0, (psi : Z)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪z s, g_adj⟫_ℂ + ⟪f s, (psi : Z)⟫_ℂ) at h1
    change ⟪duhamelIntegral S f t, (psi : Z)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪duhamelIntegral S f s, g_adj⟫_ℂ + ⟪f s, (psi : Z)⟫_ℂ) at h3
    rw [integral_add (integrable_inner_left hint_z g_adj)
      (integrable_inner_left hint_f (psi : Z))] at h1
    rw [integral_add (integrable_inner_left hint_du g_adj)
      (integrable_inner_left hint_f (psi : Z))] at h3
    simp only [sub_zero, inner_zero_left, add_zero]
    have hsub_lhs : d t = (z t - z0) - (S.realOperator t z0 - z0) - duhamelIntegral S f t := by
      dsimp [d, zm]; abel
    have hsub_rhs : (∫ s in Ioc 0 t, ⟪d s, g_adj⟫_ℂ) =
        (∫ s in Ioc 0 t, ⟪z s, g_adj⟫_ℂ) -
          (∫ s in Ioc 0 t, ⟪S.realOperator s z0, g_adj⟫_ℂ) -
          (∫ s in Ioc 0 t, ⟪duhamelIntegral S f s, g_adj⟫_ℂ) := by
      have h12_int : IntegrableOn (fun s ↦ ⟪z s, g_adj⟫_ℂ - ⟪S.realOperator s z0, g_adj⟫_ℂ)
          (Ioc 0 t) volume :=
        (integrable_inner_left hint_z g_adj).sub (integrable_inner_left hint_orb g_adj)
      have heq : (∫ s in Ioc 0 t, ⟪d s, g_adj⟫_ℂ) =
          ∫ s in Ioc 0 t, ((⟪z s, g_adj⟫_ℂ - ⟪S.realOperator s z0, g_adj⟫_ℂ) -
            ⟪duhamelIntegral S f s, g_adj⟫_ℂ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          dsimp [d, zm]; rw [inner_sub_left, inner_add_left]; ring
      rw [heq, integral_sub h12_int (integrable_inner_left hint_du g_adj),
        integral_sub (integrable_inner_left hint_z g_adj) (integrable_inner_left hint_orb g_adj)]
    change ⟪d t, (psi : Z)⟫_ℂ = ∫ s in Ioc 0 t, ⟪d s, g_adj⟫_ℂ
    rw [hsub_lhs, inner_sub_left, inner_sub_left, hsub_rhs]
    linear_combination h1 - h2 - h3
  have hd_mild : TauCeti.Semigroups.IsMildSolution S.generator 0 d := by
    rw [TauCeti.Semigroups.isMildSolution_iff]
    refine ⟨inferInstance, hd_cont, hd0, fun t ht ↦ ?_⟩
    obtain ⟨hmem_c, hmap_c⟩ := integral_mem_domain_of_weak S hS hd_cont MemL2Loc.zero hd_weak ht
    rw [integral_zero, sub_zero, sub_zero] at hmap_c
    have hmem_r : (∫ s in Ioc 0 t, d s) ∈ S.generator.domain := by
      have hc := hmem_c
      rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain] at hc
      exact hc
    refine ⟨hmem_r, ?_⟩
    rw [S.complexGenerator_apply hS] at hmap_c
    simpa only [sub_zero] using hmap_c
  have hzero_mild : TauCeti.Semigroups.IsMildSolution S.generator 0 (fun _ ↦ (0 : Z)) := by
    simpa only [map_zero] using S.isMildSolution_realOperator 0
  have heq0 := TauCeti.Semigroups.IsMildSolution.unique hd_mild hzero_mild
  intro t ht
  exact sub_eq_zero.mp (heq0 ht)

end BallsTheorem

/-! ### 3. Trajectory Existence & Uniqueness for Controllers, Plants, and Bounded Channels -/

namespace AbstractController

variable {Z U Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (ctrl : AbstractController Z U Y)

theorem mildState_eq_duhamel (z0 : Z) (e : ℝ → Y) (t : ℝ) :
    ctrl.mildState z0 e t =
      ctrl.semigroup.realOperator t z0 +
        duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t :=
  rfl

/-- `ctrl.mildState z0 e` is continuous on $[0, \infty)$ for every $e \in L^2_{\mathrm{loc}}$. -/
theorem continuousOn_mildState (z0 : Z) {e : ℝ → Y} (he : MemL2Loc e) :
    ContinuousOn (ctrl.mildState z0 e) (Ici 0) :=
  (ctrl.semigroup.realOperator_continuousOn_Ici z0).add
    (duhamelIntegral_continuousOn ctrl.semigroup (he.comp_clm ctrl.inputOp))

/-- `ctrl.mildState z0 e` satisfies `IsControllerTrajectory z0 e`. -/
theorem isControllerTrajectory_mildState (z0 : Z) {e : ℝ → Y} (he : MemL2Loc e) :
    ctrl.IsControllerTrajectory z0 e (ctrl.mildState z0 e) := by
  refine ⟨he, ctrl.continuousOn_mildState z0 he, ?_, fun t psi ht ↦ ?_⟩
  · simp [AbstractController.mildState_def]
  · dsimp only [AbstractController.generator_def] at psi ⊢
    have h1 := realOperator_weak ctrl.semigroup ctrl.isComplexLinear z0 t psi ht
    have h2 := duhamelIntegral_weak ctrl.semigroup ctrl.isComplexLinear
      (he.comp_clm ctrl.inputOp) t psi ht
    let g_adj : Z := (ctrl.semigroup.complexGenerator ctrl.isComplexLinear).adjoint psi
    have hint_orb : IntegrableOn (fun s ↦ ctrl.semigroup.realOperator s z0) (Ioc 0 t) volume :=
      ((ctrl.semigroup.realOperator_continuousOn_Ici z0 |>.mono Icc_subset_Ici_self
        ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_du : IntegrableOn
        (duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s))) (Ioc 0 t) volume :=
      ((duhamelIntegral_continuousOn ctrl.semigroup (he.comp_clm ctrl.inputOp) |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_f : IntegrableOn (fun s ↦ ctrl.inputOp (e s)) (Ioc 0 t) volume :=
      (he.comp_clm ctrl.inputOp).integrableOn ht
    change ⟪duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (e r)) t, (psi : Z)⟫_ℂ =
      ∫ s in Ioc 0 t,
        (⟪duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (e r)) s, g_adj⟫_ℂ +
          ⟪ctrl.inputOp (e s), (psi : Z)⟫_ℂ) at h2
    rw [integral_add (integrable_inner_left hint_du g_adj)
      (integrable_inner_left hint_f (psi : Z))] at h2
    have hlhs : ctrl.mildState z0 e t - z0 =
        (ctrl.semigroup.realOperator t z0 - z0) +
          duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (e s)) t := by
      rw [ctrl.mildState_eq_duhamel]; abel
    have hrhs : (∫ s in Ioc 0 t,
          (⟪ctrl.mildState z0 e s, g_adj⟫_ℂ + ⟪ctrl.inputOp (e s), (psi : Z)⟫_ℂ)) =
        (∫ s in Ioc 0 t, ⟪ctrl.semigroup.realOperator s z0, g_adj⟫_ℂ) +
          (∫ s in Ioc 0 t,
            ⟪duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (e r)) s, g_adj⟫_ℂ) +
          (∫ s in Ioc 0 t, ⟪ctrl.inputOp (e s), (psi : Z)⟫_ℂ) := by
      have h12_int : IntegrableOn
          (fun s ↦ ⟪ctrl.semigroup.realOperator s z0, g_adj⟫_ℂ +
            ⟪duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (e r)) s, g_adj⟫_ℂ)
          (Ioc 0 t) volume :=
        (integrable_inner_left hint_orb g_adj).add (integrable_inner_left hint_du g_adj)
      have heq : (∫ s in Ioc 0 t,
            (⟪ctrl.mildState z0 e s, g_adj⟫_ℂ + ⟪ctrl.inputOp (e s), (psi : Z)⟫_ℂ)) =
          ∫ s in Ioc 0 t,
            ((⟪ctrl.semigroup.realOperator s z0, g_adj⟫_ℂ +
              ⟪duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (e r)) s, g_adj⟫_ℂ) +
              ⟪ctrl.inputOp (e s), (psi : Z)⟫_ℂ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          rw [ctrl.mildState_eq_duhamel, inner_add_left]
      rw [heq, integral_add h12_int (integrable_inner_left hint_f (psi : Z)),
        integral_add (integrable_inner_left hint_orb g_adj) (integrable_inner_left hint_du g_adj)]
    change ⟪ctrl.mildState z0 e t - z0, (psi : Z)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪ctrl.mildState z0 e s, g_adj⟫_ℂ + ⟪ctrl.inputOp (e s), (psi : Z)⟫_ℂ)
    rw [hlhs, inner_add_left, hrhs]
    linear_combination h1 + h2

/-- Any controller trajectory agrees with `ctrl.mildState z0 e` on $[0, \infty)$. -/
theorem eq_mildState_of_isControllerTrajectory {z0 : Z} {e : ℝ → Y} {z : ℝ → Z}
    (hz : ctrl.IsControllerTrajectory z0 e z) :
    EqOn z (ctrl.mildState z0 e) (Ici 0) :=
  weak_solution_eq_duhamel ctrl.semigroup ctrl.isComplexLinear hz.2.1 hz.2.2.1
    (hz.1.comp_clm ctrl.inputOp) hz.2.2.2

/-- Integrated generator identity for any controller trajectory:
$\int_{Ioc\ 0\ t} z(s)\,ds \in D(\mathcal{G}_1)$ and
$\mathcal{G}_1\left(\int_{Ioc\ 0\ t} z(s)\,ds\right) = z(t) - z_0 -
\int_{Ioc\ 0\ t} \mathcal{G}_2 e(s)\,ds$. -/
theorem integral_mem_generator_domain_of_isControllerTrajectory {z0 : Z} {e : ℝ → Y} {z : ℝ → Z}
    (hz : ctrl.IsControllerTrajectory z0 e z) {t : ℝ} (ht : 0 ≤ t) :
    ∃ hmem : (∫ s in Ioc 0 t, z s) ∈ ctrl.generator.domain,
      ctrl.generator ⟨∫ s in Ioc 0 t, z s, hmem⟩ =
        z t - z0 - ∫ s in Ioc 0 t, ctrl.inputOp (e s) :=
  integral_mem_domain_of_weak ctrl.semigroup ctrl.isComplexLinear hz.2.1
    (hz.1.comp_clm ctrl.inputOp) hz.2.2.2 ht

end AbstractController

namespace PlantWithDisturbance

variable {X U U_d Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (plant : PlantWithDisturbance X U U_d Y)

/-- Existence of a plant trajectory `(plantState x0 u w_dist, y)` for any $x_0 \in X$,
$u \in L^2_{\mathrm{loc}}(0, \infty; U)$, and $w_{\mathrm{dist}} \in L^2_{\mathrm{loc}}(0, \infty;
U_d)$. -/
theorem exists_isPlantTrajectory (x0 : X) {u : ℝ → U} {w_dist : ℝ → U_d}
    (hu : MemL2Loc u) (hw : MemL2Loc w_dist) :
    ∃ y : ℝ → Y, plant.IsPlantTrajectory x0 u w_dist (plant.plantState x0 u w_dist) y := by
  obtain ⟨_, _, hunf⟩ := plant.unforced_obs_l2
  obtain ⟨y0, hy0_l2, hy0_ae, _⟩ := hunf x0
  obtain ⟨_, _, hctrl_io⟩ := plant.controlChannel.traj_obs_l2
  obtain ⟨yu, hyu_l2, hyu_ae, _⟩ := hctrl_io hu
  obtain ⟨_, _, hdist_io⟩ := plant.distChannel.traj_obs_l2
  obtain ⟨yd, hyd_l2, hyd_ae, _⟩ := hdist_io hw
  refine ⟨fun t ↦ y0 t + yu t + yd t, hu, hw, ?_, ?_, ?_, (hy0_l2.add hyu_l2).add hyd_l2, ?_⟩
  · exact ((plant.semigroup.realOperator_continuousOn_Ici x0).add
      (plant.controlChannel.inputMap_continuousOn hu)).add
      (plant.distChannel.inputMap_continuousOn hw)
  · simp [PlantWithDisturbance.plantState_def]
  · intro t phi ht
    have h1 := realOperator_weak plant.semigroup plant.isComplexLinear x0 t phi ht
    have h2 := plant.controlChannel.inputMap_weak hu t phi ht
    have h3 := plant.distChannel.inputMap_weak hw t phi ht
    rw [plant.controlChannel_adj_eq] at h2
    rw [plant.distChannel_adj_eq] at h3
    let g_adj : X := plant.generator.adjoint phi
    have hint0 : IntegrableOn (fun s ↦ plant.semigroup.realOperator s x0) (Ioc 0 t) volume :=
      ((plant.semigroup.realOperator_continuousOn_Ici x0 |>.mono Icc_subset_Ici_self
        ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint1 : IntegrableOn (fun s ↦ plant.controlChannel.inputMap s u) (Ioc 0 t) volume :=
      ((plant.controlChannel.inputMap_continuousOn hu |>.mono Icc_subset_Ici_self
        ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun s ↦ plant.distChannel.inputMap s w_dist) (Ioc 0 t) volume :=
      ((plant.distChannel.inputMap_continuousOn hw |>.mono Icc_subset_Ici_self
        ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_u : IntegrableOn (fun s ↦ ⟪u s, plant.controlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      integrable_inner_left (hu.integrableOn ht) _
    have hint_w : IntegrableOn (fun s ↦ ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      integrable_inner_left (hw.integrableOn ht) _
    change ⟪plant.semigroup.realOperator t x0 - x0, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, ⟪plant.semigroup.realOperator s x0, g_adj⟫_ℂ at h1
    change ⟪plant.controlChannel.inputMap t u, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪plant.controlChannel.inputMap s u, g_adj⟫_ℂ +
        ⟪u s, plant.controlAdj phi⟫_ℂ) at h2
    change ⟪plant.distChannel.inputMap t w_dist, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪plant.distChannel.inputMap s w_dist, g_adj⟫_ℂ +
        ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) at h3
    rw [integral_add (integrable_inner_left hint1 g_adj) hint_u] at h2
    rw [integral_add (integrable_inner_left hint2 g_adj) hint_w] at h3
    have hlhs : plant.plantState x0 u w_dist t - x0 =
        (plant.semigroup.realOperator t x0 - x0) +
          plant.controlChannel.inputMap t u + plant.distChannel.inputMap t w_dist := by
      rw [PlantWithDisturbance.plantState_def]; abel
    have hrhs : (∫ s in Ioc 0 t,
          (⟪plant.plantState x0 u w_dist s, g_adj⟫_ℂ +
            ⟪u s, plant.controlAdj phi⟫_ℂ + ⟪w_dist s, plant.distControlAdj phi⟫_ℂ)) =
        (∫ s in Ioc 0 t, ⟪plant.semigroup.realOperator s x0, g_adj⟫_ℂ) +
          (∫ s in Ioc 0 t, ⟪plant.controlChannel.inputMap s u, g_adj⟫_ℂ) +
          (∫ s in Ioc 0 t, ⟪plant.distChannel.inputMap s w_dist, g_adj⟫_ℂ) +
          (∫ s in Ioc 0 t, ⟪u s, plant.controlAdj phi⟫_ℂ) +
          (∫ s in Ioc 0 t, ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) := by
      have hi0 := integrable_inner_left hint0 g_adj
      have hi1 := integrable_inner_left hint1 g_adj
      have hi2 := integrable_inner_left hint2 g_adj
      have hi01 : IntegrableOn (fun s ↦ ⟪plant.semigroup.realOperator s x0, g_adj⟫_ℂ +
          ⟪plant.controlChannel.inputMap s u, g_adj⟫_ℂ) (Ioc 0 t) volume := hi0.add hi1
      have hi012 : IntegrableOn (fun s ↦ (⟪plant.semigroup.realOperator s x0, g_adj⟫_ℂ +
          ⟪plant.controlChannel.inputMap s u, g_adj⟫_ℂ) +
          ⟪plant.distChannel.inputMap s w_dist, g_adj⟫_ℂ) (Ioc 0 t) volume := hi01.add hi2
      have hi012u : IntegrableOn (fun s ↦ ((⟪plant.semigroup.realOperator s x0, g_adj⟫_ℂ +
          ⟪plant.controlChannel.inputMap s u, g_adj⟫_ℂ) +
          ⟪plant.distChannel.inputMap s w_dist, g_adj⟫_ℂ) +
          ⟪u s, plant.controlAdj phi⟫_ℂ) (Ioc 0 t) volume := hi012.add hint_u
      have heq : (∫ s in Ioc 0 t,
            (⟪plant.plantState x0 u w_dist s, g_adj⟫_ℂ +
              ⟪u s, plant.controlAdj phi⟫_ℂ + ⟪w_dist s, plant.distControlAdj phi⟫_ℂ)) =
          ∫ s in Ioc 0 t,
            ((((⟪plant.semigroup.realOperator s x0, g_adj⟫_ℂ +
                ⟪plant.controlChannel.inputMap s u, g_adj⟫_ℂ) +
                ⟪plant.distChannel.inputMap s w_dist, g_adj⟫_ℂ) +
                ⟪u s, plant.controlAdj phi⟫_ℂ) +
              ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          rw [PlantWithDisturbance.plantState_def, inner_add_left, inner_add_left]
      rw [heq, integral_add hi012u hint_w, integral_add hi012 hint_u,
        integral_add hi01 hi2, integral_add hi0 hi1]
    change ⟪plant.plantState x0 u w_dist t - x0, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪plant.plantState x0 u w_dist s, g_adj⟫_ℂ +
        ⟪u s, plant.controlAdj phi⟫_ℂ + ⟪w_dist s, plant.distControlAdj phi⟫_ℂ)
    rw [hlhs, inner_add_left, inner_add_left, hrhs]
    linear_combination h1 + h2 + h3
  · filter_upwards [hy0_ae, hyu_ae, hyd_ae] with t ⟨hx0, hy0t⟩ ⟨hxu, hyut⟩ ⟨hxd, hydt⟩
    rw [plant.controlChannel_feedthrough_eq] at hyut
    rw [plant.distChannel_feedthrough_eq] at hydt
    have hsum : plant.plantState x0 u w_dist t ∈ plant.obsLambda.domain :=
      plant.obsLambda.domain.add_mem (plant.obsLambda.domain.add_mem hx0 hxu) hxd
    refine ⟨hsum, ?_⟩
    have hsub : (⟨plant.plantState x0 u w_dist t, hsum⟩ : plant.obsLambda.domain) =
        ⟨plant.semigroup.realOperator t x0, hx0⟩ +
          ⟨plant.controlChannel.inputMap t u, hxu⟩ +
          ⟨plant.distChannel.inputMap t w_dist, hxd⟩ := Subtype.ext rfl
    rw [hy0t, hyut, hydt, hsub, plant.obsLambda.map_add, plant.obsLambda.map_add]
    abel

/-- Uniqueness of plant trajectories: any plant trajectory coincides with `plantState` on $[0,
\infty)$. -/
theorem isPlantTrajectory_eq_plantState {x0 : X} {u : ℝ → U} {w_dist : ℝ → U_d}
    {x : ℝ → X} {y : ℝ → Y} (htraj : plant.IsPlantTrajectory x0 u w_dist x y) :
    EqOn x (plant.plantState x0 u w_dist) (Ici 0) := by
  obtain ⟨y_can, hcan⟩ := plant.exists_isPlantTrajectory x0 htraj.1 htraj.2.1
  let d : ℝ → X := fun t ↦ x t - plant.plantState x0 u w_dist t
  have hd_cont : ContinuousOn d (Ici 0) := htraj.2.2.1.sub hcan.2.2.1
  have hd0 : d 0 = 0 := by simp [d, htraj.2.2.2.1, hcan.2.2.2.1]
  have hd_weak : ∀ (t : ℝ) (phi : plant.generator.adjoint.domain), 0 ≤ t →
      ⟪d t - 0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪d s, plant.generator.adjoint phi⟫_ℂ + ⟪(0 : X), (phi : X)⟫_ℂ) := by
    intro t phi ht
    have h1 := htraj.2.2.2.2.1 t phi ht
    have h2 := hcan.2.2.2.2.1 t phi ht
    let g_adj : X := plant.generator.adjoint phi
    have hint1 : IntegrableOn x (Ioc 0 t) volume :=
      ((htraj.2.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint2 : IntegrableOn (plant.plantState x0 u w_dist) (Ioc 0 t) volume :=
      ((hcan.2.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hint_u : IntegrableOn (fun s ↦ ⟪u s, plant.controlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      integrable_inner_left (htraj.1.integrableOn ht) _
    have hint_w : IntegrableOn (fun s ↦ ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) (Ioc 0 t) volume :=
      integrable_inner_left (htraj.2.1.integrableOn ht) _
    have hi1_u : IntegrableOn (fun s ↦ ⟪x s, g_adj⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ)
        (Ioc 0 t) volume := (integrable_inner_left hint1 g_adj).add hint_u
    have hi2_u : IntegrableOn
        (fun s ↦ ⟪plant.plantState x0 u w_dist s, g_adj⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ)
        (Ioc 0 t) volume := (integrable_inner_left hint2 g_adj).add hint_u
    change ⟪x t - x0, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, ((⟪x s, g_adj⟫_ℂ + ⟪u s, plant.controlAdj phi⟫_ℂ) +
        ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) at h1
    change ⟪plant.plantState x0 u w_dist t - x0, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, ((⟪plant.plantState x0 u w_dist s, g_adj⟫_ℂ +
        ⟪u s, plant.controlAdj phi⟫_ℂ) + ⟪w_dist s, plant.distControlAdj phi⟫_ℂ) at h2
    rw [integral_add hi1_u hint_w, integral_add (integrable_inner_left hint1 g_adj) hint_u] at h1
    rw [integral_add hi2_u hint_w, integral_add (integrable_inner_left hint2 g_adj) hint_u] at h2
    simp only [sub_zero, inner_zero_left, add_zero]
    have hlhs : d t = (x t - x0) - (plant.plantState x0 u w_dist t - x0) := by dsimp [d]; abel
    have hrhs : (∫ s in Ioc 0 t, ⟪d s, g_adj⟫_ℂ) =
        (∫ s in Ioc 0 t, ⟪x s, g_adj⟫_ℂ) -
          (∫ s in Ioc 0 t, ⟪plant.plantState x0 u w_dist s, g_adj⟫_ℂ) := by
      have heq : (∫ s in Ioc 0 t, ⟪d s, g_adj⟫_ℂ) =
          ∫ s in Ioc 0 t, (⟪x s, g_adj⟫_ℂ - ⟪plant.plantState x0 u w_dist s, g_adj⟫_ℂ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ inner_sub_left _ _ _
      rw [heq, integral_sub (integrable_inner_left hint1 g_adj) (integrable_inner_left hint2 g_adj)]
    change ⟪d t, (phi : X)⟫_ℂ = ∫ s in Ioc 0 t, ⟪d s, g_adj⟫_ℂ
    rw [hlhs, inner_sub_left, hrhs]
    linear_combination h1 - h2
  have heq := weak_solution_eq_duhamel plant.semigroup plant.isComplexLinear hd_cont hd0
    MemL2Loc.zero hd_weak
  intro t ht
  have ht0 := heq ht
  simp only [map_zero, duhamelIntegral, integral_zero, add_zero] at ht0
  exact sub_eq_zero.mp ht0

theorem isPlantTrajectory_output_ae_eq {x0 : X} {u1 u2 : ℝ → U} {w_dist : ℝ → U_d}
    {x1 x2 : ℝ → X} {y1 y2 : ℝ → Y}
    (htraj1 : plant.IsPlantTrajectory x0 u1 w_dist x1 y1)
    (htraj2 : plant.IsPlantTrajectory x0 u2 w_dist x2 y2)
    (hu_eq : EqOn u1 u2 (Ici 0)) :
    y1 =ᵐ[volume.restrict (Ioi 0)] y2 := by
  have hx1 := plant.isPlantTrajectory_eq_plantState htraj1
  have hx2 := plant.isPlantTrajectory_eq_plantState htraj2
  filter_upwards [ae_restrict_mem measurableSet_Ioi, htraj1.2.2.2.2.2.2,
    htraj2.2.2.2.2.2.2] with t ht ⟨hdom1, hy1⟩ ⟨hdom2, hy2⟩
  have hxt : x1 t = x2 t := by
    rw [hx1 ht.le, hx2 ht.le]
    rw [PlantWithDisturbance.plantState_def, PlantWithDisturbance.plantState_def]
    congr 2
    refine plant.controlChannel.inputMap_congr ht.le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hu_eq hs.1.le
  have hsub : (⟨x1 t, hdom1⟩ : plant.obsLambda.domain) = ⟨x2 t, hdom2⟩ := Subtype.ext hxt
  rw [hy1, hy2, hsub, hu_eq ht.le]

end PlantWithDisturbance

/-- Bounded control channel $(B_0, D_0)$ with $B_0 \in \mathcal{L}(W, X)$ and
$D_0 \in \mathcal{L}(W, Y)$ on any `RegularLinearSystem` (`[Wei94, Thm. 5.5]`). -/
@[expose] def AdmissibleControlOperator.ofBounded {X U Y W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (sys : RegularLinearSystem X U Y) (B0 : W →L[ℂ] X) (D0 : W →L[ℂ] Y) :
    AdmissibleControlOperator sys.semigroup sys.isComplexLinear sys.obsLambda W where
  controlAdj := B0.adjoint.toLinearMap.comp sys.generator.adjoint.domain.subtype
  feedthrough := D0
  inputMap := fun t w ↦ duhamelIntegral sys.semigroup (fun s ↦ B0 (w s)) t
  inputMap_nonpos := fun _ ht ↦ duhamelIntegral_nonpos sys.semigroup _ ht
  inputMap_congr := fun _ h ↦ duhamelIntegral_congr sys.semigroup (by
    filter_upwards [h] with s hs
    rw [hs])
  inputMap_add := fun t {w1 w2} hw1 hw2 ↦ by
    have heq : (fun s ↦ B0 (w1 s + w2 s)) = (fun s ↦ B0 (w1 s)) + (fun s ↦ B0 (w2 s)) :=
      funext fun s ↦ map_add B0 (w1 s) (w2 s)
    rw [heq]
    exact duhamelIntegral_add sys.semigroup t (hw1.comp_clm B0) (hw2.comp_clm B0)
  inputMap_smul := fun t c {w} _ ↦ by
    have heq : (fun s ↦ B0 (c • w s)) = fun s ↦ c • B0 (w s) :=
      funext fun s ↦ map_smul B0 c (w s)
    rw [heq]
    exact duhamelIntegral_smul sys.semigroup sys.isComplexLinear t c _
  inputMap_cocycle := fun hs ht hw ↦
    duhamelIntegral_cocycle sys.semigroup hs ht (hw.comp_clm B0)
  inputMap_bound_unit := by
    obtain ⟨C_d, hC_nn, hbound⟩ := duhamelIntegral_bound_unit sys.semigroup
    refine ⟨C_d * ‖B0‖, mul_nonneg hC_nn (norm_nonneg B0), fun {t w} ht ht1 hw ↦ ?_⟩
    have hb := hbound ht ht1 (hw.comp_clm B0)
    have hint_le : (∫ s in Ioc 0 t, ‖B0 (w s)‖ ^ 2) ≤ ‖B0‖ ^ 2 * ∫ s in Ioc 0 t, ‖w s‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hw.comp_clm B0).integrableOn_norm_sq ht)
        ((hw.integrableOn_norm_sq ht).const_mul (‖B0‖ ^ 2)) ?_
      filter_upwards with s
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (B0.le_opNorm (w s)) 2
    calc ‖duhamelIntegral sys.semigroup (fun s ↦ B0 (w s)) t‖ ^ 2
        ≤ C_d ^ 2 * ∫ s in Ioc 0 t, ‖B0 (w s)‖ ^ 2 := hb
      _ ≤ C_d ^ 2 * (‖B0‖ ^ 2 * ∫ s in Ioc 0 t, ‖w s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (sq_nonneg C_d)
      _ = (C_d * ‖B0‖) ^ 2 * ∫ s in Ioc 0 t, ‖w s‖ ^ 2 := by ring
  inputMap_weak := fun {w} hw t phi ht ↦ by
    have h := duhamelIntegral_weak sys.semigroup sys.isComplexLinear (hw.comp_clm B0) t phi ht
    refine h.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
    congr 1
    exact (ContinuousLinearMap.adjoint_inner_right B0 (w s) (phi : X)).symm
  traj_obs_l2 := by
    obtain ⟨C_sio, hC_nn, hsio⟩ := sys.stateInput_obs_l2
    refine ⟨Real.sqrt 2 * (C_sio * ‖B0‖ + ‖D0‖), by positivity, fun {w} hw ↦ ?_⟩
    obtain ⟨yf, hyf_l2, hyf_ae, hyf_bound⟩ := hsio (hw.comp_clm B0)
    refine ⟨fun t ↦ yf t + D0 (w t), hyf_l2.add (hw.comp_clm D0), ?_, ?_⟩
    · filter_upwards [hyf_ae] with t ⟨hx, hyft⟩
      exact ⟨hx, by rw [hyft]; rfl⟩
    · have hint_f : (∫ t in Ioc 0 1, ‖B0 (w t)‖ ^ 2) ≤ ‖B0‖ ^ 2 * ∫ t in Ioc 0 1, ‖w t‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae ((hw.comp_clm B0).2 1 zero_lt_one)
          ((hw.2 1 zero_lt_one).const_mul (‖B0‖ ^ 2)) ?_
        filter_upwards with t
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (B0.le_opNorm (w t)) 2
      have hint_d : (∫ t in Ioc 0 1, ‖D0 (w t)‖ ^ 2) ≤ ‖D0‖ ^ 2 * ∫ t in Ioc 0 1, ‖w t‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono_ae ((hw.comp_clm D0).2 1 zero_lt_one)
          ((hw.2 1 zero_lt_one).const_mul (‖D0‖ ^ 2)) ?_
        filter_upwards with t
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (D0.le_opNorm (w t)) 2
      have hsum_le : (∫ t in Ioc 0 1, ‖yf t + D0 (w t)‖ ^ 2) ≤
          2 * (∫ t in Ioc 0 1, ‖yf t‖ ^ 2) + 2 * (∫ t in Ioc 0 1, ‖D0 (w t)‖ ^ 2) := by
        have hdom := ((hyf_l2.2 1 zero_lt_one).const_mul 2).add
          (((hw.comp_clm D0).2 1 zero_lt_one).const_mul 2)
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hyf_l2.2 1 zero_lt_one).const_mul 2)
            (((hw.comp_clm D0).2 1 zero_lt_one).const_mul 2)]
        refine integral_mono_ae ((hyf_l2.add (hw.comp_clm D0)).2 1 zero_lt_one) hdom ?_
        filter_upwards with t
        have htri := norm_add_le (yf t) (D0 (w t))
        nlinarith [norm_nonneg (yf t + D0 (w t)), norm_nonneg (yf t), norm_nonneg (D0 (w t)),
          sq_nonneg (‖yf t‖ - ‖D0 (w t)‖)]
      have hsq2 : (Real.sqrt 2 * (C_sio * ‖B0‖ + ‖D0‖)) ^ 2 =
          2 * (C_sio * ‖B0‖ + ‖D0‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq2]
      have hcross : 0 ≤ 2 * C_sio * ‖B0‖ * ‖D0‖ * ∫ t in Ioc 0 1, ‖w t‖ ^ 2 :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hyf_w : (∫ t in Ioc 0 1, ‖yf t‖ ^ 2) ≤
          (C_sio * ‖B0‖) ^ 2 * ∫ t in Ioc 0 1, ‖w t‖ ^ 2 := by
        calc ∫ t in Ioc 0 1, ‖yf t‖ ^ 2
            ≤ C_sio ^ 2 * ∫ t in Ioc 0 1, ‖B0 (w t)‖ ^ 2 := hyf_bound
          _ ≤ C_sio ^ 2 * (‖B0‖ ^ 2 * ∫ t in Ioc 0 1, ‖w t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hint_f (sq_nonneg C_sio)
          _ = (C_sio * ‖B0‖) ^ 2 * ∫ t in Ioc 0 1, ‖w t‖ ^ 2 := by ring
      linarith

/-! ### 4. Finite-Horizon Multi-Step Input-to-State and Input-Output Bounds -/

section FiniteHorizonBounds

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Multi-step $L^2$ state bound $\|\Phi_t u\|^2 \le B_N^2 \int_{Ioc\ 0\ t} \|u\|^2$ for
$0 \le t \le N$. -/
theorem AdmissibleControlOperator.inputMap_bound_nat
    {semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {isComplexLinear : semigroup.IsComplexLinear}
    {obsLambda : X →ₗ.[ℂ] Y}
    (ch : AdmissibleControlOperator semigroup isComplexLinear obsLambda U) (N : ℕ) :
    ∃ B_N : ℝ, 0 ≤ B_N ∧ ∀ {t : ℝ} {u : ℝ → U},
      0 ≤ t → t ≤ (N : ℝ) → MemL2Loc u →
      ‖ch.inputMap t u‖ ^ 2 ≤ B_N ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
  obtain ⟨C_in, _, hunit⟩ := ch.inputMap_bound_unit
  obtain ⟨ω, M, hb⟩ := semigroup.existsGrowthBound
  let M1 : ℝ := M * Real.exp (max ω 0 * 1)
  induction N with
  | zero =>
    refine ⟨0, le_rfl, fun {t _} ht ht0 _ ↦ ?_⟩
    have h0 : t = 0 := le_antisymm (by simpa using ht0) ht
    subst h0; simp
  | succ n ih =>
    obtain ⟨Bn, _, hbound_n⟩ := ih
    let B_next : ℝ := Real.sqrt (2 * (M1 * Bn) ^ 2 + 2 * C_in ^ 2)
    refine ⟨B_next, Real.sqrt_nonneg _, fun {t u} ht htn1 hu ↦ ?_⟩
    have hB_sq : B_next ^ 2 = 2 * (M1 * Bn) ^ 2 + 2 * C_in ^ 2 :=
      Real.sq_sqrt (by positivity)
    by_cases htn : t ≤ (n : ℝ)
    · calc ‖ch.inputMap t u‖ ^ 2
          ≤ Bn ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := hbound_n ht htn hu
        _ ≤ B_next ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
            rw [hB_sq]
            have hM1_ge1 : 1 ≤ M1 := by
              calc (1 : ℝ) = 1 * 1 := by ring
                _ ≤ M * Real.exp (max ω 0 * 1) :=
                  mul_le_mul hb.one_le (Real.one_le_exp (by positivity)) zero_le_one
                    (zero_le_one.trans hb.one_le)
            have h1 : Bn ^ 2 ≤ (M1 * Bn) ^ 2 := by
              rw [mul_pow]; nlinarith [sq_nonneg Bn, sq_nonneg (M1 - 1)]
            linarith [sq_nonneg C_in, sq_nonneg (M1 * Bn)]
    · have htn_lt : (n : ℝ) < t := not_le.mp htn
      have hsub_nn : 0 ≤ t - (n : ℝ) := sub_nonneg.mpr htn_lt.le
      have hsub_le1 : t - (n : ℝ) ≤ 1 := by push_cast at htn1; linarith
      have hc := ch.inputMap_cocycle hsub_nn (Nat.cast_nonneg n) hu
      rw [sub_add_cancel] at hc
      rw [hc]
      have hsq_sum : ‖semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u) +
            ch.inputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ)))‖ ^ 2 ≤
          2 * ‖semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u)‖ ^ 2 +
            2 * ‖ch.inputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ)))‖ ^ 2 := by
        have htri := norm_add_le (semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u))
          (ch.inputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ))))
        nlinarith [norm_nonneg (semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u) +
            ch.inputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ)))),
          norm_nonneg (semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u)),
          norm_nonneg (ch.inputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ)))),
          sq_nonneg (‖semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u)‖ -
            ‖ch.inputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ)))‖)]
      have horb_le : ‖semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u)‖ ^ 2 ≤
          (M1 * Bn) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
        have hop : ‖semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u)‖ ≤
            M1 * ‖ch.inputMap (n : ℝ) u‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right
              (hb.norm_le_mul_exp_max_zero_mul_of_le hsub_nn hsub_le1) (norm_nonneg _))
        have hop_sq : ‖semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u)‖ ^ 2 ≤
            M1 ^ 2 * ‖ch.inputMap (n : ℝ) u‖ ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop 2
        have hn_int : (∫ s in Ioc 0 (n : ℝ), ‖u s‖ ^ 2) ≤ ∫ s in Ioc 0 t, ‖u s‖ ^ 2 :=
          setIntegral_mono_set (hu.integrableOn_norm_sq ht)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans htn_lt.le⟩)
        calc ‖semigroup.realOperator (t - (n : ℝ)) (ch.inputMap (n : ℝ) u)‖ ^ 2
            ≤ M1 ^ 2 * (Bn ^ 2 * ∫ s in Ioc 0 (n : ℝ), ‖u s‖ ^ 2) :=
              hop_sq.trans (mul_le_mul_of_nonneg_left
                (hbound_n (Nat.cast_nonneg n) le_rfl hu) (sq_nonneg M1))
          _ ≤ M1 ^ 2 * (Bn ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hn_int (sq_nonneg Bn)) (sq_nonneg M1)
          _ = (M1 * Bn) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by ring
      have htail_le : ‖ch.inputMap (t - (n : ℝ)) (fun r ↦ u (r + (n : ℝ)))‖ ^ 2 ≤
          C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
        have hb1 := hunit hsub_nn hsub_le1 (hu.shift (Nat.cast_nonneg n))
        have hsh : (∫ r in Ioc 0 (t - (n : ℝ)), ‖u (r + (n : ℝ))‖ ^ 2) ≤
            ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
          rw [← intervalIntegral.integral_of_le hsub_nn]
          have hc_sh := intervalIntegral.integral_comp_add_right (fun s ↦ ‖u s‖ ^ 2) (n : ℝ)
            (a := 0) (b := t - (n : ℝ))
          rw [zero_add, sub_add_cancel] at hc_sh
          rw [hc_sh, intervalIntegral.integral_of_le htn_lt.le]
          exact setIntegral_mono_set (hu.integrableOn_norm_sq ht)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hs ↦ ⟨lt_of_le_of_lt (Nat.cast_nonneg n) hs.1, hs.2⟩)
        exact hb1.trans (mul_le_mul_of_nonneg_left hsh (sq_nonneg C_in))
      rw [hB_sq]
      linarith

omit [CompleteSpace Y] in
/-- Multi-step $L^2(0, N)$ observation bound for unforced orbits of any semigroup with unit-interval
admissible observation. -/
theorem unforced_obs_l2_nat_of_unit
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (obsLambda : X →ₗ.[ℂ] Y)
    (hunf : ∃ C_obs : ℝ, 0 ≤ C_obs ∧ ∀ x0 : X,
      ∃ y : ℝ → Y, MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : S.realOperator t x0 ∈ obsLambda.domain,
          y t = obsLambda ⟨S.realOperator t x0, hx⟩) ∧
        ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_obs ^ 2 * ‖x0‖ ^ 2)
    (N : ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ (x0 : X) {y : ℝ → Y}, MemL2Loc y →
      (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : S.realOperator t x0 ∈ obsLambda.domain,
        y t = obsLambda ⟨S.realOperator t x0, hx⟩) →
      ∫ t in Ioc 0 (N : ℝ), ‖y t‖ ^ 2 ≤ C_N ^ 2 * ‖x0‖ ^ 2 := by
  obtain ⟨C_obs, _, hunf1⟩ := hunf
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  induction N with
  | zero =>
    refine ⟨0, le_rfl, fun _ {_} _ _ ↦ ?_⟩
    simp
  | succ n ih =>
    obtain ⟨Cn, _, hbound_n⟩ := ih
    let Mn : ℝ := M * Real.exp (max ω 0 * (n : ℝ))
    refine ⟨Real.sqrt (Cn ^ 2 + (C_obs * Mn) ^ 2), Real.sqrt_nonneg _,
      fun x0 {y} hy hy_ae ↦ ?_⟩
    have hsq_root : Real.sqrt (Cn ^ 2 + (C_obs * Mn) ^ 2) ^ 2 = Cn ^ 2 + (C_obs * Mn) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [hsq_root]
    have h1 : IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2) volume 0 (n : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mpr
        (hy.integrableOn_norm_sq (Nat.cast_nonneg n))
    have h2 : IntervalIntegrable (fun t ↦ ‖y t‖ ^ 2) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ n)]
      exact (hy.integrableOn_norm_sq (by positivity)).mono_set
        (Ioc_subset_Ioc (Nat.cast_nonneg n) le_rfl)
    have hsplit : (∫ t in Ioc 0 ((n + 1 : ℕ) : ℝ), ‖y t‖ ^ 2) =
        (∫ t in Ioc 0 (n : ℝ), ‖y t‖ ^ 2) + ∫ s in Ioc 0 1, ‖y (s + (n : ℝ))‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg (n + 1)),
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
      congr 1
      have hsh := intervalIntegral.integral_comp_add_right (fun t ↦ ‖y t‖ ^ 2) (n : ℝ)
        (a := 0) (b := 1)
      have hn1 : (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [zero_add, hn1] at hsh
      rw [← hsh, intervalIntegral.integral_of_le zero_le_one]
    obtain ⟨yn, _, hyn_ae, hyn_b⟩ := hunf1 (S.realOperator (n : ℝ) x0)
    have hshift_eq : (∫ s in Ioc 0 1, ‖y (s + (n : ℝ))‖ ^ 2) = ∫ s in Ioc 0 1, ‖yn s‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hy_sh := ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
        (ae_restrict_Ioi_shift (Nat.cast_nonneg n) hy_ae)
      have hyn_Ioc := ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) hyn_ae
      filter_upwards [ae_imp_of_ae_restrict hy_sh, ae_imp_of_ae_restrict hyn_Ioc] with s hs1 hs2 hsI
      obtain ⟨hx1, hy1⟩ := hs1 hsI
      obtain ⟨hx2, hy2⟩ := hs2 hsI
      have hsemi := S.realOperator_add_apply s (n : ℝ) hsI.1.le (Nat.cast_nonneg n) x0
      have hsub : (⟨S.realOperator (s + (n : ℝ)) x0, hx1⟩ : obsLambda.domain) =
          ⟨S.realOperator s (S.realOperator (n : ℝ) x0), hx2⟩ := Subtype.ext hsemi
      rw [hy1, hy2, hsub]
    have horb_n : ‖S.realOperator (n : ℝ) x0‖ ^ 2 ≤ Mn ^ 2 * ‖x0‖ ^ 2 := by
      have hop : ‖S.realOperator (n : ℝ) x0‖ ≤ Mn * ‖x0‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            (hb.norm_le_mul_exp_max_zero_mul_of_le (Nat.cast_nonneg n) le_rfl) (norm_nonneg _))
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop 2
    have hpart1 := hbound_n x0 hy hy_ae
    have hpart2 : (∫ s in Ioc 0 1, ‖yn s‖ ^ 2) ≤ (C_obs * Mn) ^ 2 * ‖x0‖ ^ 2 := by
      calc ∫ s in Ioc 0 1, ‖yn s‖ ^ 2
          ≤ C_obs ^ 2 * ‖S.realOperator (n : ℝ) x0‖ ^ 2 := hyn_b
        _ ≤ C_obs ^ 2 * (Mn ^ 2 * ‖x0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left horb_n (sq_nonneg C_obs)
        _ = (C_obs * Mn) ^ 2 * ‖x0‖ ^ 2 := by ring
    rw [hsplit, hshift_eq]
    linarith

/-- Multi-step causal $L^2(0, t)$ input-output bound on $[0, N]$ for any
`AdmissibleControlOperator` whose semigroup has unit-interval admissible observation. -/
theorem AdmissibleControlOperator.traj_obs_l2_causal_nat
    {semigroup : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {isComplexLinear : semigroup.IsComplexLinear}
    {obsLambda : X →ₗ.[ℂ] Y}
    (ch : AdmissibleControlOperator semigroup isComplexLinear obsLambda U)
    (hunf : ∃ C_obs : ℝ, 0 ≤ C_obs ∧ ∀ x0 : X,
      ∃ y : ℝ → Y, MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)), ∃ hx : semigroup.realOperator t x0 ∈ obsLambda.domain,
          y t = obsLambda ⟨semigroup.realOperator t x0, hx⟩) ∧
        ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_obs ^ 2 * ‖x0‖ ^ 2)
    (N : ℕ) :
    ∃ C_ioN : ℝ, 0 ≤ C_ioN ∧ ∀ {t : ℝ} {u : ℝ → U} {y : ℝ → Y},
      0 ≤ t → t ≤ (N : ℝ) → MemL2Loc u → MemL2Loc y →
      (∀ᵐ s ∂(volume.restrict (Ioi 0)), ∃ hx : ch.inputMap s u ∈ obsLambda.domain,
        y s = obsLambda ⟨ch.inputMap s u, hx⟩ + ch.feedthrough (u s)) →
      ∫ s in Ioc 0 t, ‖y s‖ ^ 2 ≤ C_ioN ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
  have hfull : ∀ K : ℕ, ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ {u : ℝ → U} {y : ℝ → Y},
      MemL2Loc u → MemL2Loc y →
      (∀ᵐ s ∂(volume.restrict (Ioi 0)), ∃ hx : ch.inputMap s u ∈ obsLambda.domain,
        y s = obsLambda ⟨ch.inputMap s u, hx⟩ + ch.feedthrough (u s)) →
      ∫ s in Ioc 0 (K : ℝ), ‖y s‖ ^ 2 ≤ C_K ^ 2 * ∫ s in Ioc 0 (K : ℝ), ‖u s‖ ^ 2 := by
    obtain ⟨C_obs, _, hunf1⟩ := hunf
    obtain ⟨C_io, _, hio1⟩ := ch.traj_obs_l2
    intro K
    induction K with
    | zero =>
      refine ⟨0, le_rfl, fun {_ _} _ _ _ ↦ ?_⟩
      simp
    | succ k ih =>
      obtain ⟨Ck, _, hbound_k⟩ := ih
      obtain ⟨Bk, _, hB_k⟩ := ch.inputMap_bound_nat k
      let C_next : ℝ := Real.sqrt (Ck ^ 2 + 2 * (C_obs * Bk) ^ 2 + 2 * C_io ^ 2)
      refine ⟨C_next, Real.sqrt_nonneg _, fun {u y} hu hy hy_ae ↦ ?_⟩
      have hsq_root : C_next ^ 2 = Ck ^ 2 + 2 * (C_obs * Bk) ^ 2 + 2 * C_io ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [hsq_root]
      have h1 : IntervalIntegrable (fun s ↦ ‖y s‖ ^ 2) volume 0 (k : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg k)).mpr
          (hy.integrableOn_norm_sq (Nat.cast_nonneg k))
      have h2 : IntervalIntegrable (fun s ↦ ‖y s‖ ^ 2) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)]
        exact (hy.integrableOn_norm_sq (by positivity)).mono_set
          (Ioc_subset_Ioc (Nat.cast_nonneg k) le_rfl)
      have hsplit : (∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖y s‖ ^ 2) =
          (∫ s in Ioc 0 (k : ℝ), ‖y s‖ ^ 2) + ∫ r in Ioc 0 1, ‖y (r + (k : ℝ))‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg (k + 1)),
          ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_of_le (Nat.cast_nonneg k)]
        congr 1
        have hsh := intervalIntegral.integral_comp_add_right (fun s ↦ ‖y s‖ ^ 2) (k : ℝ)
          (a := 0) (b := 1)
        have hk1 : (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [zero_add, hk1] at hsh
        rw [← hsh, intervalIntegral.integral_of_le zero_le_one]
      obtain ⟨y_orb, hy_orb_l2, hy_orb_ae, hy_orb_b⟩ := hunf1 (ch.inputMap (k : ℝ) u)
      obtain ⟨y_sh, hy_sh_l2, hy_sh_ae, hy_sh_b⟩ := hio1 (hu.shift (Nat.cast_nonneg k))
      have hsum_ae : ∀ᵐ r ∂(volume.restrict (Ioc 0 1)),
          ‖y (r + (k : ℝ))‖ ^ 2 ≤ 2 * ‖y_orb r‖ ^ 2 + 2 * ‖y_sh r‖ ^ 2 := by
        have hy_k := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
          (ae_restrict_Ioi_shift (Nat.cast_nonneg k) hy_ae)
        have horb_I := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) hy_orb_ae
        have hsh_I := ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0) hy_sh_ae
        filter_upwards [hy_k, horb_I, hsh_I, ae_restrict_mem measurableSet_Ioc]
          with r ⟨hx1, hy1⟩ ⟨hx2, hy2⟩ ⟨hx3, hy3⟩ hrI
        have hc := ch.inputMap_cocycle hrI.1.le (Nat.cast_nonneg k) hu
        have hsub : (⟨ch.inputMap (r + (k : ℝ)) u, hx1⟩ : obsLambda.domain) =
            ⟨semigroup.realOperator r (ch.inputMap (k : ℝ) u), hx2⟩ +
              ⟨ch.inputMap r (fun s ↦ u (s + (k : ℝ))), hx3⟩ := Subtype.ext hc
        have heq_r : y (r + (k : ℝ)) = y_orb r + y_sh r := by
          rw [hy1, hy2, hy3, hsub, obsLambda.map_add, add_assoc]
        rw [heq_r]
        have htri := norm_add_le (y_orb r) (y_sh r)
        nlinarith [norm_nonneg (y_orb r + y_sh r), norm_nonneg (y_orb r), norm_nonneg (y_sh r),
          sq_nonneg (‖y_orb r‖ - ‖y_sh r‖)]
      have hint_yk : IntegrableOn (fun r ↦ ‖y (r + (k : ℝ))‖ ^ 2) (Ioc 0 1) volume :=
        (hy.shift (Nat.cast_nonneg k)).2 1 zero_lt_one
      have hint_rhs : IntegrableOn (fun r ↦ 2 * ‖y_orb r‖ ^ 2 + 2 * ‖y_sh r‖ ^ 2)
          (Ioc 0 1) volume :=
        ((hy_orb_l2.2 1 zero_lt_one).const_mul 2).add ((hy_sh_l2.2 1 zero_lt_one).const_mul 2)
      have hstep_le : (∫ r in Ioc 0 1, ‖y (r + (k : ℝ))‖ ^ 2) ≤
          2 * (∫ r in Ioc 0 1, ‖y_orb r‖ ^ 2) + 2 * (∫ r in Ioc 0 1, ‖y_sh r‖ ^ 2) := by
        have hm := integral_mono_ae hint_yk hint_rhs hsum_ae
        rw [integral_add ((hy_orb_l2.2 1 zero_lt_one).const_mul 2)
          ((hy_sh_l2.2 1 zero_lt_one).const_mul 2), integral_const_mul, integral_const_mul] at hm
        exact hm
      have hu_k_le : (∫ s in Ioc 0 (k : ℝ), ‖u s‖ ^ 2) ≤
          ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖u s‖ ^ 2 :=
        setIntegral_mono_set (hu.integrableOn_norm_sq (by positivity))
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans (by exact_mod_cast Nat.le_succ k)⟩)
      have hu_sh_le : (∫ r in Ioc 0 1, ‖u (r + (k : ℝ))‖ ^ 2) ≤
          ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖u s‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        have hc_sh := intervalIntegral.integral_comp_add_right (fun s ↦ ‖u s‖ ^ 2) (k : ℝ)
          (a := 0) (b := 1)
        have hk1 : (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [zero_add, hk1] at hc_sh
        rw [hc_sh, intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ k)]
        exact setIntegral_mono_set (hu.integrableOn_norm_sq (by positivity))
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨lt_of_le_of_lt (Nat.cast_nonneg k) hs.1, hs.2⟩)
      have horb_tot : (∫ r in Ioc 0 1, ‖y_orb r‖ ^ 2) ≤
          (C_obs * Bk) ^ 2 * ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖u s‖ ^ 2 := by
        calc ∫ r in Ioc 0 1, ‖y_orb r‖ ^ 2
            ≤ C_obs ^ 2 * ‖ch.inputMap (k : ℝ) u‖ ^ 2 := hy_orb_b
          _ ≤ C_obs ^ 2 * (Bk ^ 2 * ∫ s in Ioc 0 (k : ℝ), ‖u s‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hB_k (Nat.cast_nonneg k) le_rfl hu) (sq_nonneg C_obs)
          _ ≤ C_obs ^ 2 * (Bk ^ 2 * ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖u s‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hu_k_le (sq_nonneg Bk)) (sq_nonneg C_obs)
          _ = (C_obs * Bk) ^ 2 * ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖u s‖ ^ 2 := by ring
      have hsh_tot : (∫ r in Ioc 0 1, ‖y_sh r‖ ^ 2) ≤
          C_io ^ 2 * ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖u s‖ ^ 2 :=
        hy_sh_b.trans (mul_le_mul_of_nonneg_left hu_sh_le (sq_nonneg C_io))
      have hk_tot : (∫ s in Ioc 0 (k : ℝ), ‖y s‖ ^ 2) ≤
          Ck ^ 2 * ∫ s in Ioc 0 ((k + 1 : ℕ) : ℝ), ‖u s‖ ^ 2 :=
        (hbound_k hu hy hy_ae).trans (mul_le_mul_of_nonneg_left hu_k_le (sq_nonneg Ck))
      rw [hsplit]
      linarith
  obtain ⟨C_N, hCN_nn, hbound_N⟩ := hfull N
  obtain ⟨_, _, hio1⟩ := ch.traj_obs_l2
  refine ⟨C_N, hCN_nn, fun {t u y} ht htN hu hy hy_ae ↦ ?_⟩
  let ut : ℝ → U := Set.indicator (Ioc 0 t) u
  have hut : MemL2Loc ut := hu.indicator_Ioc t
  obtain ⟨yt, hyt_l2, hyt_ae, _⟩ := hio1 hut
  have hy_eq_yt : (∫ s in Ioc 0 t, ‖y s‖ ^ 2) = ∫ s in Ioc 0 t, ‖yt s‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hy_Ioc := ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi 0) hy_ae)
    have hyt_Ioc := ae_imp_of_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi 0) hyt_ae)
    filter_upwards [hy_Ioc, hyt_Ioc] with s hs1 hs2 hsI
    obtain ⟨hx1, hy1⟩ := hs1 hsI
    obtain ⟨hx2, hy2⟩ := hs2 hsI
    have hinp : ch.inputMap s u = ch.inputMap s ut := by
      refine ch.inputMap_congr hsI.1.le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (Set.indicator_of_mem (⟨hr.1, hr.2.trans hsI.2⟩ : r ∈ Ioc 0 t) u).symm
    have hsub : (⟨ch.inputMap s u, hx1⟩ : obsLambda.domain) = ⟨ch.inputMap s ut, hx2⟩ :=
      Subtype.ext hinp
    have hut_s : ut s = u s := Set.indicator_of_mem hsI u
    rw [hy1, hy2, hsub, hut_s]
  have hyt_le_N : (∫ s in Ioc 0 t, ‖yt s‖ ^ 2) ≤ ∫ s in Ioc 0 (N : ℝ), ‖yt s‖ ^ 2 :=
    setIntegral_mono_set (hyt_l2.integrableOn_norm_sq (Nat.cast_nonneg N))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans htN⟩)
  have hut_eq : (∫ s in Ioc 0 (N : ℝ), ‖ut s‖ ^ 2) = ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by
    have heq : (fun s ↦ ‖ut s‖ ^ 2) = Set.indicator (Ioc 0 t) (fun s ↦ ‖u s‖ ^ 2) := by
      ext s
      by_cases hs : s ∈ Ioc 0 t
      · simp [ut, hs]
      · simp [ut, hs]
    have hinter : Ioc (0 : ℝ) (N : ℝ) ∩ Ioc 0 t = Ioc 0 t :=
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_right htN)
    rw [heq, ← MeasureTheory.integral_indicator measurableSet_Ioc,
      Set.indicator_indicator, hinter, MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [hy_eq_yt]
  calc ∫ s in Ioc 0 t, ‖yt s‖ ^ 2
      ≤ ∫ s in Ioc 0 (N : ℝ), ‖yt s‖ ^ 2 := hyt_le_N
    _ ≤ C_N ^ 2 * ∫ s in Ioc 0 (N : ℝ), ‖ut s‖ ^ 2 := hbound_N hut hyt_l2 hyt_ae
    _ = C_N ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by rw [hut_eq]

end FiniteHorizonBounds

end Papers.arxiv_2203_09871
