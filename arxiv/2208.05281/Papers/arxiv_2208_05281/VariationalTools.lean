module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Huang, Hansol Park, "Optimal consensus
   control models on the sphere", arXiv:2208.05281, https://arxiv.org/abs/2208.05281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Shared Variational and Grönwall Utilities

Internal Hilbert-space bridge (`toHilbert`), norm and finite-sum estimates, Grönwall inequality for
absolutely continuous error trajectories (`gronwall_of_ac_deriv_bound`), and second-order remainder
differentiability (`hasDerivAt_zero_of_ball_sub_le_sq`) shared by the first-order and second-order
Pontryagin Minimum Principle modules in `Papers.arxiv_2208_05281`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_05281

/-- `N`-particle position/velocity configuration carrier in `(ℝ^d)^N`. -/
abbrev StateVec (N d : ℕ) :=
  Fin N → EuclideanSpace ℝ (Fin d)

/-- `L²`-product Hilbert space `(ℝ^d)^N` with Euclidean inner product summed over particles. -/
abbrev StateHilbert (N d : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- Continuous linear equivalence bridging `Fin N → EuclideanSpace ℝ (Fin d)` and `StateHilbert`. -/
noncomputable def toHilbert {N d : ℕ} : StateVec N d ≃L[ℝ] StateHilbert N d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm

/-- Canonical coordinate injection `EuclideanSpace ℝ (Fin d) →L[ℝ] StateVec N d`. -/
noncomputable def singleProdCLM {N d : ℕ} (i : Fin N) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] StateVec N d :=
  ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i

/-- Canonical coordinate projection `StateVec N d →L[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def projProdCLM {N d : ℕ} (i : Fin N) :
    StateVec N d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i

lemma hasDerivAt_toHilbert {N d : ℕ} {p : ℝ → StateVec N d} {dp : StateVec N d} {t : ℝ}
    (hp : HasDerivAt p dp t) :
    HasDerivAt (fun s ↦ toHilbert (p s)) (toHilbert dp) t :=
  toHilbert.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

lemma hasDerivAt_toHilbert_symm {N d : ℕ} {p : ℝ → StateHilbert N d} {dp : StateHilbert N d}
    {t : ℝ} (hp : HasDerivAt p dp t) :
    HasDerivAt (fun s ↦ toHilbert.symm (p s)) (toHilbert.symm dp) t :=
  toHilbert.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

lemma norm_toHilbert_le {N d : ℕ} (x : StateVec N d) :
    ‖toHilbert x‖ ≤ Real.sqrt N * ‖x‖ := by
  have hsq : ‖toHilbert x‖ ^ 2 ≤ (Real.sqrt N * ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i : Fin N, ⟪toHilbert x i, toHilbert x i⟫_ℝ
      _ = ∑ i : Fin N, ‖x i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (x i)
      _ ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := by gcongr with i _; exact norm_le_pi_norm x i
      _ = (N : ℝ) * ‖x‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [norm_nonneg (toHilbert x), mul_nonneg (Real.sqrt_nonneg N) (norm_nonneg x)]

lemma norm_toHilbert_symm_le {N d : ℕ} (z : StateHilbert N d) :
    ‖toHilbert.symm z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i ↦ PiLp.norm_apply_le z i

lemma norm_inner_smul_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) {na nb nc : ℝ} (ha : ‖a‖ ≤ na) (hb : ‖b‖ ≤ nb) (hc : ‖c‖ ≤ nc) :
    ‖⟪a, b⟫_ℝ • c‖ ≤ na * nb * nc := by
  rw [norm_smul, Real.norm_eq_abs]
  have ha0 : 0 ≤ na := (norm_nonneg a).trans ha
  have hb0 : 0 ≤ nb := (norm_nonneg b).trans hb
  calc |⟪a, b⟫_ℝ| * ‖c‖ ≤ (‖a‖ * ‖b‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a b) (norm_nonneg c)
    _ ≤ (na * nb) * nc := by gcongr

lemma abs_div_nat_mul_le (κ : ℝ) (N : ℕ) : |κ / (N : ℝ)| * (N : ℝ) ≤ |κ| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [abs_div, Nat.abs_cast, div_mul_cancel₀ _ hNpos.ne']

lemma abs_div_mul_nat_mul_le {m : ℝ} (hm : 0 < m) (κ : ℝ) (N : ℕ) :
    |κ / (m * (N : ℝ))| * (N : ℝ) ≤ |κ| / m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, mul_zero, div_zero, abs_zero]
    positivity
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [abs_div, abs_mul, abs_of_pos hm, Nat.abs_cast]
    exact le_of_eq (by field_simp [hm.ne', hNpos.ne'])

lemma intervalIntegrable_finset_sum_real {M : ℕ} {T : ℝ}
    {f : Fin M → ℝ → ℝ} (hf : ∀ i : Fin M, IntervalIntegrable (f i) volume 0 T) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin M, f i t) volume 0 T := by
  have h := IntervalIntegrable.sum Finset.univ fun i _ ↦ hf i
  have heq : (∑ i : Fin M, f i) = fun t ↦ ∑ i : Fin M, f i t := by
    funext t; exact Finset.sum_apply t Finset.univ f
  rwa [heq] at h

lemma memLp_two_of_continuousOn {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (volume.restrict (Icc 0 T)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) M
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hM t ht)

lemma hasDerivAt_zero_of_ball_sub_le_sq {f : ℝ → ℝ} {L C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, |ε| ≤ 1 → |f ε - f 0 - ε * L| ≤ C * ε ^ 2) :
    HasDerivAt f L 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  refine ⟨min 1 (η / (C + 1)), lt_min zero_lt_one (div_pos hη (by positivity)),
    fun ε hε_ne hε_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε_dist
  rw [Real.dist_eq, smul_eq_mul, zero_add, ← div_eq_inv_mul]
  have hε0 : ε ≠ 0 := by simpa using hε_ne
  rw [show |(f ε - f 0) / ε - L| = |f ε - f 0 - ε * L| / |ε| by
    rw [← abs_div]; congr 1; field_simp [hε0]]
  calc |f ε - f 0 - ε * L| / |ε|
    _ ≤ (C * ε ^ 2) / |ε| :=
        div_le_div_of_nonneg_right (h ε (hε_dist.le.trans (min_le_left _ _))) (abs_nonneg ε)
    _ = C * |ε| := by rw [← sq_abs ε, sq]; field_simp [abs_ne_zero.mpr hε0]
    _ ≤ (C + 1) * |ε| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg ε)
    _ < (C + 1) * (η / (C + 1)) :=
        mul_lt_mul_of_pos_left (hε_dist.trans_le (min_le_right _ _)) (by positivity)
    _ = η := mul_div_cancel₀ η (by positivity)

lemma gronwall_of_ac_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T C₀ : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀)
    {e : ℝ → E} (he_ac : AbsolutelyContinuousOnInterval e 0 T) (he0 : e 0 = 0)
    {de : ℝ → E} (he_d : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt e (de s) s)
    {L g : ℝ → ℝ} (hL_int : IntegrableOn L (Icc 0 T)) (hg_int : IntegrableOn g (Icc 0 T))
    (hL_nn : ∀ s, 0 ≤ L s) (hg_nn : ∀ s, 0 ≤ g s)
    (hbound : ∀ s ∈ Icc 0 T, ‖de s‖ ≤ L s * ‖e s‖ + C₀ * g s) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖e t‖ ≤ (C₀ * ∫ s in (0 : ℝ)..T, g s) * Real.exp (∫ s in (0 : ℝ)..T, L s) := by
  have he_norm_cont : ContinuousOn (fun s ↦ ‖e s‖) (Icc 0 T) := by
    have h := he_ac.continuousOn.norm; rwa [uIcc_of_le hT] at h
  have hgron : ∀ r ∈ Icc 0 T,
      ‖e r‖ ≤ (C₀ * ∫ s in (0 : ℝ)..T, g s) + ∫ s in (0 : ℝ)..r, L s * ‖e s‖ := by
    intro r hr
    have hr_sub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have he_ac_r : AbsolutelyContinuousOnInterval e 0 r :=
      he_ac.mono (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact hr_sub)
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (e r)
    let f : ℝ → ℝ := fun s ↦ φ (e s)
    have hf_ac : AbsolutelyContinuousOnInterval f 0 r :=
      φ.lipschitzWith.comp_absolutelyContinuousOnInterval he_ac_r
    have hf_sub : ∫ s in (0 : ℝ)..r, deriv f s = ‖e r‖ := by
      rw [hf_ac.integral_deriv_eq_sub]
      dsimp only [f]
      rw [hφ_eq, he0, map_zero, sub_zero]; rfl
    have hL_e_int : IntegrableOn (fun s ↦ L s * ‖e s‖) (Icc 0 r) :=
      (hL_int.mono_set hr_sub).mul_continuousOn (he_norm_cont.mono hr_sub) isCompact_Icc
    have hg_r_int : IntegrableOn (fun s ↦ C₀ * g s) (Icc 0 r) :=
      (hg_int.mono_set hr_sub).const_mul C₀
    have h_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 r),
        deriv f s ≤ L s * ‖e s‖ + C₀ * g s := by
      have he_d_ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 r), HasDerivAt e (de s) s :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hr_sub) he_d
      filter_upwards [he_d_ioc, ae_restrict_mem measurableSet_Ioc] with s hs hs_mem
      have hfd : HasDerivAt f (φ (de s)) s := φ.hasFDerivAt.comp_hasDerivAt s hs
      rw [hfd.deriv]
      calc φ (de s) ≤ |φ (de s)| := le_abs_self _
        _ = ‖φ (de s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖de s‖ := φ.le_opNorm _
        _ ≤ 1 * ‖de s‖ := mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)
        _ = ‖de s‖ := one_mul _
        _ ≤ L s * ‖e s‖ + C₀ * g s := hbound s (hr_sub ⟨hs_mem.1.le, hs_mem.2⟩)
    have hg_mono : (∫ s in (0 : ℝ)..r, g s) ≤ ∫ s in (0 : ℝ)..T, g s := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set (hg_int.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall hg_nn)
        (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioc_right hr.2 hs)
    have h_int_mono :
        (∫ s in (0 : ℝ)..r, deriv f s) ≤ ∫ s in (0 : ℝ)..r, (L s * ‖e s‖ + C₀ * g s) := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      exact integral_mono_ae hf_ac.intervalIntegrable_deriv.1
        ((hL_e_int.add hg_r_int).mono_set Ioc_subset_Icc_self) h_ae
    calc ‖e r‖ = ∫ s in (0 : ℝ)..r, deriv f s := hf_sub.symm
      _ ≤ ∫ s in (0 : ℝ)..r, (L s * ‖e s‖ + C₀ * g s) := h_int_mono
      _ = (∫ s in (0 : ℝ)..r, L s * ‖e s‖) + C₀ * ∫ s in (0 : ℝ)..r, g s := by
          rw [intervalIntegral.integral_add
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr hL_e_int)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr hg_r_int),
            intervalIntegral.integral_const_mul]
      _ ≤ (C₀ * ∫ s in (0 : ℝ)..T, g s) + ∫ s in (0 : ℝ)..r, L s * ‖e s‖ := by
          have := mul_le_mul_of_nonneg_left hg_mono hC₀; linarith
  intro t ht
  have hg_le := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖e s‖) (k := L) (a := 0) (b := T) (C := C₀ * ∫ s in (0 : ℝ)..T, g s)
    he_norm_cont hL_int (Eventually.of_forall hL_nn) hgron t ht
  have hexp_mono : Real.exp (∫ s in (0 : ℝ)..t, L s) ≤ Real.exp (∫ s in (0 : ℝ)..T, L s) := by
    refine Real.exp_le_exp.mpr ?_
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set (hL_int.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall hL_nn)
      (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioc_right ht.2 hs)
  have hg_nn_int : 0 ≤ C₀ * ∫ s in (0 : ℝ)..T, g s :=
    mul_nonneg hC₀ (intervalIntegral.integral_nonneg hT fun _ _ ↦ hg_nn _)
  exact hg_le.trans (mul_le_mul_of_nonneg_left hexp_mono hg_nn_int)

end Papers.arxiv_2208_05281
