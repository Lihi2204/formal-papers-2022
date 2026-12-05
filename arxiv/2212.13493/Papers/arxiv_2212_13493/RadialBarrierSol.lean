module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.RadialBarrierProfile

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Weak $\varphi$-Laplacian Equation for the Radial Barrier

Proof that $v(x) = \tilde{w}(x) + c$ is a weak solution of
$\Delta_\varphi v = \chi_{B_{r_2} \setminus B_{r_1}} \mathcal{F}$ in $B_{r_2}$
(`arXiv:2212.13493`, Section 3, Lemma 3.3, `main.tex:1456-1479, 1704-1740`).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology ENNReal NNReal InnerProductSpace Gradient Distributions

namespace Papers.arxiv_2212_13493

open TauCeti

public section

/-! ### 2. Weak $\varphi$-Laplacian equation for `radialBarrierExt + c` (`main.tex:1704-1740`) -/

section RadialWeakPDE
private noncomputable def barrierSmoothStep (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 1 / 4))

private theorem contDiff_barrierSmoothStep : ContDiff ℝ (↑(⊤ : ℕ∞)) barrierSmoothStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem barrierSmoothStep_nonneg (t : ℝ) : 0 ≤ barrierSmoothStep t :=
  Real.smoothTransition.nonneg _

private theorem barrierSmoothStep_le_one (t : ℝ) : barrierSmoothStep t ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem barrierSmoothStep_of_le {t : ℝ} (ht : t ≤ 1 / 4) : barrierSmoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem barrierSmoothStep_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : barrierSmoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem exists_bound_deriv_barrierSmoothStep :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖deriv barrierSmoothStep t‖ ≤ K := by
  have hcont : Continuous (deriv barrierSmoothStep) :=
    (contDiff_one_iff_deriv.mp (contDiff_barrierSmoothStep.of_le (by simp))).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C, hC0, fun t ↦ ?_⟩
  by_cases ht0 : t < 0
  · have h0 : deriv barrierSmoothStep t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_, deriv_const]
      filter_upwards [Iio_mem_nhds (by linarith : t < 1 / 4)] with s hs
      exact barrierSmoothStep_of_le hs.le
    rw [h0, norm_zero]; exact hC0
  by_cases ht1 : 1 < t
  · have h0 : deriv barrierSmoothStep t = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)) ?_, deriv_const]
      filter_upwards [Ioi_mem_nhds (by linarith : 3 / 4 < t)] with s hs
      exact barrierSmoothStep_of_ge hs.le
    rw [h0, norm_zero]; exact hC0
  exact hC t ⟨not_lt.mp ht0, not_lt.mp ht1⟩

private lemma trace_smulRight_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) ((L.smulRight v).toLinearMap) = L v := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right, mul_comm (L _)]
  have hsum : ∑ i, inner ℝ (b i) v * L (b i) = L (∑ i, inner ℝ (b i) v • b i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hrepr : ∑ i, inner ℝ (b i) v • b i = v := by
    simpa [OrthonormalBasis.repr_apply_apply] using b.sum_repr v
  rw [hsum, hrepr]

private noncomputable def radVectorField (n : ℕ) (r₁ Fcal : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal) • x

private lemma contDiffAt_radVectorField {n : ℕ} [NeZero n] (r₁ Fcal : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (radVectorField n r₁ Fcal) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hx_norm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have hdiv : ContDiffAt ℝ (↑(⊤ : ℕ∞))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖y‖ ^ n)) x :=
    ((hnorm.pow n).sub contDiffAt_const).div (contDiffAt_const.mul (hnorm.pow n)) (by positivity)
  exact (hdiv.mul (contDiffAt_const (c := Fcal))).smul contDiffAt_id

private lemma trace_fderiv_radVectorField {n : ℕ} [NeZero n] (r₁ Fcal : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (radVectorField n r₁ Fcal) x).toLinearMap = Fcal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let L0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (-(n : ℝ) * ‖x‖ ^ (-(n : ℝ) - 2)) • innerSL ℝ x
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ n)⁻¹) L0 x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ n)⁻¹) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-(n : ℝ)) := by
      ext y; rw [Real.rpow_neg (norm_nonneg y), Real.rpow_natCast]
    rw [heq]; exact TauCeti.hasFDerivAt_norm_rpow_of_ne (-(n : ℝ)) hx
  have hW : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ n)⁻¹ • y)
      ((‖x‖ ^ n)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + L0.smulRight x) x :=
    hinv.smul (hasFDerivAt_id x)
  have hV_eq : radVectorField n r₁ Fcal = fun y : EuclideanSpace ℝ (Fin n) ↦
      (Fcal / (n : ℝ)) • y - (r₁ ^ n * Fcal / (n : ℝ)) • ((‖y‖ ^ n)⁻¹ • y) := by
    ext y i; dsimp [radVectorField]
    by_cases hy : y = 0
    · subst hy; simp
    · have hy_ne : ‖y‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hy)
      field_simp [hn_pos.ne', hy_ne]
  have hV : HasFDerivAt (radVectorField n r₁ Fcal)
      ((Fcal / (n : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        (r₁ ^ n * Fcal / (n : ℝ)) •
          ((‖x‖ ^ n)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + L0.smulRight x))
      x := by
    rw [hV_eq]
    exact ((hasFDerivAt_id x).const_smul (Fcal / (n : ℝ))).sub
      (hW.const_smul (r₁ ^ n * Fcal / (n : ℝ)))
  rw [hV.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_add, map_sub, map_smul, map_add, smul_eq_mul,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin,
    trace_smulRight_apply]
  have hL0x : L0 x = -(n : ℝ) * (‖x‖ ^ n)⁻¹ := by
    dsimp [L0]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    have h1 : ‖x‖ ^ (-(n : ℝ) - 2) * ‖x‖ ^ 2 = (‖x‖ ^ n)⁻¹ := by
      rw [← Real.rpow_two ‖x‖, ← Real.rpow_add hx_norm_pos]
      have hexp : -(n : ℝ) - 2 + 2 = -(n : ℝ) := by ring
      rw [hexp, Real.rpow_neg hx_norm_pos.le, Real.rpow_natCast]
    calc -(n : ℝ) * ‖x‖ ^ (-(n : ℝ) - 2) * ‖x‖ ^ 2
        = -(n : ℝ) * (‖x‖ ^ (-(n : ℝ) - 2) * ‖x‖ ^ 2) := by ring
      _ = -(n : ℝ) * (‖x‖ ^ n)⁻¹ := by rw [h1]
  rw [hL0x]
  have hcancel : (‖x‖ ^ n)⁻¹ * (n : ℝ) + -(n : ℝ) * (‖x‖ ^ n)⁻¹ = 0 := by ring
  rw [hcancel, mul_zero, sub_zero]
  field_simp [hn_pos.ne']

private lemma norm_radVectorField_le {n : ℕ} [NeZero n] {r₁ Fcal r₂ : ℝ} (hr₁ : 0 < r₁)
    (hF : 0 ≤ Fcal) {x : EuclideanSpace ℝ (Fin n)} (hx : r₁ < ‖x‖) (hxB : ‖x‖ < r₂) :
    ‖radVectorField n r₁ Fcal x‖ ≤ (r₂ ^ n / ((n : ℝ) * r₁ ^ n) * Fcal) * r₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hx_pos : 0 < ‖x‖ := hr₁.trans hx
  have hr₂_pos : 0 < r₂ := hx_pos.trans hxB
  dsimp [radVectorField]
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg
    (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr₁.le hx.le n)) (by positivity)) hF)]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) ?_ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le hx.le n) hn_pos.le)) hF)
    hxB.le (norm_nonneg x) (by positivity)
  linarith [pow_le_pow_left₀ (norm_nonneg x) hxB.le n, pow_nonneg hr₁.le n]

private lemma isWeakPhiSol_radialBarrier_smooth_eq {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) {r₁ Fcal r₂ : ℝ} (hr₁ : 0 < r₁) (hF : 0 ≤ Fcal)
    (η : 𝓓(openBallOpens (n := n) r₂, ℝ)) :
    -∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
        inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (∇ (η : _ → ℝ) x) =
      ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
        (if r₁ < ‖x‖ then Fcal else 0) * (η : _ → ℝ) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨K_step, hK_nonneg, hK_step⟩ := exists_bound_deriv_barrierSmoothStep
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
  let χ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m x ↦ barrierSmoothStep ((‖x‖ - r₁) / ε m)
  let Y : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun m x ↦ χ m x • radVectorField n r₁ Fcal x
  have hχ_zero_ball : ∀ m x, ‖x‖ < r₁ + ε m / 4 → χ m x = 0 := fun m x hx ↦
    barrierSmoothStep_of_le ((div_le_iff₀ (hε_pos m)).mpr (by linarith))
  have hY_contDiff : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (Y m) := fun m ↦ by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < r₁ + ε m / 4
    · refine contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      dsimp [Y]; rw [hχ_zero_ball m y hy, zero_smul]
    · have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [not_lt.mp hx, hε_pos m])
      have hχ_cd : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (χ m) x :=
        contDiff_barrierSmoothStep.contDiffAt.comp x
          (((contDiffAt_norm ℝ hx_ne).sub contDiffAt_const).div_const _)
      exact hχ_cd.smul (contDiffAt_radVectorField r₁ Fcal hx_ne)
  have hY_trace : ∀ m x,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ (Y m) x).toLinearMap =
        if r₁ < ‖x‖ then
          deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹ *
            inner ℝ (‖x‖⁻¹ • x) (radVectorField n r₁ Fcal x) + χ m x * Fcal
        else 0 := fun m x ↦ by
    by_cases hx : r₁ < ‖x‖
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hr₁.trans hx).ne'
      have hχ_fd : HasFDerivAt (χ m)
          ((deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)) x := by
        have h1 : HasDerivAt (fun t ↦ barrierSmoothStep ((t - r₁) / ε m))
            (deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹) ‖x‖ := by
          have hbase : HasDerivAt barrierSmoothStep
              (deriv barrierSmoothStep ((‖x‖ - r₁) / ε m)) ((‖x‖ - r₁) / ε m) :=
            ((contDiff_barrierSmoothStep.differentiable (by simp)).differentiableAt).hasDerivAt
          have hd := hbase.comp ‖x‖ (((hasDerivAt_id ‖x‖).sub_const r₁).div_const (ε m))
          simpa only [Function.comp_def, id_eq, one_div] using hd
        exact h1.comp_hasFDerivAt x (hasFDerivAt_norm_radial hx_ne)
      have hV_fd : HasFDerivAt (radVectorField n r₁ Fcal)
          (fderiv ℝ (radVectorField n r₁ Fcal) x) x :=
        ((contDiffAt_radVectorField r₁ Fcal hx_ne).differentiableAt (by simp)).hasFDerivAt
      have hY_fd : HasFDerivAt (Y m)
          (χ m x • fderiv ℝ (radVectorField n r₁ Fcal) x +
            ((deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹) •
              (‖x‖⁻¹ • innerSL ℝ x)).smulRight (radVectorField n r₁ Fcal x)) x :=
        hχ_fd.smul hV_fd
      rw [hY_fd.fderiv]
      simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
        map_add, map_smul, smul_eq_mul, trace_smulRight_apply,
        trace_fderiv_radVectorField r₁ Fcal hx_ne, smul_apply, innerSL_apply_apply,
        real_inner_smul_left]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      have h0 : fderiv ℝ (Y m) x = 0 := by
        refine HasFDerivAt.fderiv ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin n)) x
          ).congr_of_eventuallyEq ?_)
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < r₁ + ε m / 4} :=
          isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds (lt_of_le_of_lt (not_lt.mp hx)
          (lt_add_of_pos_right r₁ (div_pos (hε_pos m) (by norm_num))))] with y hy
        dsimp [Y]; rw [hχ_zero_ball m y hy, zero_smul]
      rw [h0]; change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) 0 = 0; rw [map_zero]
  have htr_cont : Continuous ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))).comp
      (ContinuousLinearMap.coeLM ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  have h_ibp_m : ∀ m,
      ∫ x, (inner ℝ (∇ (η : _ → ℝ) x) (Y m x) +
        (η : _ → ℝ) x *
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ (Y m) x).toLinearMap) ∂volume =
        0 := by
    intro m
    have hw : HasWeakFDerivOn volume (openBallOpens r₂) (Y m) (fderiv ℝ (Y m)) :=
      hasWeakFDerivOn_of_differentiableOn
        ((((hY_contDiff m).of_le (by simp)).continuous_fderiv
          one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ ((hY_contDiff m).differentiable (by simp)).differentiableAt
    have hweak := hw.integral_inner_gradient_eq_neg_integral_smul_trace η
    have hint1 : Integrable (fun x ↦ inner ℝ (∇ (η : _ → ℝ) x) (Y m x)) volume := by
      have hdir := hw.hasWeakLineDerivOn
      set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
      have heq : (fun x ↦ inner ℝ (∇ (η : _ → ℝ) x) (Y m x)) =
          fun x ↦ ∑ i, lineDeriv ℝ (η : _ → ℝ) x (b i) • inner ℝ (b i) (Y m x) := by
        ext x
        have hline : ∀ v, lineDeriv ℝ (η : _ → ℝ) x v = fderiv ℝ (η : _ → ℝ) x v := fun v ↦
          (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        have hfd : ∀ v, fderiv ℝ (η : _ → ℝ) x v = inner ℝ (∇ (η : _ → ℝ) x) v := fun v ↦ by
          rw [← _root_.toDual_gradient (𝕜 := ℝ) (f := (η : _ → ℝ)) (x := x),
            InnerProductSpace.toDual_apply_apply]
        simp only [hline, hfd, smul_eq_mul]
        exact (b.sum_inner_mul_inner _ _).symm
      rw [heq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hdir (b i)).clm_comp (innerSL ℝ (b i))).locallyIntegrableOn η (b i)
    have hint2 : Integrable (fun x ↦ (η : _ → ℝ) x •
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ (Y m) x).toLinearMap) volume :=
      η.integrable_smul ((htr_cont.comp (((hY_contDiff m).of_le (by simp)).continuous_fderiv
        one_ne_zero)).locallyIntegrable.locallyIntegrableOn _)
    have hadd := integral_add hint1 hint2
    simp only [smul_eq_mul] at hadd hweak
    rw [hadd, hweak, neg_add_cancel]
  obtain ⟨M_η, hM_η_nn, hη_bdd, hgradη_bdd⟩ :=
    (η.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport
  have hη_supp : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ → (η : _ → ℝ) x = 0 :=
    fun x hx ↦ by_contra fun hne ↦
      hx (η.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hne)))
  have hgradη_supp : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂ →
      ∇ (η : _ → ℝ) x = 0 := fun x hx ↦ by_contra fun hne ↦ by
    have hmem : x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) := by
      have hfd : tsupport (fderiv ℝ (η : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
          tsupport (η : EuclideanSpace ℝ (Fin n) → ℝ) :=
        tsupport_fderiv_subset ℝ
      have hts : tsupport (fun y ↦ ∇ (η : _ → ℝ) y) ⊆ tsupport (η : _ → ℝ) := by
        change tsupport ((fun L ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) ∘
          fderiv ℝ (η : _ → ℝ)) ⊆ tsupport (η : _ → ℝ)
        exact (tsupport_comp_subset (map_zero _) _).trans hfd
      exact η.tsupport_subset (hts (subset_tsupport _ (Function.mem_support.mpr hne)))
    exact hx hmem
  set B_V : ℝ := ((max r₂ 0) ^ n / ((n : ℝ) * r₁ ^ n) * Fcal) * (max r₂ 0)
  have hB_V_nn : 0 ≤ B_V := by dsimp [B_V]; positivity
  set domConst : ℝ := M_η * B_V + M_η * (K_step * Fcal + Fcal)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂).indicator (fun _ ↦ domConst)
  have hcont_g : Continuous (fun x ↦ ∇ (η : _ → ℝ) x) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((η.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)
  have h_lim : Tendsto (fun m ↦ ∫ x, (inner ℝ (∇ (η : _ → ℝ) x) (Y m x) +
      (η : _ → ℝ) x *
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ (Y m) x).toLinearMap) ∂volume)
      atTop (𝓝 (∫ x, (inner ℝ (∇ (η : _ → ℝ) x)
          (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) +
        (η : _ → ℝ) x * (if r₁ < ‖x‖ then Fcal else 0)) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence bound (fun m ↦ ?_)
      (integrableOn_const (C := domConst) (hs := measure_ball_lt_top.ne) |>.integrable_indicator
        Metric.isOpen_ball.measurableSet) (fun m ↦ ?_) ?_
    · exact ((hcont_g.inner (hY_contDiff m).continuous).add (η.continuous.mul
        (htr_cont.comp (((hY_contDiff m).of_le (by simp)).continuous_fderiv
          one_ne_zero)))).aestronglyMeasurable
    · filter_upwards with x
      rw [hY_trace m x]
      by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂
      · dsimp [bound]; rw [Set.indicator_of_mem hxB]
        rw [Metric.mem_ball, dist_zero_right] at hxB
        by_cases hx : r₁ < ‖x‖
        · simp only [hx, ↓reduceIte]
          have hV_norm : ‖radVectorField n r₁ Fcal x‖ ≤ B_V :=
            (norm_radVectorField_le hr₁ hF hx hxB).trans_eq
              (by dsimp [B_V]; rw [max_eq_left ((norm_nonneg x).trans_lt hxB).le])
          have hterm1 : ‖inner ℝ (∇ (η : _ → ℝ) x) (Y m x)‖ ≤ M_η * B_V := by
            dsimp [Y]
            rw [real_inner_smul_right, abs_mul,
              abs_of_nonneg (barrierSmoothStep_nonneg _)]
            calc barrierSmoothStep ((‖x‖ - r₁) / ε m) * |inner ℝ (∇ (η : _ → ℝ) x)
                  (radVectorField n r₁ Fcal x)|
                ≤ 1 * (‖∇ (η : _ → ℝ) x‖ * ‖radVectorField n r₁ Fcal x‖) :=
                  mul_le_mul (barrierSmoothStep_le_one _) (abs_real_inner_le_norm _ _)
                    (abs_nonneg _) zero_le_one
              _ ≤ M_η * B_V := by
                  rw [one_mul]; exact mul_le_mul (hgradη_bdd x) hV_norm (norm_nonneg _) hM_η_nn
          have hderiv_term : |deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹ *
              inner ℝ (‖x‖⁻¹ • x) (radVectorField n r₁ Fcal x)| ≤ K_step * Fcal := by
            by_cases hx_hi : ‖x‖ < r₁ + ε m
            · have hV_small : ‖radVectorField n r₁ Fcal x‖ ≤ ε m * Fcal := by
                dsimp [radVectorField]
                rw [norm_smul, Real.norm_of_nonneg (mul_nonneg
                  (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr₁.le hx.le n)) (by positivity))
                  hF)]
                have hx_pos : 0 < ‖x‖ := hr₁.trans hx
                have hpow : ‖x‖ ^ (n - 1) * ‖x‖ = ‖x‖ ^ n := by
                  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
                have h1 : (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal * ‖x‖ =
                    (‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ (n - 1)) * Fcal := by
                  rw [← hpow]; field_simp [hn_pos.ne', hx_pos.ne']
                rw [h1]
                exact mul_le_mul_of_nonneg_right
                  ((radialBarrierArg_le_sub (n := n) hr₁ hx.le).trans (by linarith)) hF
              have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
                have hx_pos : 0 < ‖x‖ := hr₁.trans hx
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
                  inv_mul_cancel₀ hx_pos.ne']
              rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hε_pos m))]
              calc ‖deriv barrierSmoothStep ((‖x‖ - r₁) / ε m)‖ * (ε m)⁻¹ *
                    |inner ℝ (‖x‖⁻¹ • x) (radVectorField n r₁ Fcal x)|
                  ≤ K_step * (ε m)⁻¹ * (1 * (ε m * Fcal)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right
                      (hK_step _) (inv_nonneg.mpr (hε_pos m).le))
                      ((abs_real_inner_le_norm _ _).trans
                        (mul_le_mul hunit hV_small (norm_nonneg _) zero_le_one))
                      (abs_nonneg _) (by positivity)
                _ = K_step * Fcal := by field_simp [(hε_pos m).ne']
            · have h0 : deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) = 0 := by
                rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)) ?_, deriv_const]
                have hgt34 : 3 / 4 < (‖x‖ - r₁) / ε m :=
                  (div_lt_div_iff₀ (by norm_num) (hε_pos m)).mpr (by linarith [not_lt.mp hx_hi])
                filter_upwards [Ioi_mem_nhds hgt34] with s hs
                exact barrierSmoothStep_of_ge (le_of_lt (mem_Ioi.mp hs))
              simp [h0, mul_nonneg hK_nonneg hF]
          have hterm2 : ‖(η : _ → ℝ) x *
              (deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹ *
                inner ℝ (‖x‖⁻¹ • x) (radVectorField n r₁ Fcal x) + χ m x * Fcal)‖ ≤
              M_η * (K_step * Fcal + Fcal) := by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul (hη_bdd x) ((abs_add_le _ _).trans (add_le_add hderiv_term ?_))
              (abs_nonneg _) hM_η_nn
            dsimp [χ]
            rw [abs_mul, abs_of_nonneg (barrierSmoothStep_nonneg _), abs_of_nonneg hF]
            exact mul_le_of_le_one_left hF (barrierSmoothStep_le_one _)
          exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
        · have hχ0 : χ m x = 0 := hχ_zero_ball m x (lt_of_le_of_lt (not_lt.mp hx)
            (lt_add_of_pos_right r₁ (div_pos (hε_pos m) (by norm_num))))
          have hY0 : Y m x = 0 := by dsimp [Y]; rw [hχ0, zero_smul]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, hY0, inner_zero_right, mul_zero,
            add_zero, abs_zero]
          dsimp [domConst]; positivity
      · dsimp [bound]; rw [Set.indicator_of_notMem hxB, hη_supp x hxB, hgradη_supp x hxB]
        simp
    · filter_upwards with x
      simp_rw [hY_trace, phiLaplaceVec_radialBarrierGrad hφ hr₁ hF]
      by_cases hx : r₁ < ‖x‖
      · simp only [hx, ↓reduceIte]
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((‖x‖ - r₁)⁻¹)
        have hgt1 : ∀ m ≥ M₀, 1 < (‖x‖ - r₁) / ε m := fun m hm ↦ by
          dsimp [ε]; rw [div_inv_eq_mul]
          have hsub_pos : 0 < ‖x‖ - r₁ := sub_pos.mpr hx
          have h1 : (‖x‖ - r₁)⁻¹ < (m : ℝ) + 1 :=
            hM₀.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hm])
          exact (inv_lt_iff_one_lt_mul₀' hsub_pos).mp h1
        have hχ_ev : ∀ᶠ m in atTop, χ m x = 1 :=
          eventually_atTop.mpr ⟨M₀, fun m hm ↦ barrierSmoothStep_of_ge (by linarith [hgt1 m hm])⟩
        have hd_ev : ∀ᶠ m in atTop, deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) = 0 :=
          eventually_atTop.mpr ⟨M₀, fun m hm ↦ by
            rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ)) ?_, deriv_const]
            filter_upwards [Ioi_mem_nhds (hgt1 m hm)] with s hs
            exact barrierSmoothStep_of_ge (by linarith [mem_Ioi.mp hs])⟩
        have hev_eq : ∀ᶠ m in atTop,
            inner ℝ (∇ (η : _ → ℝ) x) (Y m x) + (η : _ → ℝ) x *
              (deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹ *
                inner ℝ (‖x‖⁻¹ • x) (radVectorField n r₁ Fcal x) + χ m x * Fcal) =
            inner ℝ (∇ (η : _ → ℝ) x) (radVectorField n r₁ Fcal x) + (η : _ → ℝ) x * Fcal := by
          filter_upwards [hχ_ev, hd_ev] with m hχ1 hd0
          dsimp [Y]; rw [hχ1, hd0, one_smul, zero_mul, zero_mul, zero_add, one_mul]
        exact tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)
      · have h_rhs_if : (if r₁ < ‖x‖ then Fcal else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hx
        rw [h_rhs_if]
        have hev0 : ∀ᶠ m in atTop,
            inner ℝ (∇ (η : _ → ℝ) x) (Y m x) + (η : _ → ℝ) x *
              (if r₁ < ‖x‖ then
                deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹ *
                  inner ℝ (‖x‖⁻¹ • x) (radVectorField n r₁ Fcal x) + χ m x * Fcal
              else 0) =
            inner ℝ (∇ (η : _ → ℝ) x) (0 : EuclideanSpace ℝ (Fin n)) + (η : _ → ℝ) x * 0 := by
          filter_upwards with m
          have hχ0 : χ m x = 0 := hχ_zero_ball m x (lt_of_le_of_lt (not_lt.mp hx)
            (lt_add_of_pos_right r₁ (div_pos (hε_pos m) (by norm_num))))
          have hY0 : Y m x = 0 := by dsimp [Y]; rw [hχ0, zero_smul]
          rw [hY0, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        have hlim0 : Tendsto (fun m ↦ inner ℝ (∇ (η : _ → ℝ) x) (Y m x) + (η : _ → ℝ) x *
            (if r₁ < ‖x‖ then
              deriv barrierSmoothStep ((‖x‖ - r₁) / ε m) * (ε m)⁻¹ *
                inner ℝ (‖x‖⁻¹ • x) (radVectorField n r₁ Fcal x) + χ m x * Fcal
            else 0)) atTop
            (𝓝 (inner ℝ (∇ (η : _ → ℝ) x) (0 : EuclideanSpace ℝ (Fin n)) + (η : _ → ℝ) x * 0)) :=
          (tendsto_const_nhds (x :=
            inner ℝ (∇ (η : _ → ℝ) x) (0 : EuclideanSpace ℝ (Fin n)) + (η : _ → ℝ) x * 0)).congr'
            (hev0.mono fun _ h ↦ h.symm)
        simpa [hx] using hlim0
  have h_int_zero :
      ∫ x, (inner ℝ (∇ (η : _ → ℝ) x)
          (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) +
        (η : _ → ℝ) x * (if r₁ < ‖x‖ then Fcal else 0)) ∂volume = 0 :=
    tendsto_nhds_unique (h_lim.congr fun m ↦ h_ibp_m m) tendsto_const_nhds
  have hset1 : ∫ x in (openBallOpens (n := n) r₂ : Set _),
      inner ℝ (∇ (η : _ → ℝ) x) (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) =
      ∫ x, inner ℝ (∇ (η : _ → ℝ) x)
        (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) ∂volume := by
    simpa [real_inner_comm] using
      TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient η
        (phiLaplaceVec φ ∘ radialBarrierGrad n φ r₁ Fcal) η.tsupport_subset
  have hset2 : ∫ x in (openBallOpens (n := n) r₂ : Set _),
      (if r₁ < ‖x‖ then Fcal else 0) * (η : _ → ℝ) x =
      ∫ x, (η : _ → ℝ) x * (if r₁ < ‖x‖ then Fcal else 0) ∂volume := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    · exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    · rw [coe_openBallOpens] at hx; rw [hη_supp x hx, mul_zero]
  have hint_a : Integrable (fun x ↦ inner ℝ (∇ (η : _ → ℝ) x)
      (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x))) volume := by
    have hcont_flux : Continuous (fun x ↦
        phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) := by
      have heq2 : (fun x ↦ phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) =
          fun x ↦ (((max ‖x‖ r₁) ^ n - r₁ ^ n) / ((n : ℝ) * (max ‖x‖ r₁) ^ n) * Fcal) • x := by
        ext x; rw [phiLaplaceVec_radialBarrierGrad hφ hr₁ hF]
        by_cases hx : r₁ < ‖x‖
        · simp [hx, max_eq_left hx.le]
        · simp [hx, max_eq_right (not_lt.mp hx)]
      rw [heq2]
      have hmax_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ max ‖x‖ r₁) :=
        continuous_norm.max continuous_const
      refine Continuous.smul (Continuous.mul (Continuous.div
        ((hmax_cont.pow n).sub continuous_const) (continuous_const.mul (hmax_cont.pow n))
        fun x ↦ ?_) continuous_const) continuous_id
      have hmx_pos : 0 < max ‖x‖ r₁ := hr₁.trans_le (le_max_right _ _)
      exact mul_ne_zero hn_pos.ne' (pow_ne_zero n hmx_pos.ne')
    have hball_fin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ≠ ⊤ :=
      measure_ball_lt_top.ne
    refine (integrableOn_const (hs := hball_fin) (C := M_η * B_V)).integrable_indicator
      Metric.isOpen_ball.measurableSet |>.mono' (hcont_g.inner hcont_flux).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂
    · rw [Set.indicator_of_mem hxB, phiLaplaceVec_radialBarrierGrad hφ hr₁ hF]
      rw [Metric.mem_ball, dist_zero_right] at hxB
      split_ifs with hx
      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hgradη_bdd x)
          ((norm_radVectorField_le hr₁ hF hx hxB).trans_eq
            (by dsimp [B_V]; rw [max_eq_left ((norm_nonneg x).trans_lt hxB).le]))
          (norm_nonneg _) hM_η_nn)
      · rw [inner_zero_right, norm_zero]; exact mul_nonneg hM_η_nn hB_V_nn
    · rw [Set.indicator_of_notMem hxB, hgradη_supp x hxB]; simp
  have hint_b : Integrable (fun x ↦ (η : _ → ℝ) x * (if r₁ < ‖x‖ then Fcal else 0)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (η : _ → ℝ) x * (if r₁ < ‖x‖ then Fcal else 0))
        volume :=
      η.continuous.aestronglyMeasurable.mul
        ((Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
          measurable_const measurable_const).aestronglyMeasurable)
    have hball_fin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂) ≠ ⊤ :=
      measure_ball_lt_top.ne
    refine (integrableOn_const (hs := hball_fin) (C := M_η * Fcal)).integrable_indicator
      Metric.isOpen_ball.measurableSet |>.mono' hmeas ?_
    filter_upwards with x
    by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₂
    · rw [Set.indicator_of_mem hxB, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hη_bdd x) ?_ (abs_nonneg _) hM_η_nn
      split_ifs <;> simp [abs_of_nonneg hF, hF]
    · rw [Set.indicator_of_notMem hxB, hη_supp x hxB]; simp
  rw [integral_add hint_a hint_b] at h_int_zero
  have hcomm : ∫ x in (openBallOpens (n := n) r₂ : Set _),
      inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (∇ (η : _ → ℝ) x) =
      ∫ x, inner ℝ (∇ (η : _ → ℝ) x)
        (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) ∂volume := by
    rw [← hset1]
    exact setIntegral_congr_fun (openBallOpens (n := n) r₂).isOpen.measurableSet fun x _ ↦
      real_inner_comm _ _
  rw [hset1, hset2] at *
  linarith

/-- Weak radial PDE (`main.tex:1456-1479, 1704-1740`): for any $c \in \mathbb{R}$,
$v(x) = \tilde{w}(x) + c$ is a weak solution of
$\Delta_\varphi v = \chi_{B_{r_2} \setminus B_{r_1}} \mathcal{F}$ in $B_{r_2}$. -/
theorem isWeakPhiSol_radialBarrierExt_add_const {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (hφ : IsPhiProfile n φ) {r₁ Fcal r₂ : ℝ} (hr₁ : 0 < r₁) (hF : 0 ≤ Fcal) (c : ℝ) :
    IsWeakPhiSol (openBallOpens r₂) φ (fun x _ ↦ if r₁ < ‖x‖ then Fcal else 0)
      (fun x ↦ radialBarrierExt n φ r₁ Fcal x + c)
      (radialBarrierGrad n φ r₁ Fcal) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨w, hw_val, hw_grad⟩ := memW11loc_radialBarrierExt hφ hr₁ hF r hr
    have hsub : omegaBall (openBallOpens (n := n) r₂) r ≤ omegaBall ⊤ r :=
      fun _ hx ↦ ⟨Set.mem_univ _, hx.2⟩
    let w_loc : W1p volume (omegaBall (openBallOpens r₂) r) 1 := W1p.restrictL hsub w
    have hfin : IsFiniteMeasure
        (volume.restrict ((omegaBall (openBallOpens (n := n) r₂) r : Opens _) :
          Set (EuclideanSpace ℝ (Fin n)))) :=
      isFiniteMeasure_restrict.mpr ((measure_mono (Set.inter_subset_right :
        ((omegaBall (openBallOpens (n := n) r₂) r : Opens _) :
          Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 r)).trans_lt
        measure_ball_lt_top).ne
    refine ⟨w_loc + W1p.const c, ?_, ?_⟩
    · filter_upwards [W1p.value_add_const_ae w_loc c, W1p.value_restrictL_ae hsub w,
        ae_restrict_of_ae
          ((ae_restrict_iff' (omegaBall (n := n) ⊤ r).isOpen.measurableSet).mp hw_val),
        ae_restrict_mem (omegaBall (n := n) (openBallOpens r₂) r).isOpen.measurableSet]
        with x h1 h2 h3 (hx : x ∈ (omegaBall (n := n) (openBallOpens r₂) r : Set _))
      rw [h1, h2, h3 ⟨Set.mem_univ _, hx.2⟩]
    · rw [W1p.gradient_add_const]
      filter_upwards [W1p.gradient_restrictL_ae hsub w,
        ae_restrict_of_ae
          ((ae_restrict_iff' (omegaBall (n := n) ⊤ r).isOpen.measurableSet).mp hw_grad),
        ae_restrict_mem (omegaBall (n := n) (openBallOpens r₂) r).isOpen.measurableSet]
        with x h1 h2 (hx : x ∈ (omegaBall (n := n) (openBallOpens r₂) r : Set _))
      rw [h1, h2 ⟨Set.mem_univ _, hx.2⟩]
  · intro r _
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        radialBarrierExt n φ r₁ Fcal x + c) :=
      (continuous_radialBarrierExt hφ hr₁ Fcal).add continuous_const
    obtain ⟨M, hM⟩ := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r
      |>.exists_bound_of_continuousOn hcont.continuousOn
    refine memLp_top_of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem
      ((openBallOpens r₂).isOpen.inter Metric.isOpen_ball).measurableSet] with x hx
    exact hM x (Metric.ball_subset_closedBall hx.2)
  · intro r _
    rw [memLp_one_iff_integrable]
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        if r₁ < ‖x‖ then Fcal else 0)
        (volume.restrict ((openBallOpens (n := n) r₂ : Set _) ∩ Metric.ball 0 r)) :=
      (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
        measurable_const measurable_const).aestronglyMeasurable
    refine (integrableOn_const (C := Fcal) (hs := ((measure_mono inter_subset_right).trans_lt
      measure_ball_lt_top).ne)).mono' hmeas ?_
    filter_upwards with x
    split_ifs <;> simp [Real.norm_of_nonneg hF, hF]
  · intro r _
    rw [memLp_one_iff_integrable]
    have hφ_ext : Continuous (fun t : ℝ ↦ φ (max t 0)) :=
      hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
        fun t ↦ mem_Ici.mpr (le_max_right t 0)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        φ ‖radialBarrierGrad n φ r₁ Fcal x‖ * ‖radialBarrierGrad n φ r₁ Fcal x‖) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
          φ ‖radialBarrierGrad n φ r₁ Fcal x‖ * ‖radialBarrierGrad n φ r₁ Fcal x‖) =
          fun x ↦ φ (max ‖radialBarrierGrad n φ r₁ Fcal x‖ 0) *
            ‖radialBarrierGrad n φ r₁ Fcal x‖ := by
        ext x; rw [max_eq_left (norm_nonneg _)]
      rw [heq]
      exact (hφ_ext.comp (continuous_radialBarrierGrad hφ hr₁ Fcal).norm).mul
        (continuous_radialBarrierGrad hφ hr₁ Fcal).norm
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      fun _ hx ↦ Metric.ball_subset_closedBall hx.2
  · set B_flux : ℝ := ((max r₂ 0) ^ n / ((n : ℝ) * r₁ ^ n) * Fcal) * (max r₂ 0)
    have hB_flux_nn : 0 ≤ B_flux := by dsimp [B_flux]; positivity
    have hflux_bdd : ∀ x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
        ‖phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)‖ ≤ B_flux := by
      intro x hxB
      rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hxB
      rw [phiLaplaceVec_radialBarrierGrad hφ hr₁ hF]
      split_ifs with hx
      · exact (norm_radVectorField_le hr₁ hF hx hxB).trans_eq
          (by dsimp [B_flux]; rw [max_eq_left ((norm_nonneg x).trans_lt hxB).le])
      · rw [norm_zero]; exact hB_flux_nn
    have hmeas_flux : AEStronglyMeasurable
        (fun x ↦ phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x))
        (volume.restrict (openBallOpens (n := n) r₂)) := by
      have hm : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
          if r₁ < ‖x‖ then ((‖x‖ ^ n - r₁ ^ n) / ((n : ℝ) * ‖x‖ ^ n) * Fcal) • x else 0 :=
        Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
          ((((((measurable_norm.pow_const n).sub measurable_const).div
            (measurable_const.mul (measurable_norm.pow_const n))).mul measurable_const)).smul
            measurable_id)
          measurable_const
      exact hm.aestronglyMeasurable.congr (.of_forall fun x ↦
        (phiLaplaceVec_radialBarrierGrad hφ hr₁ hF x).symm)
    have hmeas_src : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        if r₁ < ‖x‖ then Fcal else 0)
        (volume.restrict (openBallOpens (n := n) r₂)) :=
      (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
        measurable_const measurable_const).aestronglyMeasurable
    let L₁ : W1p volume (openBallOpens r₂) 1 → ℝ := fun w ↦
      -∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
        inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w x)
    let L₂ : W1p volume (openBallOpens r₂) 1 → ℝ := fun w ↦
      ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
        (if r₁ < ‖x‖ then Fcal else 0) * W1p.value w x
    have hint₁ : ∀ w : W1p volume (openBallOpens r₂) 1, IntegrableOn (fun x ↦
        inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w x))
        (openBallOpens (n := n) r₂) volume := fun w ↦ by
      refine (memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient w))).norm.const_mul
        B_flux |>.mono' (hmeas_flux.inner (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x hx
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hflux_bdd x hx) (norm_nonneg _))
    have hint₂ : ∀ w : W1p volume (openBallOpens r₂) 1, IntegrableOn
        (fun x ↦ (if r₁ < ‖x‖ then Fcal else 0) * W1p.value w x)
        (openBallOpens (n := n) r₂) volume := fun w ↦ by
      refine (memLp_one_iff_integrable.mp (Lp.memLp (W1p.value w))).norm.const_mul Fcal |>.mono'
        (hmeas_src.mul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards with x
      change ‖(if r₁ < ‖x‖ then Fcal else 0) * W1p.value w x‖ ≤ Fcal * ‖W1p.value w x‖
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      split_ifs <;> simp [Real.norm_of_nonneg hF, hF]
    have hcont_of_lin : ∀ (L : W1p volume (openBallOpens (n := n) r₂) 1 → ℝ) (C : ℝ),
        0 ≤ C → (∀ w w₀, L w - L w₀ = L (w - w₀)) → (∀ w, |L w| ≤ C * ‖w‖) → Continuous L := by
      intro L C hC hsub hbdd
      refine continuous_iff_continuousAt.mpr fun w₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε / (C + 1), div_pos hε (by positivity), fun w hw ↦ ?_⟩
      rw [Real.dist_eq, hsub]
      calc |L (w - w₀)| ≤ C * ‖w - w₀‖ := hbdd (w - w₀)
        _ ≤ C * (ε / (C + 1)) := by
            rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_left hw.le hC
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hC, hε]
    have hL₁_cont : Continuous L₁ := by
      refine hcont_of_lin L₁ B_flux hB_flux_nn (fun w w₀ ↦ ?_) (fun w ↦ ?_)
      · change (-∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w x)) -
          (-∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w₀ x)) = _
        have hneg : ∀ a b : ℝ, -a - -b = -(a - b) := fun a b ↦ by ring
        rw [hneg, ← integral_sub (hint₁ w) (hint₁ w₀)]
        change -∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            (inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w x) -
              inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w₀ x)) =
          -∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x))
              (W1p.gradient (w - w₀) x)
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (W1p.gradient w) (W1p.gradient w₀)] with x hx
        rw [W1p.gradient_sub, hx, Pi.sub_apply, inner_sub_right]
      · change |-∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w x)| ≤
          B_flux * ‖w‖
        rw [abs_neg]
        have hgn : ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient w x‖ = ‖W1p.gradient w‖ := by
          rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), Lp.norm_def,
            eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        have hi : ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            ‖inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (W1p.gradient w x)‖ ≤
            B_flux * ‖W1p.gradient w‖ := by
          have hm := integral_mono_ae (hint₁ w).norm
            ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient w))).norm.const_mul B_flux) ?_
          · rwa [integral_const_mul, hgn] at hm
          · filter_upwards [ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet]
              with x hx
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hflux_bdd x hx) (norm_nonneg _))
        exact ((norm_integral_le_integral_norm _).trans hi).trans
          (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w) hB_flux_nn)
    have hL₂_cont : Continuous L₂ := by
      refine hcont_of_lin L₂ Fcal hF (fun w w₀ ↦ ?_) (fun w ↦ ?_)
      · change (∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            (if r₁ < ‖x‖ then Fcal else 0) * W1p.value w x) -
          (∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            (if r₁ < ‖x‖ then Fcal else 0) * W1p.value w₀ x) = _
        rw [← integral_sub (hint₂ w) (hint₂ w₀)]
        change ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            ((if r₁ < ‖x‖ then Fcal else 0) * W1p.value w x -
              (if r₁ < ‖x‖ then Fcal else 0) * W1p.value w₀ x) =
          ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            (if r₁ < ‖x‖ then Fcal else 0) * W1p.value (w - w₀) x
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_sub_ae w w₀] with x hx
        rw [hx, Pi.sub_apply, mul_sub]
      · change |∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            (if r₁ < ‖x‖ then Fcal else 0) * W1p.value w x| ≤ Fcal * ‖w‖
        have hvn : ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.value w x‖ = ‖W1p.value w‖ := by
          rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), Lp.norm_def,
            eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        have hi : ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            ‖(if r₁ < ‖x‖ then Fcal else 0) * W1p.value w x‖ ≤ Fcal * ‖W1p.value w‖ := by
          have hm := integral_mono_ae (hint₂ w).norm
            ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.value w))).norm.const_mul Fcal) ?_
          · rwa [integral_const_mul, hvn] at hm
          · filter_upwards with x
            rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            split_ifs <;> simp [Real.norm_of_nonneg hF, hF]
        exact ((norm_integral_le_integral_norm _).trans hi).trans
          (mul_le_mul_of_nonneg_left (W1p.norm_value_le w) hF)
    have hclosed : IsClosed {w : W1p volume (openBallOpens r₂) 1 | L₁ w = L₂ w} :=
      isClosed_eq hL₁_cont hL₂_cont
    have hdense : ∀ η : 𝓓(openBallOpens (n := n) r₂, ℝ),
        W1p.ofTestFunctionₗ volume (openBallOpens r₂) 1 η ∈
          {w : W1p volume (openBallOpens r₂) 1 | L₁ w = L₂ w} := fun η ↦ by
      change (-∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
          inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x))
            (W1p.gradient (W1p.ofTestFunctionₗ volume (openBallOpens r₂) 1 η) x)) =
        ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
          (if r₁ < ‖x‖ then Fcal else 0) *
            W1p.value (W1p.ofTestFunctionₗ volume (openBallOpens r₂) 1 η) x
      have hlhs : ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
          inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x))
            (W1p.gradient (W1p.ofTestFunctionₗ volume (openBallOpens r₂) 1 η) x) =
          ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            inner ℝ (phiLaplaceVec φ (radialBarrierGrad n φ r₁ Fcal x)) (∇ (η : _ → ℝ) x) := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := openBallOpens r₂)
          (p := 1) η ▸ gradientTestFunctionLp_apply_ae (mu := volume) (Omega := openBallOpens r₂)
          (1 : ENNReal) η] with x hx
        rw [hx]
      have hrhs : ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
          (if r₁ < ‖x‖ then Fcal else 0) *
            W1p.value (W1p.ofTestFunctionₗ volume (openBallOpens r₂) 1 η) x =
          ∫ x in (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
            (if r₁ < ‖x‖ then Fcal else 0) * (η : _ → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := openBallOpens r₂)
          (p := 1) η] with x hx
        rw [hx]
      rw [hlhs, hrhs]
      exact isWeakPhiSol_radialBarrier_smooth_eq hφ hr₁ hF η
    intro ψ _ _
    exact w1p0Submodule_subset_of_isClosed hclosed hdense ψ.2

end RadialWeakPDE

end

end Papers.arxiv_2212_13493
