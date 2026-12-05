module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. Dutta, A. K. Das, "Computation
   of a new error bound for tensor complementarity problem with P tensor", arXiv:2209.14845v1,
   https://arxiv.org/abs/2209.14845. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14845.Preliminaries

/-!
# Main Results: Error Bounds for `TCP(q, A)` (`arXiv:2209.14845`, Section 3)

Formalizes every theorem, lemma, residual instantiation, and bound comparison in Section 3 and
Subsection 3.1 of Deb–Dutta–Das:

- **Theorem 3.1** (`solution_norm_bounds_of_isPTensor`): solution norm bounds in terms of
  `‖A‖_∞^{1 / (m - 1)}` and `α(F_A)`.
- **Theorem 3.2** (`global_error_bound_of_isPTensor`): sharper two-sided global error bound
  `LB_AKD ≤ ‖z - u‖_∞ ≤ UB_AKD` with discriminant `D ≥ 0` and `v_t ≠ 0` for `u ≠ z`.
- **Definition 2.1 & Theorem 3.2** (`akdResidual_self_eq_zero`,
  `akdResidual_norm_eq_zero_iff`, `isGlobalErrorBound_akdResidual`): residual and two-sided
  global error bound instantiation for `u ↦ ‖akdResidual A q z u‖`.
- **Theorem 3.3** (`relative_error_bound_of_isPTensor`): two-sided relative error bound for
  `‖z - u‖_∞ / ‖z‖_∞` when `(-q)_+ ≠ 0`.
- **Lemma 3.1** (`alphaF_eq_min_diag_rpow`): exact formula
  `α(F_A) = min_i a_{ii...i}^{1 / (m - 1)}` for even-order positive diagonal tensors.
- **Theorem 3.4** (`posDiagTensor_error_and_solution_bounds`): explicit absolute error bound and
  solution bound for even-order positive diagonal tensors.
- **Theorem 3.5** (`posDiagTensor_relative_error_bound`): explicit relative error bound for
  even-order positive diagonal tensors.
- **Subsection 3.1** (`akdUpperBound_le_zzhUpperBound`,
  `zzhLowerBound_le_akdLowerBound_of_abs_eq_norm`): comparison of `UB_AKD` and `LB_AKD` with the
  Zheng–Zhang–Huang (2019) bounds `UB` and `LB`.
-/

public section

namespace Papers.arxiv_2209_14845

open scoped Topology
open Complementarity

section ResidualSelf

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- At `u = z` where `z` solves `TCP(q, A)`, the residual vector `akdResidual A q z z` vanishes. -/
theorem akdResidual_self_eq_zero (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) {q z : ι → ℝ}
    (hz : IsTCPSolution A q z) : akdResidual A q z z = 0 := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hz_sol := isTCPSolution_iff.mp hz
  ext i
  rw [akdResidual_eq_min, sub_self, tensorMulVec_zero_right hm]
  simp only [Pi.zero_apply, signedRpow_zero, zero_add]
  rcases (hz_sol.1 i).eq_or_lt with hz0 | hz_pos
  · rw [← hz0]; exact min_eq_left ((signedRpow_nonneg_iff p _).mpr (hz_sol.2.1 i))
  · have hcomp := hz_sol.2.2 i
    simp only [Pi.add_apply] at hcomp
    have hw0 : tensorMulVec A z i + q i = 0 :=
      (mul_eq_zero.mp hcomp).resolve_left hz_pos.ne'
    rw [hw0, signedRpow_zero]; exact min_eq_right (hz_sol.1 i)

end ResidualSelf

section GeneralPTensorBounds

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Theorem 3.1** (Equation 3.1 of Deb–Dutta–Das): for an even-order `P`-tensor `A` (`2 ≤ m`)
and a solution `x` of `TCP(q, A)`,
`‖(-q)_+‖_∞^{1/(m - 1)} / ‖A‖_∞^{1/(m - 1)} ≤ ‖x‖_∞ ≤ ‖(-q)_+‖_∞^{1/(m - 1)} / α(F_A)`. -/
theorem solution_norm_bounds_of_isPTensor (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    {q x : ι → ℝ} (hx : IsTCPSolution A q x) :
    ‖posPart (-q)‖ ^ (1 / ((m : ℝ) - 1)) / tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) ≤ ‖x‖ ∧
      ‖x‖ ≤ ‖posPart (-q)‖ ^ (1 / ((m : ℝ) - 1)) / alphaF A := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  have hA_pos : 0 < tensorInfNorm A := IsPTensor.tensorInfNorm_pos hA
  have hAp_pos : 0 < tensorInfNorm A ^ p := Real.rpow_pos_of_pos hA_pos p
  have hx_sol := isTCPSolution_iff.mp hx
  refine ⟨?_, (song_qi_solution_bound hm hA hx).2⟩
  rw [div_le_iff₀ hAp_pos]
  obtain ⟨i₀, hi₀⟩ := exists_norm_eq_abs_apply (posPart (-q))
  have hq_nn : 0 ≤ posPart (-q) i₀ := by rw [posPart_apply]; exact le_max_right _ _
  have hq_le_A : posPart (-q) i₀ ≤ |tensorMulVec A x i₀| := by
    rw [posPart_apply]
    have hAi : -q i₀ ≤ tensorMulVec A x i₀ := by
      have := hx_sol.2.1 i₀; simp only [Pi.add_apply] at this; linarith
    exact (max_le_max hAi (le_refl 0)).trans (max_le (le_abs_self _) (abs_nonneg _))
  calc ‖posPart (-q)‖ ^ p
      = (posPart (-q) i₀) ^ p := by rw [hi₀, abs_of_nonneg hq_nn]
    _ ≤ |tensorMulVec A x i₀| ^ p := Real.rpow_le_rpow hq_nn hq_le_A hp_pos.le
    _ ≤ ‖tensorMulVec A x‖ ^ p := Real.rpow_le_rpow (abs_nonneg _)
          (by simpa using norm_le_pi_norm (tensorMulVec A x) i₀) hp_pos.le
    _ ≤ tensorInfNorm A ^ p * ‖x‖ := norm_tensorMulVec_rpow_le hm A x
    _ = ‖x‖ * tensorInfNorm A ^ p := mul_comm _ _

/-- Fundamental quadratic inequality (Equation (3.13) of Deb–Dutta–Das): for `2 ≤ m`, a solution
`z` of `TCP(q, A)`, and any `u : ι → ℝ`, if `t` maximizes `i ↦ (u - z) i * opF A (u - z) i`,
then `α(F_A) ‖z - u‖_∞² ≤ (1 + ‖A‖_∞^{1/(m - 1)}) ‖v‖_∞ ‖u - z‖_∞ - v_t²`. -/
theorem akd_quadratic_ineq (hm : 2 ≤ m) (A : (Fin m → ι) → ℝ) {q z : ι → ℝ}
    (hz : IsTCPSolution A q z) (u : ι → ℝ) {t : ι}
    (ht : (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (u - z) i * opF A (u - z) i) =
      (u - z) t * opF A (u - z) t) :
    alphaF A * ‖z - u‖ ^ 2 ≤
      (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) * ‖akdResidual A q z u‖ * ‖u - z‖ -
        akdResidual A q z u t ^ 2 := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  set v : ι → ℝ := akdResidual A q z u
  have hz_sol := isTCPSolution_iff.mp hz
  have hFuz_norm : ‖opF A (u - z)‖ ≤ tensorInfNorm A ^ p * ‖u - z‖ :=
    opF_norm_le_tensorInfNorm_rpow_mul hm A (u - z)
  let w : ι → ℝ := fun i ↦ signedRpow p (tensorMulVec A z i + q i)
  let y : ι → ℝ := fun i ↦ u i - v i
  let x : ι → ℝ := fun i ↦ opF A (u - z) i + w i - v i
  have hy_nn : 0 ≤ y t := by
    simp only [y, v, akdResidual_apply, sub_sub_cancel]; exact le_max_left _ _
  have hx_nn : 0 ≤ x t := by
    have hmin : v t = min (u t) (opF A (u - z) t + w t) := by
      dsimp only [v, w]; rw [akdResidual_eq_min, opF_apply]
    have hle : v t ≤ opF A (u - z) t + w t := hmin ▸ min_le_right _ _
    change v t ≤ opF A (u - z) t + w t at hle
    dsimp only [x]; linarith
  have hyx_zero : y t * x t = 0 := by
    have hmin : v t = min (u t) (opF A (u - z) t + w t) := by
      dsimp only [v, w]; rw [akdResidual_eq_min, opF_apply]
    rcases le_total (u t) (opF A (u - z) t + w t) with hle | hge
    · have hvt : v t = u t := hmin.trans (min_eq_left hle)
      simp [y, hvt]
    · have hvt : v t = opF A (u - z) t + w t := hmin.trans (min_eq_right hge)
      simp [x, w, hvt]
  have hcomp_prod : (y t - z t) * (x t - w t) ≤ 0 := by
    have hzw : z t * w t = 0 := by
      have hcomp := hz_sol.2.2 t
      simp only [Pi.add_apply] at hcomp
      rcases mul_eq_zero.mp hcomp with hz0 | hw0
      · simp [hz0]
      · simp [w, hw0]
    have hcalc : (y t - z t) * (x t - w t) =
        y t * x t - z t * x t - y t * w t + z t * w t := by ring
    rw [hcalc, hyx_zero, hzw]
    have hw_nn : 0 ≤ w t := (signedRpow_nonneg_iff p _).mpr (hz_sol.2.1 t)
    have h1 := mul_nonneg (hz_sol.1 t) hx_nn
    have h2 := mul_nonneg hy_nn hw_nn
    linarith
  have hconn : (u t - z t) * opF A (u - z) t ≤
      v t * opF A (u - z) t + (u t - z t) * v t - v t ^ 2 := by
    have hyz : y t - z t = u t - z t - v t := by simp [y]; ring
    have hxw : x t - w t = opF A (u - z) t - v t := by simp [x]; ring
    rw [hyz, hxw] at hcomp_prod
    linarith
  have hvt_le : |v t| ≤ ‖v‖ := by simpa using norm_le_pi_norm v t
  have huz_le : |u t - z t| ≤ ‖u - z‖ := by
    simpa [Pi.sub_apply] using norm_le_pi_norm (u - z) t
  have hcoord : |opF A (u - z) t| ≤ ‖opF A (u - z)‖ := by
    simpa using norm_le_pi_norm (opF A (u - z)) t
  have hFt_le : |opF A (u - z) t| ≤ tensorInfNorm A ^ p * ‖u - z‖ := hcoord.trans hFuz_norm
  have hterm1 : v t * opF A (u - z) t ≤ ‖v‖ * (tensorInfNorm A ^ p * ‖u - z‖) := by
    calc v t * opF A (u - z) t ≤ |v t * opF A (u - z) t| := le_abs_self _
      _ = |v t| * |opF A (u - z) t| := abs_mul _ _
      _ ≤ ‖v‖ * (tensorInfNorm A ^ p * ‖u - z‖) :=
        mul_le_mul hvt_le hFt_le (abs_nonneg _) (norm_nonneg v)
  have hterm2 : (u t - z t) * v t ≤ ‖u - z‖ * ‖v‖ := by
    calc (u t - z t) * v t ≤ |(u t - z t) * v t| := le_abs_self _
      _ = |u t - z t| * |v t| := abs_mul _ _
      _ ≤ ‖u - z‖ * ‖v‖ := mul_le_mul huz_le hvt_le (abs_nonneg _) (norm_nonneg _)
  have h1 := alphaF_mul_norm_sq_le_max hm A (u - z)
  rw [ht] at h1
  rw [norm_sub_rev z u]
  calc alphaF A * ‖u - z‖ ^ 2
      ≤ (u - z) t * opF A (u - z) t := h1
    _ = (u t - z t) * opF A (u - z) t := rfl
    _ ≤ v t * opF A (u - z) t + (u t - z t) * v t - v t ^ 2 := hconn
    _ ≤ ‖v‖ * (tensorInfNorm A ^ p * ‖u - z‖) + ‖u - z‖ * ‖v‖ - v t ^ 2 :=
        sub_le_sub (add_le_add hterm1 hterm2) (le_refl _)
    _ = (1 + tensorInfNorm A ^ p) * ‖v‖ * ‖u - z‖ - v t ^ 2 := by ring

/-- **Theorem 3.2** (Equation 3.4 of Deb–Dutta–Das): for `2 ≤ m`, a `P`-tensor `A`, a solution
`z` of `TCP(q, A)`, and any `u : ι → ℝ`, if `t` maximizes `i ↦ (u - z) i * opF A (u - z) i`,
then `v_t ≠ 0` whenever `u ≠ z`, the discriminant `D = akdDiscriminant A q z u t` satisfies
`0 ≤ D`, and `akdLowerBound A q z u t ≤ ‖z - u‖_∞ ≤ akdUpperBound A q z u t`. -/
theorem global_error_bound_of_isPTensor (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    {q z : ι → ℝ} (hz : IsTCPSolution A q z) (u : ι → ℝ) {t : ι}
    (ht : (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (u - z) i * opF A (u - z) i) =
      (u - z) t * opF A (u - z) t) :
    (u ≠ z → akdResidual A q z u t ≠ 0) ∧
      0 ≤ akdDiscriminant A q z u t ∧
      akdLowerBound A q z u t ≤ ‖z - u‖ ∧
      ‖z - u‖ ≤ akdUpperBound A q z u t := by
  have hα_pos : 0 < alphaF A := (isPTensor_iff_alphaF_pos hm A).mp hA
  have hquad := akd_quadratic_ineq hm A hz u ht
  set v : ι → ℝ := akdResidual A q z u
  set a : ℝ := alphaF A
  set b : ℝ := ‖v‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1)))
  set c : ℝ := v t ^ 2
  set r : ℝ := ‖z - u‖
  have hquad' : a * r ^ 2 - b * r + c ≤ 0 := by
    have hnorm : ‖u - z‖ = r := norm_sub_rev u z
    rw [hnorm] at hquad
    have hcomm : (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) * ‖v‖ * r = b * r := by
      dsimp [b]; ring
    linarith
  have hD_eq : akdDiscriminant A q z u t = b ^ 2 - 4 * a * c := by
    rw [akdDiscriminant_def]; dsimp only [a, b, c, v]; ring
  have hsq_id : (2 * a * r - b) ^ 2 = 4 * a * (a * r ^ 2 - b * r + c) + (b ^ 2 - 4 * a * c) := by
    ring
  have hD_nonneg : 0 ≤ akdDiscriminant A q z u t := by
    rw [hD_eq]
    have h1 : 0 ≤ (2 * a * r - b) ^ 2 := sq_nonneg _
    have h2 : 4 * a * (a * r ^ 2 - b * r + c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad'
    linarith
  have habs : |2 * a * r - b| ≤ Real.sqrt (akdDiscriminant A q z u t) := by
    refine Real.abs_le_sqrt ?_
    rw [hD_eq]
    have h2 : 4 * a * (a * r ^ 2 - b * r + c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hquad'
    linarith
  refine ⟨?_, hD_nonneg, ?_, ?_⟩
  · intro huz hvt0
    have hprod_pos : 0 < (u - z) t * opF A (u - z) t := by
      rw [← ht]
      exact (mul_pos hα_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huz)))).trans_le
        (alphaF_mul_norm_sq_le_max hm A (u - z))
    set p : ℝ := 1 / ((m : ℝ) - 1)
    have hz_sol := isTCPSolution_iff.mp hz
    have hmin := akdResidual_eq_min A q z u t
    change v t = _ at hmin
    rw [hvt0, ← opF_apply A (u - z) t] at hmin
    set wt : ℝ := signedRpow p (tensorMulVec A z t + q t)
    have hwt_nn : 0 ≤ wt := (signedRpow_nonneg_iff p _).mpr (hz_sol.2.1 t)
    rcases le_total (u t) (opF A (u - z) t + wt) with hle | hge
    · rw [min_eq_left hle] at hmin
      have hut0 : u t = 0 := hmin.symm
      have huz_le : (u - z) t ≤ 0 := by
        simp only [Pi.sub_apply, hut0, zero_sub]; linarith [hz_sol.1 t]
      have hzt_pos : 0 < z t := by
        by_contra hzle
        have hzt0 : z t = 0 := le_antisymm (not_lt.mp hzle) (hz_sol.1 t)
        have h0 : (u - z) t = 0 := by simp [hut0, hzt0]
        rw [h0, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
      have hcomp := hz_sol.2.2 t
      simp only [Pi.add_apply] at hcomp
      have hwt0 : wt = 0 := by
        have hsum0 : tensorMulVec A z t + q t = 0 :=
          (mul_eq_zero.mp hcomp).resolve_left hzt_pos.ne'
        simp [wt, hsum0]
      have hFt_nn : 0 ≤ opF A (u - z) t := by linarith
      have hprod_le := mul_nonpos_of_nonpos_of_nonneg huz_le hFt_nn
      linarith
    · rw [min_eq_right hge] at hmin
      have hsum0 : opF A (u - z) t + wt = 0 := hmin.symm
      have hFt_le : opF A (u - z) t ≤ 0 := by linarith
      have hwt_pos : 0 < wt := by
        by_contra hwle
        have hwt0 : wt = 0 := le_antisymm (not_lt.mp hwle) hwt_nn
        have hFt0 : opF A (u - z) t = 0 := by linarith
        rw [hFt0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
      have hcomp := hz_sol.2.2 t
      simp only [Pi.add_apply] at hcomp
      have hzt0 : z t = 0 := by
        have hsum_ne : tensorMulVec A z t + q t ≠ 0 := fun h0 ↦ by
          rw [show wt = signedRpow p (tensorMulVec A z t + q t) from rfl, h0, signedRpow_zero]
            at hwt_pos
          exact lt_irrefl 0 hwt_pos
        exact (mul_eq_zero.mp hcomp).resolve_right hsum_ne
      have huz_nn : 0 ≤ (u - z) t := by
        simp only [Pi.sub_apply, hzt0, sub_zero]; linarith
      have hprod_le := mul_nonpos_of_nonneg_of_nonpos huz_nn hFt_le
      linarith
  · rw [akdLowerBound_def, div_le_iff₀ (by linarith : 0 < 2 * a)]
    linarith [(abs_le.mp habs).1]
  · rw [akdUpperBound_def, le_div_iff₀ (by linarith : 0 < 2 * a)]
    linarith [(abs_le.mp habs).2]

/-- For a `P`-tensor `A` (`2 ≤ m`) and a solution `z` of `TCP(q, A)`, `‖akdResidual A q z u‖ = 0`
if and only if `u = z`. -/
theorem akdResidual_norm_eq_zero_iff (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    {q z : ι → ℝ} (hz : IsTCPSolution A q z) (u : ι → ℝ) :
    ‖akdResidual A q z u‖ = 0 ↔ u = z := by
  constructor
  · intro h0
    by_contra huz
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : ι ↦ (u - z) i * opF A (u - z) i)
    have hvt_ne := (global_error_bound_of_isPTensor hm hA hz u ht).1 huz
    have hv0 : akdResidual A q z u = 0 := norm_eq_zero.mp h0
    exact hvt_ne (congrFun hv0 t)
  · rintro rfl
    rw [akdResidual_self_eq_zero hm A hz, norm_zero]

/-- **Theorem 3.3** (Equation 3.15 of Deb–Dutta–Das): relative error bound for `‖z - u‖_∞ / ‖z‖_∞`
when `A` is a `P`-tensor (`2 ≤ m`), `z ≠ 0` solves `TCP(q, A)`, and `(-q)_+ ≠ 0`. -/
theorem relative_error_bound_of_isPTensor (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    {q z : ι → ℝ} (hz : IsTCPSolution A q z) (hz_ne : z ≠ 0) (hq_ne : posPart (-q) ≠ 0)
    (u : ι → ℝ) {t : ι}
    (ht : (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ (u - z) i * opF A (u - z) i) =
      (u - z) t * opF A (u - z) t) :
    (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) -
      Real.sqrt (akdDiscriminant A q z u t)) /
      (2 * ‖posPart (-q)‖ ^ (1 / ((m : ℝ) - 1))) ≤
    ‖z - u‖ / ‖z‖ ∧
    ‖z - u‖ / ‖z‖ ≤
    (tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) *
      (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) +
        Real.sqrt (akdDiscriminant A q z u t))) /
      (2 * alphaF A * ‖posPart (-q)‖ ^ (1 / ((m : ℝ) - 1))) := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  have hα_pos : 0 < alphaF A := (isPTensor_iff_alphaF_pos hm A).mp hA
  have hA_pos : 0 < tensorInfNorm A := IsPTensor.tensorInfNorm_pos hA
  have hAp_pos : 0 < tensorInfNorm A ^ p := Real.rpow_pos_of_pos hA_pos p
  have hqp_pos : 0 < ‖posPart (-q)‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hq_ne) p
  have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  obtain ⟨hsol_lo, hsol_hi⟩ := solution_norm_bounds_of_isPTensor hm hA hz
  obtain ⟨_, hD_nn, herr_lo, herr_hi⟩ := global_error_bound_of_isPTensor hm hA hz u ht
  have hLB_nn : 0 ≤ akdLowerBound A q z u t := by
    rw [akdLowerBound_def]
    refine div_nonneg ?_ (by linarith)
    have hD_le : akdDiscriminant A q z u t ≤
        (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ p)) ^ 2 := by
      rw [akdDiscriminant_def]
      have h1 : 0 ≤ 4 * alphaF A * akdResidual A q z u t ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      dsimp only [p]; linarith
    have hsqrt_le : Real.sqrt (akdDiscriminant A q z u t) ≤
        ‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ p) :=
      (Real.sqrt_le_sqrt hD_le).trans (Real.sqrt_sq (mul_nonneg (norm_nonneg _)
        (by linarith [hAp_pos.le]))).le
    linarith
  have hUB_nn : 0 ≤ akdUpperBound A q z u t := by
    rw [akdUpperBound_def]
    exact div_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (by linarith [hAp_pos.le]))
      (Real.sqrt_nonneg _)) (by linarith)
  have hinv_lo : alphaF A / ‖posPart (-q)‖ ^ p ≤ ‖z‖⁻¹ := by
    rw [div_le_iff₀ hqp_pos, ← div_eq_inv_mul, le_div_iff₀ hnz_pos]
    rw [le_div_iff₀ hα_pos] at hsol_hi
    dsimp only [p] at hsol_hi ⊢; linarith
  have hinv_hi : ‖z‖⁻¹ ≤ tensorInfNorm A ^ p / ‖posPart (-q)‖ ^ p := by
    rw [le_div_iff₀ hqp_pos, ← div_eq_inv_mul, div_le_iff₀ hnz_pos]
    rw [div_le_iff₀ hAp_pos] at hsol_lo
    dsimp only [p] at hsol_lo ⊢; linarith
  constructor
  · have hmul := mul_le_mul herr_lo hinv_lo (div_nonneg hα_pos.le hqp_pos.le) (norm_nonneg (z - u))
    have heq : akdLowerBound A q z u t * (alphaF A / ‖posPart (-q)‖ ^ p) =
        (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ p) -
          Real.sqrt (akdDiscriminant A q z u t)) / (2 * ‖posPart (-q)‖ ^ p) := by
      rw [akdLowerBound_def]; dsimp only [p]; field_simp [hα_pos.ne', hqp_pos.ne']
    rw [← div_eq_mul_inv] at hmul
    dsimp only [p] at heq ⊢; linarith
  · have hmul := mul_le_mul herr_hi hinv_hi (inv_nonneg.mpr hnz_pos.le) hUB_nn
    have heq : akdUpperBound A q z u t * (tensorInfNorm A ^ p / ‖posPart (-q)‖ ^ p) =
        (tensorInfNorm A ^ p * (‖akdResidual A q z u‖ * (1 + tensorInfNorm A ^ p) +
          Real.sqrt (akdDiscriminant A q z u t))) / (2 * alphaF A * ‖posPart (-q)‖ ^ p) := by
      rw [akdUpperBound_def]; dsimp only [p]; field_simp [hα_pos.ne', hqp_pos.ne']
    rw [div_eq_mul_inv]
    dsimp only [p] at heq ⊢; linarith

end GeneralPTensorBounds

section PositiveDiagonalTensors

variable {m n : ℕ}

/-- Contraction of a diagonal cubic tensor `A : CubicTensor m n ℝ` against `x : Fin n → ℝ`
equals `A (fun _ ↦ i) * x i ^ (m - 1)` when `1 ≤ m`. -/
theorem tensorMulVec_of_isDiagonal (hm : 1 ≤ m) {A : CubicTensor m n ℝ} (hdiag : A.IsDiagonal)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorMulVec A x i = A (fun _ ↦ i) * x i ^ (m - 1) := by
  have h0_idx : Fin.cast (Nat.sub_add_cancel hm).symm ⟨0, hm⟩ = (0 : Fin (m - 1 + 1)) :=
    Fin.ext rfl
  rw [tensorMulVec_apply hm, Finset.sum_eq_single (fun _ : Fin (m - 1) ↦ i)]
  · have hconst : (Fin.cons i (fun _ : Fin (m - 1) ↦ i) ∘
        Fin.cast (Nat.sub_add_cancel hm).symm) = fun _ : Fin m ↦ i := by
      funext j
      simp only [Function.comp_apply]
      cases Fin.cast (Nat.sub_add_cancel hm).symm j using Fin.cases with
      | zero => rfl | succ _ => rfl
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro α _ hne
    have ⟨k, hk⟩ : ∃ k : Fin (m - 1), α k ≠ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let j₀ : Fin m := ⟨0, hm⟩
    let jk : Fin m := Fin.cast (Nat.sub_add_cancel hm) k.succ
    have hjk : (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) jk ≠
        (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) j₀ := by
      have hjk' : Fin.cast (Nat.sub_add_cancel hm).symm jk = k.succ := Fin.ext rfl
      simp only [Function.comp_apply, hjk', j₀, h0_idx, Fin.cons_zero, Fin.cons_succ]
      exact hk
    rw [hdiag _ ⟨jk, j₀, hjk⟩, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ _) hi

/-- For an even-order positive diagonal tensor `A`, `(F_A x)_i = a_{ii...i}^{1/(m - 1)} x_i`. -/
theorem opF_of_isPosDiagTensor (he : Even m) (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsPosDiagTensor A) (x : Fin n → ℝ) (i : Fin n) :
    opF A x i = A (fun _ ↦ i) ^ (1 / ((m : ℝ) - 1)) * x i := by
  rw [isPosDiagTensor_def] at hA
  have hm1 : 1 ≤ m := by omega
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hp_pos : 0 < p := one_div_pos.mpr (by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  have hodd : Odd (m - 1) := by
    rcases he with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  rw [opF_apply, tensorMulVec_of_isDiagonal hm1 hA.1, signedRpow_mul_of_pos (hA.2 i)]
  congr 1
  rcases lt_trichotomy (x i) 0 with hxi | hxi0 | hxi
  · have hpow_neg : x i ^ (m - 1) ≤ 0 := (hodd.pow_neg_iff.mpr hxi).le
    rw [signedRpow_of_nonpos hp_pos.ne' hpow_neg]
    have hneg_pow : -(x i ^ (m - 1)) = (-x i) ^ (m - 1) := (hodd.neg_pow (x i)).symm
    rw [hneg_pow, ← Real.rpow_natCast (-x i) (m - 1), ← Real.rpow_mul (neg_nonneg.mpr hxi.le),
      Nat.cast_sub hm1, Nat.cast_one, mul_one_div_cancel hm_ne, Real.rpow_one, neg_neg]
  · rw [hxi0, zero_pow (by omega : m - 1 ≠ 0), signedRpow_zero]
  · rw [signedRpow_of_nonneg hp_pos.ne' (pow_nonneg hxi.le _),
      ← Real.rpow_natCast (x i) (m - 1), ← Real.rpow_mul hxi.le,
      Nat.cast_sub hm1, Nat.cast_one, mul_one_div_cancel hm_ne, Real.rpow_one]

/-- Every even-order positive diagonal tensor (`2 ≤ m`) is a `P`-tensor. -/
theorem IsPosDiagTensor.isPTensor (he : Even m) (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsPosDiagTensor A) : IsPTensor A := by
  rw [isPosDiagTensor_def] at hA
  intro x hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨i, ?_⟩
  have hpow : x i * (A (fun _ ↦ i) * x i ^ (m - 1)) = A (fun _ ↦ i) * x i ^ m := by
    have hpow' : x i * x i ^ (m - 1) = x i ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    calc x i * (A (fun _ ↦ i) * x i ^ (m - 1))
        = A (fun _ ↦ i) * (x i * x i ^ (m - 1)) := by ring
      _ = A (fun _ ↦ i) * x i ^ m := by rw [hpow']
  obtain ⟨k, hk⟩ := he
  have hpow_even : x i ^ m = (x i ^ 2) ^ k := by
    rw [hk, ← two_mul, pow_mul]
  rw [tensorMulVec_of_isDiagonal (by omega) hA.1, hpow, hpow_even]
  exact mul_pos (hA.2 i) (pow_pos (sq_pos_of_ne_zero hi) k)

/-- Infinity norm of a positive diagonal tensor `A` (`1 ≤ m`, `0 < n`):
`‖A‖_∞ = max_{i ∈ [n]} a_{ii...i}`. -/
theorem IsPosDiagTensor.tensorInfNorm_eq_sup' (hm : 1 ≤ m) [NeZero n] {A : CubicTensor m n ℝ}
    (hA : IsPosDiagTensor A) :
    tensorInfNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ A (fun _ ↦ i) := by
  rw [isPosDiagTensor_def] at hA
  have h0_idx : Fin.cast (Nat.sub_add_cancel hm).symm ⟨0, hm⟩ = (0 : Fin (m - 1 + 1)) :=
    Fin.ext rfl
  rw [tensorInfNorm_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (fun _ : Fin (m - 1) ↦ i)]
  · have hconst : (Fin.cons i (fun _ : Fin (m - 1) ↦ i) ∘
        Fin.cast (Nat.sub_add_cancel hm).symm) = fun _ : Fin m ↦ i := by
      funext j
      simp only [Function.comp_apply]
      cases Fin.cast (Nat.sub_add_cancel hm).symm j using Fin.cases with
      | zero => rfl | succ _ => rfl
    rw [rowSubtensor_apply hm, hconst, abs_of_pos (hA.2 i)]
  · intro α _ hne
    have ⟨k, hk⟩ : ∃ k : Fin (m - 1), α k ≠ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let j₀ : Fin m := ⟨0, hm⟩
    let jk : Fin m := Fin.cast (Nat.sub_add_cancel hm) k.succ
    have hjk : (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) jk ≠
        (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) j₀ := by
      have hjk' : Fin.cast (Nat.sub_add_cancel hm).symm jk = k.succ := Fin.ext rfl
      simp only [Function.comp_apply, hjk', j₀, h0_idx, Fin.cons_zero, Fin.cons_succ]
      exact hk
    rw [rowSubtensor_apply hm, hA.1 _ ⟨jk, j₀, hjk⟩, abs_zero]
  · intro hi; exact absurd (Finset.mem_univ _) hi

/-- **Lemma 3.1** (Equation 3.19 of Deb–Dutta–Das): for an even-order positive diagonal tensor
`A : CubicTensor m n ℝ` (`2 ≤ m`, `0 < n`), `α(F_A) = min_{i ∈ [n]} a_{ii...i}^{1 / (m - 1)}`. -/
theorem alphaF_eq_min_diag_rpow (he : Even m) (hm : 2 ≤ m) [NeZero n] {A : CubicTensor m n ℝ}
    (hA : IsPosDiagTensor A) :
    alphaF A =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ A (fun _ ↦ i) ^ (1 / ((m : ℝ) - 1))) := by
  have hA_unfold := (isPosDiagTensor_def A).mp hA
  set p : ℝ := 1 / ((m : ℝ) - 1)
  set dmin : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ A (fun _ ↦ i) ^ p)
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    let ek : Fin n → ℝ := Pi.single k 1
    have hek_norm : ‖ek‖ = 1 := by
      rw [Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : Fin n ↦ ‖ek i‖₊) = (1 : NNReal) := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
        · by_cases hik : i = k
          · subst hik; simp [ek]
          · simp [ek, Pi.single_eq_of_ne hik]
        · exact (by simp [ek] : (1 : NNReal) ≤ ‖ek k‖₊).trans
            (Finset.le_sup (f := fun i : Fin n ↦ ‖ek i‖₊) (Finset.mem_univ k))
      rw [hsup, NNReal.coe_one]
    have hle := alphaF_le_max_of_norm_eq_one hm A hek_norm
    refine hle.trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    rw [opF_of_isPosDiagTensor he hm hA]
    by_cases hik : i = k
    · subst hik; dsimp only [p]; simp [ek, one_div]
    · simp only [ek, Pi.single_eq_of_ne hik, mul_zero]
      exact Real.rpow_nonneg (hA_unfold.2 k).le _
  · refine le_alphaF_of_forall_sphere A fun x hx ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hx
    obtain ⟨i₀, hi₀⟩ := exists_norm_eq_abs_apply x
    have hx_sq : x i₀ ^ 2 = 1 := by
      rw [← sq_abs, ← hi₀, hx, one_pow]
    have hterm : x i₀ * opF A x i₀ = A (fun _ ↦ i₀) ^ p := by
      rw [opF_of_isPosDiagTensor he hm hA,
        show x i₀ * (A (fun _ ↦ i₀) ^ p * x i₀) = A (fun _ ↦ i₀) ^ p * x i₀ ^ 2 by ring,
        hx_sq, mul_one]
    calc dmin
        ≤ A (fun _ ↦ i₀) ^ p :=
          Finset.inf'_le (fun i : Fin n ↦ A (fun _ ↦ i) ^ p) (Finset.mem_univ i₀)
      _ = x i₀ * opF A x i₀ := hterm.symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ x i * opF A x i) :=
          Finset.le_sup' (fun i : Fin n ↦ x i * opF A x i) (Finset.mem_univ i₀)

/-- **Theorem 3.4** (Deb–Dutta–Das): solution norm bound and absolute global error bound for
`TCP(q, A)` when `A : CubicTensor m n ℝ` is an even-order positive diagonal tensor. -/
theorem posDiagTensor_error_and_solution_bounds (he : Even m) (hm : 2 ≤ m) [NeZero n]
    {A : CubicTensor m n ℝ} (hA : IsPosDiagTensor A) {q z : Fin n → ℝ}
    (hz : IsTCPSolution A q z) (u : Fin n → ℝ) {t : Fin n}
    (ht : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ (u - z) i * opF A (u - z) i) =
      (u - z) t * opF A (u - z) t) :
    let p : ℝ := 1 / ((m : ℝ) - 1)
    let amax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ A (fun _ ↦ i)
    let aminp : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ A (fun _ ↦ i) ^ p
    let v : Fin n → ℝ := akdResidual A q z u
    let D1 : ℝ := ‖v‖ ^ 2 * (1 + amax ^ p) ^ 2 - 4 * aminp * v t ^ 2
    0 ≤ D1 ∧
    (‖v‖ * (1 + amax ^ p) - Real.sqrt D1) / (2 * aminp) ≤ ‖z - u‖ ∧
    ‖z - u‖ ≤ (‖v‖ * (1 + amax ^ p) + Real.sqrt D1) / (2 * aminp) ∧
    ‖posPart (-q)‖ ^ p / amax ^ p ≤ ‖z‖ ∧
    ‖z‖ ≤ ‖posPart (-q)‖ ^ p / aminp := by
  have hP : IsPTensor A := hA.isPTensor he hm
  have hnorm : tensorInfNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ A (fun _ ↦ i) :=
    hA.tensorInfNorm_eq_sup' (by omega)
  have halpha : alphaF A =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ A (fun _ ↦ i) ^ (1 / ((m : ℝ) - 1))) :=
    alphaF_eq_min_diag_rpow he hm hA
  obtain ⟨_, hD, herr_lo, herr_hi⟩ := global_error_bound_of_isPTensor hm hP hz u ht
  obtain ⟨hsol_lo, hsol_hi⟩ := solution_norm_bounds_of_isPTensor hm hP hz
  dsimp only
  rw [← hnorm, ← halpha, ← akdDiscriminant_def, ← akdLowerBound_def, ← akdUpperBound_def]
  exact ⟨hD, herr_lo, herr_hi, hsol_lo, hsol_hi⟩

/-- **Theorem 3.5** (Equation 3.24 of Deb–Dutta–Das): relative error bound for `TCP(q, A)` when
`A : CubicTensor m n ℝ` is an even-order positive diagonal tensor, `z ≠ 0`, and `(-q)_+ ≠ 0`. -/
theorem posDiagTensor_relative_error_bound (he : Even m) (hm : 2 ≤ m) [NeZero n]
    {A : CubicTensor m n ℝ} (hA : IsPosDiagTensor A) {q z : Fin n → ℝ}
    (hz : IsTCPSolution A q z) (hz_ne : z ≠ 0) (hq_ne : posPart (-q) ≠ 0) (u : Fin n → ℝ)
    {t : Fin n}
    (ht : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ (u - z) i * opF A (u - z) i) =
      (u - z) t * opF A (u - z) t) :
    let p : ℝ := 1 / ((m : ℝ) - 1)
    let amax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ A (fun _ ↦ i)
    let aminp : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ A (fun _ ↦ i) ^ p
    let v : Fin n → ℝ := akdResidual A q z u
    let D1 : ℝ := ‖v‖ ^ 2 * (1 + amax ^ p) ^ 2 - 4 * aminp * v t ^ 2
    (‖v‖ * (1 + amax ^ p) - Real.sqrt D1) / (2 * ‖posPart (-q)‖ ^ p) ≤ ‖z - u‖ / ‖z‖ ∧
    ‖z - u‖ / ‖z‖ ≤
      (amax ^ p * (‖v‖ * (1 + amax ^ p) + Real.sqrt D1)) / (2 * aminp * ‖posPart (-q)‖ ^ p) := by
  have hP : IsPTensor A := hA.isPTensor he hm
  have hnorm : tensorInfNorm A =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ A (fun _ ↦ i) :=
    hA.tensorInfNorm_eq_sup' (by omega)
  have halpha : alphaF A =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ A (fun _ ↦ i) ^ (1 / ((m : ℝ) - 1))) :=
    alphaF_eq_min_diag_rpow he hm hA
  obtain ⟨hrel_lo, hrel_hi⟩ := relative_error_bound_of_isPTensor hm hP hz hz_ne hq_ne u ht
  dsimp only
  rw [← hnorm, ← halpha, ← akdDiscriminant_def]
  exact ⟨hrel_lo, hrel_hi⟩

end PositiveDiagonalTensors

section BoundComparisonAndGlobalErrorBound

variable {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Subsection 3.1 (Comparison of upper bounds)**: for `2 ≤ m`, a `P`-tensor `A`, and any
`vtilde` with `‖akdResidual A q z u‖ ≤ ‖vtilde‖` (in particular `vtilde = akdResidual A q z u`
by `akdResidual_eq_min`), the new upper error bound `UB_AKD` is at most the Zheng et al. (2019)
upper bound `UB`. -/
theorem akdUpperBound_le_zzhUpperBound (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    (q z u : ι → ℝ) (t : ι) {vtilde : ι → ℝ} (hv : ‖akdResidual A q z u‖ ≤ ‖vtilde‖) :
    akdUpperBound A q z u t ≤ zzhUpperBound A vtilde := by
  have hα_pos : 0 < alphaF A := (isPTensor_iff_alphaF_pos hm A).mp hA
  have hAp_nn : 0 ≤ tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) :=
    Real.rpow_nonneg (tensorInfNorm_nonneg A) _
  set v : ι → ℝ := akdResidual A q z u
  set c : ℝ := 1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))
  have hc_pos : 0 < c := by linarith
  have hD_le : akdDiscriminant A q z u t ≤ (‖v‖ * c) ^ 2 := by
    rw [akdDiscriminant_def]
    have h1 : 0 ≤ 4 * alphaF A * v t ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    dsimp only [c]; linarith
  have hsqrt_le : Real.sqrt (akdDiscriminant A q z u t) ≤ ‖v‖ * c :=
    (Real.sqrt_le_sqrt hD_le).trans (Real.sqrt_sq (mul_nonneg (norm_nonneg v) hc_pos.le)).le
  rw [akdUpperBound_def, zzhUpperBound_def, div_mul_eq_mul_div,
    div_le_div_iff₀ (by linarith) hα_pos]
  dsimp only [c] at hsqrt_le
  have hnum :
      ‖v‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) + Real.sqrt (akdDiscriminant A q z u t) ≤
        2 * ((1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) * ‖vtilde‖) := by
    have hmul_c := mul_le_mul_of_nonneg_left hv
      (by linarith : 0 ≤ 1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1)))
    linarith
  have hmul_α := mul_le_mul_of_nonneg_right hnum hα_pos.le
  change (‖v‖ * (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) +
      Real.sqrt (akdDiscriminant A q z u t)) * alphaF A ≤
    (1 + tensorInfNorm A ^ (1 / ((m : ℝ) - 1))) * ‖vtilde‖ * (2 * alphaF A)
  linarith

/-- **Definition 2.1 & Theorem 3.2**: when `A` is a `P`-tensor (`2 ≤ m`) and `z` is the unique
solution of `TCP(q, A)`, the residual norm `u ↦ ‖akdResidual A q z u‖` is a residual function
admitting both lower and upper global error bounds in the sense of Definition 2.1. -/
theorem isGlobalErrorBound_akdResidual (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    {q z : ι → ℝ} (hz : IsTCPSolution A q z)
    (huniq : ∀ z' : ι → ℝ, IsTCPSolution A q z' → z' = z) :
    IsResidualFunction A q (fun u ↦ ‖akdResidual A q z u‖) ∧
      IsLowerGlobalErrorBound A q (fun u ↦ ‖akdResidual A q z u‖) ∧
      IsUpperGlobalErrorBound A q (fun u ↦ ‖akdResidual A q z u‖) := by
  set p : ℝ := 1 / ((m : ℝ) - 1)
  have hα_pos : 0 < alphaF A := (isPTensor_iff_alphaF_pos hm A).mp hA
  have hAp_nn : 0 ≤ tensorInfNorm A ^ p := Real.rpow_nonneg (tensorInfNorm_nonneg A) p
  have hres : IsResidualFunction A q (fun u ↦ ‖akdResidual A q z u‖) := by
    rw [isResidualFunction_def]
    refine ⟨fun u ↦ norm_nonneg _, fun u ↦ ?_⟩
    rw [akdResidual_norm_eq_zero_iff hm hA hz u]
    exact ⟨fun h ↦ h ▸ hz, huniq u⟩
  have hne : (tcpSolutionSet A q).Nonempty := ⟨z, mem_tcpSolutionSet.mpr hz⟩
  refine ⟨hres, ?_, ?_⟩
  · rw [isLowerGlobalErrorBound_def]
    set M : ℝ := max 1 (tensorInfNorm A ^ p)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨hres, hne, 1 / M, one_div_pos.mpr hM_pos, fun u xbar hxbar ↦ ?_⟩
    have hxbar_eq : xbar = z := huniq xbar (mem_tcpSolutionSet.mp hxbar)
    subst hxbar_eq
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hM_pos]
    have hbound := akdResidual_norm_le_max_mul hm A hz u
    dsimp only [M, p]; linarith
  · rw [isUpperGlobalErrorBound_def]
    set c₂ : ℝ := (1 + tensorInfNorm A ^ p) / alphaF A
    have hc₂_pos : 0 < c₂ := div_pos (by linarith) hα_pos
    refine ⟨hres, hne, c₂, hc₂_pos, fun u xbar hxbar ↦ ?_⟩
    have hxbar_eq : xbar = z := huniq xbar (mem_tcpSolutionSet.mp hxbar)
    subst hxbar_eq
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : ι ↦ (u - xbar) i * opF A (u - xbar) i)
    have h1 := (global_error_bound_of_isPTensor hm hA hz u ht).2.2.2
    rw [norm_sub_rev xbar u] at h1
    have h2 := akdUpperBound_le_zzhUpperBound hm hA q xbar u t (le_refl _)
    rw [zzhUpperBound_def] at h2
    dsimp only [c₂, p]; linarith

/-- **Definition 2.1, Theorem 2.2 & Theorem 3.2**: for a strong `P`-tensor `A` (`2 ≤ m`), the
unique solution `z` of `TCP(q, A)` yields a residual function `u ↦ ‖akdResidual A q z u‖` that
is both a lower and upper global error bound. -/
theorem IsStrongPTensor.isGlobalErrorBound_akdResidual (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ}
    (hA : IsStrongPTensor A) (q : ι → ℝ) :
    ∃ z : ι → ℝ, IsTCPSolution A q z ∧
      IsResidualFunction A q (fun u ↦ ‖akdResidual A q z u‖) ∧
      IsLowerGlobalErrorBound A q (fun u ↦ ‖akdResidual A q z u‖) ∧
      IsUpperGlobalErrorBound A q (fun u ↦ ‖akdResidual A q z u‖) := by
  obtain ⟨z, hz, huniq⟩ := hA.existsUnique_isTCPSolution hm q
  exact ⟨z, hz, Papers.arxiv_2209_14845.isGlobalErrorBound_akdResidual hm (hA.isPTensor hm)
    hz huniq⟩

/-- **Comparison of lower bounds when `|v_t| = ‖v‖_∞`**: whenever the maximizing coordinate `t`
attains `|akdResidual A q z u t| = ‖akdResidual A q z u‖_∞` (as in Section 3.0.1), the new lower
error bound `LB_AKD` is at least the Zheng et al. (2019) lower bound `LB`. -/
theorem zzhLowerBound_le_akdLowerBound_of_abs_eq_norm (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ}
    (hA : IsPTensor A) (q z u : ι → ℝ) {t : ι}
    (ht_norm : |akdResidual A q z u t| = ‖akdResidual A q z u‖) :
    zzhLowerBound A (akdResidual A q z u) ≤ akdLowerBound A q z u t := by
  have hα_pos : 0 < alphaF A := (isPTensor_iff_alphaF_pos hm A).mp hA
  have hα_le_r : alphaF A ≤ tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) :=
    alphaF_le_tensorInfNorm_rpow hm A
  have hr_nn : 0 ≤ tensorInfNorm A ^ (1 / ((m : ℝ) - 1)) :=
    Real.rpow_nonneg (tensorInfNorm_nonneg A) _
  set r : ℝ := tensorInfNorm A ^ (1 / ((m : ℝ) - 1))
  set c : ℝ := 1 + r
  set α : ℝ := alphaF A
  set v : ι → ℝ := akdResidual A q z u
  have hc_pos : 0 < c := by linarith
  have hvt_sq : v t ^ 2 = ‖v‖ ^ 2 := by rw [← sq_abs, ht_norm]
  have hD_eq : akdDiscriminant A q z u t = ‖v‖ ^ 2 * (c ^ 2 - 4 * α) := by
    rw [akdDiscriminant_def, hvt_sq]; dsimp only [c, r, α, v]; ring
  have hc2_sub_4α : 0 ≤ c ^ 2 - 4 * α := by
    have h1 : (1 - r) ^ 2 ≤ c ^ 2 - 4 * α := by dsimp only [c]; nlinarith
    exact (sq_nonneg (1 - r)).trans h1
  have hD_nn : 0 ≤ akdDiscriminant A q z u t := by
    rw [hD_eq]; exact mul_nonneg (sq_nonneg _) hc2_sub_4α
  have hc2_sub_2α : 0 < c ^ 2 - 2 * α := by dsimp only [c]; nlinarith
  have hprod_le : c * Real.sqrt (akdDiscriminant A q z u t) ≤ ‖v‖ * (c ^ 2 - 2 * α) := by
    have hlhs_nn : 0 ≤ c * Real.sqrt (akdDiscriminant A q z u t) :=
      mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ ‖v‖ * (c ^ 2 - 2 * α) := mul_nonneg (norm_nonneg _) hc2_sub_2α.le
    have hsq_le : (c * Real.sqrt (akdDiscriminant A q z u t)) ^ 2 ≤
        (‖v‖ * (c ^ 2 - 2 * α)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD_nn, hD_eq]
      have hdiff : (‖v‖ * (c ^ 2 - 2 * α)) ^ 2 - c ^ 2 * (‖v‖ ^ 2 * (c ^ 2 - 4 * α)) =
          4 * α ^ 2 * ‖v‖ ^ 2 := by ring
      have hnn : 0 ≤ 4 * α ^ 2 * ‖v‖ ^ 2 := by positivity
      linarith
    nlinarith [sq_nonneg (‖v‖ * (c ^ 2 - 2 * α) - c * Real.sqrt (akdDiscriminant A q z u t))]
  rw [zzhLowerBound_def, akdLowerBound_def, one_div, inv_mul_eq_div,
    div_le_div_iff₀ hc_pos (by linarith : 0 < 2 * α)]
  change ‖v‖ * (2 * α) ≤ (‖v‖ * c - Real.sqrt (akdDiscriminant A q z u t)) * c
  have hlin : (‖v‖ * c - Real.sqrt (akdDiscriminant A q z u t)) * c =
      ‖v‖ * (c ^ 2 - 2 * α) - c * Real.sqrt (akdDiscriminant A q z u t) + ‖v‖ * (2 * α) := by
    ring
  linarith

end BoundComparisonAndGlobalErrorBound

end Papers.arxiv_2209_14845
