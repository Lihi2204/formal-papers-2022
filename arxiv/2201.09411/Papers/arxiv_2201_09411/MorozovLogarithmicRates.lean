module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2201_09411.MorozovDiscrepancy

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2201_09411.RegularizationRates

/-!
# Section 2.3 Theorem 3: Deterministic Logarithmic Qualification & Rate

Formalizes the deterministic logarithmic a posteriori stopping-time qualification bound and
convergence rate for the mean discrepancy principle `χ₁` (`stoppingTimeMean`) from Section 2.3
(Theorem 3(ii), Eqs. (34), (44)) of Ye Zhang
and Chuchu Chen, *Stochastic asymptotical regularization for linear inverse problems*
(`arXiv:2201.09411v1`, `ChenZhang.tex`), under standard Lean axioms:

1. **Residual transfer bounds**: `norm_apply_exp_neg_smul_gramOp_ge_of_res_ge` and
   `norm_apply_exp_neg_smul_gramOp_le_of_res_le`.
2. **Logarithmic qualification bound**: `norm_apply_exp_neg_smul_gramOp_le_concaveLog`,
   `qualification_le_concaveLog_of_lower`, and `stoppingTimeMean_le_concaveLog`
   (`stoppingTimeMean A x₀ yδ τ δ ≤ C δ⁻² (log δ⁻¹)^(-2μ)`).
3. **Spectral-cutoff bias and deterministic logarithmic Morozov rate**:
   `norm_exp_neg_smul_gramOp_sq_le_cutoff`, `norm_exp_neg_smul_gramOp_sq_le_concaveLog_of_res_le`,
   `norm_showalterMean_sub_sq_le_concaveLog_of_bounds`, and
   `norm_showalterMean_stoppingTimeMean_sub_sq_le_concaveLog`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

section DeterministicLogarithmicRate

/-- Concavity doubling bound `concaveLogIndex μ (2 * x) ≤ 2 * concaveLogIndex μ x`. -/
theorem concaveLogIndex_two_mul_le {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    concaveLogIndex μ (2 * x) ≤ 2 * concaveLogIndex μ x := by
  have hidx := isIndexFunction_concaveLogIndex hμ
  have hconc : ConcaveOn ℝ (Set.Ioc 0 (2 * x)) (concaveLogIndex μ) :=
    ⟨convex_Ioc 0 (2 * x), fun _ ha _ hb _ _ hu hv huv ↦
      (concaveOn_Ioi_concaveLogIndex hμ).2 ha.1 hb.1 hu hv huv⟩
  have hmono := monotoneOn_id_div_of_concaveOn hidx hconc ⟨hx, by linarith⟩
    ⟨by positivity, le_rfl⟩ (by linarith)
  rw [div_le_div_iff₀ (hidx.pos hx) (hidx.pos (by positivity))] at hmono
  exact le_of_mul_le_mul_left (by linarith) hx

private lemma strictAntiOn_theta_concaveLog {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹)
      (Set.Ici (Real.exp (μ + 1))) := fun a ha b hb hab ↦ by
  have ha_pos : 0 < a := (Real.exp_pos _).trans_le ha
  have hmem : ∀ {z : ℝ}, Real.exp (μ + 1) ≤ z → z⁻¹ ∈ Set.Ioc 0 (Real.exp (-μ - 1)) :=
    fun hz ↦ ⟨inv_pos.mpr ((Real.exp_pos _).trans_le hz), (inv_anti₀ (Real.exp_pos _) hz).trans_eq
      (by rw [← Real.exp_neg]; congr 1; ring)⟩
  have hlog_a : 0 < Real.log a := by
    linarith [Real.log_le_log (Real.exp_pos _) ha, Real.log_exp (μ + 1)]
  dsimp only
  rw [concaveLogIndex_of_mem_Ioc μ (hmem ha), concaveLogIndex_of_mem_Ioc μ (hmem (ha.trans hab.le))]
  simp_rw [one_div, inv_inv]
  exact mul_lt_mul'' (Real.rpow_lt_rpow_of_neg ha_pos hab (by norm_num))
    (Real.rpow_lt_rpow_of_neg hlog_a (Real.log_lt_log ha_pos hab) (by linarith))
    (Real.rpow_nonneg (ha_pos.trans hab).le _)
    (Real.rpow_nonneg (Real.log_pos ((Real.one_lt_exp_iff.mpr (by linarith)).trans_le
      ((Set.mem_Ici.mp ha).trans hab.le))).le _)

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma norm_exp_neg_smul_adjGram_sub_le (A : X →L[ℝ] Y) {y yδ : Y} {δ t : ℝ}
    (ht : 0 ≤ t) (hyδ : ‖yδ - y‖ ≤ δ) :
    ‖NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ)‖ ≤ δ :=
  ((NormedSpace.exp (-t • (A ∘L A.adjoint))).le_opNorm (y - yδ)).trans
    ((mul_le_of_le_one_left (norm_nonneg _)
      (opNorm_exp_neg_smul_adjGram_le_one A ht)).trans ((norm_sub_rev y yδ).symm ▸ hyδ))

private lemma apply_showalterMean_sub_split {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y}
    (hy : A x_dag = y) (t : ℝ) :
    A (showalterMean A x₀ yδ t) - yδ =
      A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)) +
        NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ) := by
  rw [apply_showalterMean_sub,
    show A x₀ - yδ = A (x₀ - x_dag) + (y - yδ) by rw [map_sub, hy]; abel,
    map_add, apply_exp_smul_gramOp_local]

/-- Lower residual transfer from `c₁ * δ ≤ ‖A (showalterMean A x₀ yδ t) - yδ‖`. -/
theorem norm_apply_exp_neg_smul_gramOp_ge_of_res_ge {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y}
    (hy : A x_dag = y) {c₁ δ t : ℝ} (ht : 0 ≤ t) (hyδ : ‖yδ - y‖ ≤ δ)
    (hres : c₁ * δ ≤ ‖A (showalterMean A x₀ yδ t) - yδ‖) :
    (c₁ - 1) * δ ≤ ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ := by
  have h1 := norm_add_le (A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)))
    (NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ))
  rw [← apply_showalterMean_sub_split hy t] at h1
  linarith [norm_exp_neg_smul_adjGram_sub_le A ht hyδ]

/-- Upper residual transfer from `‖A (showalterMean A x₀ yδ t) - yδ‖ ≤ c₂ * δ`. -/
theorem norm_apply_exp_neg_smul_gramOp_le_of_res_le {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y}
    (hy : A x_dag = y) {c₂ δ t : ℝ} (ht : 0 ≤ t) (hyδ : ‖yδ - y‖ ≤ δ)
    (hres : ‖A (showalterMean A x₀ yδ t) - yδ‖ ≤ c₂ * δ) :
    ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ ≤ (c₂ + 1) * δ := by
  have hAz_eq : A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)) =
      (A (showalterMean A x₀ yδ t) - yδ) +
        (-NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ)) := by
    rw [apply_showalterMean_sub_split hy t]; abel
  have h2 := norm_add_le (A (showalterMean A x₀ yδ t) - yδ)
    (-NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ))
  rw [← hAz_eq, norm_neg] at h2
  linarith [norm_exp_neg_smul_adjGram_sub_le A ht hyδ]

/-- Logarithmic qualification estimate for `A (exp (-t • A* A) (x₀ - x†))` on `0 < t`. -/
theorem norm_apply_exp_neg_smul_gramOp_le_concaveLog
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    {μ ρ : ℝ} (hμ : 0 < μ) (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ) :
    ∃ C_q > 0, ∀ {t : ℝ}, 0 < t →
      ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ ≤
        C_q * ρ * (t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹) := by
  obtain ⟨w, hw_norm, hxw⟩ := (hasSourceCondition_def _ _ _ _ _).mp hsrc
  obtain ⟨C_l, hCl_pos, hconst_l⟩ :=
    (inSourceClass_iff _ _ _).mp (inSourceClass_concaveLogIndex hμ zero_lt_one (‖A‖ ^ 2))
  let C_h : ℝ := ((1 / 2 : ℝ) / (Real.exp 1 * 1)) ^ (1 / 2 : ℝ)
  have hconst_h :=
    inSourceClassConst_holderIndex (p := 1 / 2) (σ := 1) (by norm_num) zero_lt_one (‖A‖ ^ 2)
  let C_q : ℝ := 2 * Real.sqrt 2 * C_h * C_l
  obtain ⟨hw_sum, hw_tsum'⟩ := summable_tsum_inner_u_sq_le A u w
  have hw_tsum : (∑' j, ⟪w, (u j : X)⟫_ℝ ^ 2) ≤ ρ ^ 2 :=
    hw_tsum'.trans (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2)
  refine ⟨C_q, by positivity [hconst_h.const_pos], fun {t} ht ↦ ?_⟩
  have hρ_nn : 0 ≤ ρ := (norm_nonneg w).trans hw_norm
  have hA_sq : ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ ^ 2 ≤
      (C_q * ρ * (t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹)) ^ 2 := by
    rw [← tsum_norm_apply_sq hA]
    have hterm : ∀ j, (lam j) ^ 2 * ⟪NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag),
        (u j : X)⟫_ℝ ^ 2 ≤
        (C_q * (t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹)) ^ 2 * ⟪w, (u j : X)⟫_ℝ ^ 2 := fun j ↦ by
      rw [hxw, exp_smul_gramOp_cfc_inner_u hA (isIndexFunction_concaveLogIndex hμ) t w j]
      have hlam_pos := hA.lam_pos j
      have hlam_sq_pos : 0 < (lam j) ^ 2 := sq_pos_of_pos hlam_pos
      have hlam_le : (lam j) ^ 2 ≤ ‖A‖ ^ 2 :=
        lam_zero_eq_opNorm hA ▸ pow_le_pow_left₀ hlam_pos.le (hA.lam_antitone (Nat.zero_le j)) 2
      have hxp1 := hconst_h.exp_neg_mul_indexZeroExt_le_of_sigma_le_one le_rfl
        ⟨sq_nonneg _, hlam_le⟩ (half_pos ht)
      rw [indexZeroExt_of_pos _ hlam_sq_pos, holderIndex_of_pos _ hlam_sq_pos,
        holderIndex_of_pos _ (inv_pos.mpr (half_pos ht)),
        show ((lam j) ^ 2) ^ (1 / 2 : ℝ) = lam j by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hlam_pos.le],
        show (t / 2)⁻¹ = 2 * t⁻¹ by field_simp, Real.mul_rpow zero_le_two (inv_nonneg.mpr ht.le),
        Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow] at hxp1
      have hxp1' : Real.exp (-(lam j) ^ 2 * (t / 2)) * lam j ≤
          C_h * (Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) :=
        hxp1.trans_eq (by dsimp only [C_h]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring_nf)
      have hxp2 := hconst_l.exp_neg_mul_indexZeroExt_le_of_sigma_le_one le_rfl
        ⟨sq_nonneg _, hlam_le⟩ (half_pos ht)
      rw [indexZeroExt_of_pos _ hlam_sq_pos, show (t / 2)⁻¹ = 2 * t⁻¹ by field_simp] at hxp2
      have hxp2' := hxp2.trans (mul_le_mul_of_nonneg_left
        (concaveLogIndex_two_mul_le hμ (inv_pos.mpr ht)) hCl_pos.le)
      have hprod : Real.exp (-(lam j) ^ 2 * t) * lam j * concaveLogIndex μ ((lam j) ^ 2) ≤
          C_q * (t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹) := by
        refine ((mul_le_mul hxp1' hxp2' (mul_nonneg (Real.exp_pos _).le
          ((isIndexFunction_concaveLogIndex hμ).nonneg hlam_sq_pos))
          (by positivity)).trans_eq' ?_).trans_eq (by dsimp only [C_q]; ring)
        rw [show -(lam j) ^ 2 * t = -(lam j) ^ 2 * (t / 2) + -(lam j) ^ 2 * (t / 2) by ring,
          Real.exp_add]; ring
      rw [show (lam j) ^ 2 * (Real.exp (-(lam j) ^ 2 * t) * concaveLogIndex μ ((lam j) ^ 2) *
            ⟪w, (u j : X)⟫_ℝ) ^ 2 =
          (Real.exp (-(lam j) ^ 2 * t) * lam j * concaveLogIndex μ ((lam j) ^ 2)) ^ 2 *
            ⟪w, (u j : X)⟫_ℝ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity [(isIndexFunction_concaveLogIndex hμ).nonneg hlam_sq_pos])
          hprod 2) (sq_nonneg _)
    have hsum1 := Summable.tsum_le_tsum hterm (summable_norm_apply_sq hA _) (hw_sum.mul_left _)
    rw [tsum_mul_left] at hsum1
    exact hsum1.trans ((mul_le_mul_of_nonneg_left hw_tsum
      (sq_nonneg (C_q * (t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹)))).trans_eq (by ring))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity [hconst_h.const_pos])
    hρ_nn) (mul_nonneg (Real.rpow_nonneg ht.le _)
      ((isIndexFunction_concaveLogIndex hμ).nonneg (inv_pos.mpr ht))))).mp hA_sq

/-- Stopping-time qualification bound under a logarithmic source condition: any `t > 0` with
`c_res * δ ≤ ‖A (exp(-t A* A)(x₀ - x†))‖` satisfies `t ≤ C δ⁻² (log δ⁻¹)^(-2μ)`. -/
theorem qualification_le_concaveLog_of_lower
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    {μ ρ c_res : ℝ} (hμ : 0 < μ) (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ)
    (hc_res : 0 < c_res) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ {t δ : ℝ}, 0 < δ → δ < δ₀ → 0 < t →
      c_res * δ ≤ ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ →
      t ≤ C * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ) := by
  obtain ⟨w, hw_norm, _⟩ := (hasSourceCondition_def _ _ _ _ _).mp hsrc
  have hρ_nn : 0 ≤ ρ := (norm_nonneg w).trans hw_norm
  obtain ⟨C_q, hCq_pos, hqual⟩ := norm_apply_exp_neg_smul_gramOp_le_concaveLog hA hμ hsrc
  let c_s : ℝ := min (c_res / (2 * (C_q * ρ + 1))) (1 / 2)
  have hcs_pos : 0 < c_s := by positivity
  let δ₀ : ℝ := min 1 (Real.exp (-(μ + 1) / 2) * (μ + 1) ^ (-μ))
  refine ⟨c_s ^ (-2 : ℝ) * (1 / 2 + μ) ^ (2 * μ), by positivity, δ₀,
    lt_min zero_lt_one (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)),
    fun {t δ} hδ hδ_lt ht hres_lb ↦ ?_⟩
  let δ' : ℝ := c_s * δ
  have hδ'_pos : 0 < δ' := mul_pos hcs_pos hδ
  have hδ_lt1 : δ < 1 := hδ_lt.trans_le (min_le_left _ _)
  have hδ'_lt_δ : δ' < δ := mul_lt_of_lt_one_left hδ ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨t_up, ht_up_exp, ht_up_eq⟩ := exists_theta_eq_concaveLogIndex hμ hδ'_pos
    (hδ'_lt_δ.trans (hδ_lt.trans_le (min_le_right _ _)))
  have ht_up_pos : 0 < t_up := (Real.exp_pos _).trans_le ht_up_exp
  have hθ_gt : δ' < t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹ := by
    have h1 : c_s * (C_q * ρ + 1) ≤ c_res / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
        (by field_simp [(by positivity : 0 < C_q * ρ + 1).ne'])
    have h2 : c_res * δ ≤ (C_q * ρ + 1) * (t ^ (-1 / 2 : ℝ) * concaveLogIndex μ t⁻¹) :=
      hres_lb.trans ((hqual ht).trans (mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (Real.rpow_nonneg ht.le _)
          ((isIndexFunction_concaveLogIndex hμ).nonneg (inv_pos.mpr ht)))))
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt ((mul_le_mul_of_nonneg_right h1 hδ.le).trans_eq'
      (by ring)) (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self hc_res) hδ) h2))
      (by positivity : 0 ≤ C_q * ρ + 1)
  have ht_le_up : t ≤ t_up := by
    by_contra! hgt
    linarith [strictAntiOn_theta_concaveLog hμ ht_up_exp (ht_up_exp.trans hgt.le) hgt, ht_up_eq]
  have ht_up_sq : t_up = δ' ^ (-2 : ℝ) * (concaveLogIndex μ t_up⁻¹) ^ 2 := by
    have hsq := congrArg (fun x ↦ x ^ 2) ht_up_eq
    have hrpow_sq : (t_up ^ (-1 / 2 : ℝ)) ^ 2 = t_up⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_up_pos.le,
        show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [mul_pow, hrpow_sq] at hsq
    have hne : (concaveLogIndex μ t_up⁻¹) ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((isIndexFunction_concaveLogIndex hμ).pos (inv_pos.mpr ht_up_pos)).ne'
    rw [show δ' ^ (-2 : ℝ) = (δ' ^ 2)⁻¹ by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hδ'_pos.le]; norm_num,
      ← hsq, mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one, inv_inv]
  have hrate := concaveLogIndex_rate_bound hμ ht_up_exp hδ'_pos (hδ'_lt_δ.trans hδ_lt1) ht_up_eq
  have hlog_rpow : (Real.log δ'⁻¹) ^ (-2 * μ) ≤ (Real.log δ⁻¹) ^ (-2 * μ) :=
    Real.rpow_le_rpow_of_nonpos (Real.log_pos ((one_lt_inv₀ hδ).mpr hδ_lt1))
      (Real.log_le_log (inv_pos.mpr hδ) (inv_anti₀ hδ'_pos hδ'_lt_δ.le)) (by linarith)
  have h1 : t_up ≤ (c_s ^ (-2 : ℝ) * δ ^ (-2 : ℝ)) *
      ((1 / 2 + μ) ^ (2 * μ) * (Real.log δ'⁻¹) ^ (-2 * μ)) := by
    rw [ht_up_sq, show δ' = c_s * δ by rfl, Real.mul_rpow hcs_pos.le hδ.le]
    exact mul_le_mul_of_nonneg_left hrate (by positivity)
  exact ht_le_up.trans (h1.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog_rpow (by positivity)) (by positivity)).trans_eq (by ring)))

/-- **Sound Theorem 3(ii) stopping-time bound for `χ₁`**: under
`HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ`, `stoppingTimeMean A x₀ yδ τ δ ≤
C * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ)` for all small `δ > 0`. -/
theorem stoppingTimeMean_le_concaveLog
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {μ ρ : ℝ} (hμ : 0 < μ) (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ)
    {τ : ℝ} (hτ : 1 < τ) (hne : A x₀ ≠ y) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ : ℝ}, 0 < δ → δ < δ₀ → ‖yδ - y‖ ≤ δ →
      τ * δ < ‖A x₀ - yδ‖ ∧
        stoppingTimeMean A x₀ yδ τ δ ≤ C * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ) := by
  obtain ⟨C, hC_pos, δ₁, hδ₁_pos, hqual⟩ :=
    qualification_le_concaveLog_of_lower hA hμ hsrc (c_res := τ - 1) (by linarith)
  refine ⟨C, hC_pos, min δ₁ (‖A x₀ - y‖ / (τ + 1)),
    lt_min hδ₁_pos (div_pos (norm_sub_pos_iff.mpr hne) (by linarith)), fun {yδ δ} hδ hδ_lt hyδ ↦ ?_⟩
  have hinit : τ * δ < ‖A x₀ - yδ‖ := by
    have hmul : (τ + 1) * δ < ‖A x₀ - y‖ := by
      rw [mul_comm]; exact (lt_div_iff₀ (by linarith : 0 < τ + 1)).mp
        (hδ_lt.trans_le (min_le_right _ _))
    have htri := norm_add_le (A x₀ - yδ) (yδ - y)
    rw [show (A x₀ - yδ) + (yδ - y) = A x₀ - y by abel] at htri; linarith
  obtain ⟨ht_pos, hroot, _⟩ := exists_unique_root_discrepancyMean hy hτ hδ hyδ hinit
  have hres_eq : ‖A (showalterMean A x₀ yδ (stoppingTimeMean A x₀ yδ τ δ)) - yδ‖ = τ * δ := by
    rw [discrepancyMean_def] at hroot; exact eq_of_sub_eq_zero hroot
  exact ⟨hinit, hqual hδ (hδ_lt.trans_le (min_le_left _ _)) ht_pos
    (norm_apply_exp_neg_smul_gramOp_ge_of_res_ge hy ht_pos.le hyδ hres_eq.ge)⟩

/-- General spectral-cutoff bias estimate for any `IsIndexFunction φ`:
`‖exp(-t • A* A)(x₀ - x†)‖² ≤ ρ² (φ t_a⁻¹)² + t_a ‖A exp(-t • A* A)(x₀ - x†)‖²`. -/
theorem norm_exp_neg_smul_gramOp_sq_le_cutoff
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    {φ : ℝ → ℝ} {ρ : ℝ} (hφ : IsIndexFunction φ) (hsrc : HasSourceCondition A x₀ x_dag φ ρ)
    {t t_a : ℝ} (ht : 0 ≤ t) (hta : 0 < t_a) :
    ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ ^ 2 ≤
      ρ ^ 2 * (φ t_a⁻¹) ^ 2 +
        t_a * ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ ^ 2 := by
  obtain ⟨w, hw_norm, hxw⟩ := (hasSourceCondition_def _ _ _ _ _).mp hsrc
  let z : X := NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)
  have hz_mem : z ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u₀ hu₀
    dsimp only [z]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_exp_smul A.isSelfAdjoint_gramOp (-t)).star_eq,
      exp_smul_ker_eq_self A.isSelfAdjoint_gramOp
        (LinearMap.mem_ker.mp (A.ker_gramOp.symm ▸ hu₀)) (-t)]
    exact (Submodule.mem_orthogonal _ _).mp (hxw ▸ cfc_indexZeroExt_mem_ker_perp A hφ w) u₀ hu₀
  obtain ⟨hw_sum, hw_tsum'⟩ := summable_tsum_inner_u_sq_le A u w
  have hw_tsum : (∑' j, ⟪w, (u j : X)⟫_ℝ ^ 2) ≤ ρ ^ 2 :=
    hw_tsum'.trans (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2)
  have hsum_z := summable_inner_u_sq_of_mem_ker_perp u hz_mem
  have hsum_Az := summable_norm_apply_sq hA z
  rw [← tsum_inner_u_sq_of_mem_ker_perp u hz_mem, ← tsum_norm_apply_sq hA z]
  have htsum_bd : ∑' j, ⟪z, (u j : X)⟫_ℝ ^ 2 ≤
      (φ t_a⁻¹) ^ 2 * (∑' j, ⟪w, (u j : X)⟫_ℝ ^ 2) +
        t_a * (∑' j, (lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (hw_sum.mul_left _) (hsum_Az.mul_left _)]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_z ((hw_sum.mul_left _).add (hsum_Az.mul_left _))
    have hs_pos : 0 < (lam j) ^ 2 := sq_pos_of_pos (hA.lam_pos j)
    rcases le_or_gt ((lam j) ^ 2) t_a⁻¹ with hle | hgt
    · have hexp_sq : Real.exp (-(lam j) ^ 2 * t) ^ 2 ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [hs_pos]))
      have hφ_sq : φ ((lam j) ^ 2) ^ 2 ≤ φ t_a⁻¹ ^ 2 :=
        pow_le_pow_left₀ (hφ.nonneg hs_pos) (hφ.monotoneOn hs_pos (inv_pos.mpr hta) hle) 2
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      dsimp only [z]; rw [hxw, exp_smul_gramOp_cfc_inner_u hA hφ t w j, mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hexp_sq hφ_sq (sq_nonneg _) zero_le_one)
        (sq_nonneg _)).trans_eq (by ring)
    · have h1 : 1 ≤ t_a * (lam j) ^ 2 :=
        ((inv_lt_iff_one_lt_mul₀ hta).mp hgt).le.trans_eq (mul_comm _ _)
      exact le_add_of_nonneg_of_le (by positivity)
        ((le_mul_of_one_le_left (sq_nonneg _) h1).trans_eq (by ring))
  exact htsum_bd.trans (add_le_add
    ((mul_le_mul_of_nonneg_left hw_tsum (sq_nonneg _)).trans_eq (mul_comm _ _)) le_rfl)

/-- Exact-flow logarithmic bias bound from any residual upper bound `‖A x_mean(t) - yδ‖ ≤ c₂ δ`. -/
theorem norm_exp_neg_smul_gramOp_sq_le_concaveLog_of_res_le
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {μ ρ c₂ : ℝ} (hμ : 0 < μ) (hc₂ : 0 ≤ c₂)
    (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ t : ℝ}, 0 < δ → δ < δ₀ → 0 ≤ t → ‖yδ - y‖ ≤ δ →
      ‖A (showalterMean A x₀ yδ t) - yδ‖ ≤ c₂ * δ →
      ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ ^ 2 ≤ C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  let C : ℝ := (ρ ^ 2 + (c₂ + 1) ^ 2) * (1 / 2 + μ) ^ (2 * μ) + 1
  let δ₀ : ℝ := min 1 (Real.exp (-(μ + 1) / 2) * (μ + 1) ^ (-μ))
  refine ⟨C, by positivity, δ₀,
    lt_min zero_lt_one (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)),
    fun {yδ δ t} hδ hδ_lt ht hyδ hres ↦ ?_⟩
  have hAz := norm_apply_exp_neg_smul_gramOp_le_of_res_le hy ht hyδ hres
  obtain ⟨t_a, hta_exp, hta_eq⟩ :=
    exists_theta_eq_concaveLogIndex hμ hδ (hδ_lt.trans_le (min_le_right _ _))
  have hta_pos : 0 < t_a := (Real.exp_pos _).trans_le hta_exp
  have hta_mul : t_a * δ ^ 2 = (concaveLogIndex μ t_a⁻¹) ^ 2 := by
    have h1 : t_a * (t_a ^ (-1 / 2 : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hta_pos.le,
        show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        mul_inv_cancel₀ hta_pos.ne']
    rw [← hta_eq, mul_pow, ← mul_assoc, h1, one_mul]
  have hcut := norm_exp_neg_smul_gramOp_sq_le_cutoff hA (isIndexFunction_concaveLogIndex hμ)
    hsrc ht hta_pos
  have hAz_sq : t_a * ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ ^ 2 ≤
      (c₂ + 1) ^ 2 * (concaveLogIndex μ t_a⁻¹) ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAz 2) hta_pos.le).trans_eq
      (by rw [mul_pow, ← mul_assoc, mul_comm t_a, mul_assoc, hta_mul])
  have hrate := concaveLogIndex_rate_bound hμ hta_exp hδ (hδ_lt.trans_le (min_le_left _ _)) hta_eq
  have hlog_nn : 0 ≤ (Real.log δ⁻¹) ^ (-2 * μ) :=
    Real.rpow_nonneg (Real.log_pos ((one_lt_inv₀ hδ).mpr (hδ_lt.trans_le (min_le_left _ _)))).le _
  have hC_ge : (ρ ^ 2 + (c₂ + 1) ^ 2) * (1 / 2 + μ) ^ (2 * μ) ≤ C := by dsimp only [C]; linarith
  have h1 : ‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ ^ 2 ≤
      (ρ ^ 2 + (c₂ + 1) ^ 2) * (concaveLogIndex μ t_a⁻¹) ^ 2 := by linarith
  exact (h1.trans (mul_le_mul_of_nonneg_left hrate (by positivity))).trans
    ((mul_le_mul_of_nonneg_right hC_ge hlog_nn).trans_eq' (by ring))

/-- Deterministic Showalter logarithmic bias-plus-noise error bound from residual and stopping-time
bounds. -/
theorem norm_showalterMean_sub_sq_le_concaveLog_of_bounds
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {μ ρ c₂ C_t : ℝ} (hμ : 0 < μ) (hc₂ : 0 ≤ c₂) (hCt : 0 ≤ C_t)
    (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ t : ℝ}, 0 < δ → δ < δ₀ → 0 ≤ t → ‖yδ - y‖ ≤ δ →
      ‖A (showalterMean A x₀ yδ t) - yδ‖ ≤ c₂ * δ →
      t ≤ C_t * δ ^ (-2 : ℝ) * (Real.log δ⁻¹) ^ (-2 * μ) →
      ‖showalterMean A x₀ yδ t - x_dag‖ ^ 2 ≤ C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  obtain ⟨C_z, hCz_pos, δ₀, hδ₀_pos, hbias⟩ :=
    norm_exp_neg_smul_gramOp_sq_le_concaveLog_of_res_le hA hy hμ hc₂ hsrc
  refine ⟨2 * (C_z + vainikkoConst ^ 2 * C_t) + 1, by positivity, min δ₀ 1,
    lt_min hδ₀_pos zero_lt_one, fun {yδ δ t} hδ hδ_lt ht hyδ hres ht_ub ↦ ?_⟩
  have h1 : (vainikkoConst * Real.sqrt t * ‖yδ - y‖) ^ 2 ≤ vainikkoConst ^ 2 * (t * δ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyδ 2)
      (by positivity)).trans_eq (by ring)
  have h2 : t * δ ^ 2 ≤ C_t * (Real.log δ⁻¹) ^ (-2 * μ) := by
    refine (mul_le_mul_of_nonneg_right ht_ub (sq_nonneg δ)).trans_eq ?_
    rw [mul_assoc, mul_comm ((Real.log δ⁻¹) ^ (-2 * μ)), ← mul_assoc, mul_assoc C_t,
      ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ,
      show (-2 : ℝ) + ((2 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]
  have hnoise_sq : (vainikkoConst * Real.sqrt t * ‖yδ - y‖) ^ 2 ≤
      vainikkoConst ^ 2 * C_t * (Real.log δ⁻¹) ^ (-2 * μ) :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring))
  have hp2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_showalterMean_sub_le hA x₀ x_dag hy ht (yδ := yδ)) 2
  let d := vainikkoConst * Real.sqrt t * ‖yδ - y‖
  have hsq_sum : ‖showalterMean A x₀ yδ t - x_dag‖ ^ 2 ≤
      2 * (‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (‖NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)‖ - d)]
  have hz := hbias hδ (hδ_lt.trans_le (min_le_left _ _)) ht hyδ hres
  have hlog_nn : 0 ≤ (Real.log δ⁻¹) ^ (-2 * μ) := Real.rpow_nonneg
    (Real.log_pos ((one_lt_inv₀ hδ).mpr (hδ_lt.trans_le (min_le_right _ _)))).le _
  linarith [hsq_sum.trans (mul_le_mul_of_nonneg_left (add_le_add hz hnoise_sq) zero_le_two)]

/-- **Sound Theorem 3(ii) deterministic rate for `χ₁`**:
`‖showalterMean A x₀ yδ (stoppingTimeMean A x₀ yδ τ δ) - x_dag‖² ≤ C (log δ⁻¹)^(-2μ)`. -/
theorem norm_showalterMean_stoppingTimeMean_sub_sq_le_concaveLog
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {μ ρ : ℝ} (hμ : 0 < μ) (hsrc : HasSourceCondition A x₀ x_dag (concaveLogIndex μ) ρ)
    {τ : ℝ} (hτ : 1 < τ) (hne : A x₀ ≠ y) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ {yδ : Y} {δ : ℝ}, 0 < δ → δ < δ₀ → ‖yδ - y‖ ≤ δ →
      τ * δ < ‖A x₀ - yδ‖ ∧
        ‖showalterMean A x₀ yδ (stoppingTimeMean A x₀ yδ τ δ) - x_dag‖ ^ 2 ≤
          C * (Real.log δ⁻¹) ^ (-2 * μ) := by
  obtain ⟨C_t, hCt_pos, δ₁, hδ₁_pos, ht_bd⟩ :=
    stoppingTimeMean_le_concaveLog hA hy hμ hsrc hτ hne
  obtain ⟨C, hC_pos, δ₂, hδ₂_pos, hrate⟩ :=
    norm_showalterMean_sub_sq_le_concaveLog_of_bounds hA hy hμ (c₂ := τ)
      (by linarith) hCt_pos.le hsrc
  refine ⟨C, hC_pos, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {yδ δ} hδ hδ_lt hyδ ↦ ?_⟩
  obtain ⟨hinit, ht_ub⟩ := ht_bd hδ (hδ_lt.trans_le (min_le_left _ _)) hyδ
  obtain ⟨ht_pos, hroot, _⟩ := exists_unique_root_discrepancyMean hy hτ hδ hyδ hinit
  have hres_eq : ‖A (showalterMean A x₀ yδ (stoppingTimeMean A x₀ yδ τ δ)) - yδ‖ = τ * δ := by
    rw [discrepancyMean_def] at hroot; exact eq_of_sub_eq_zero hroot
  exact ⟨hinit, hrate hδ (hδ_lt.trans_le (min_le_right _ _)) ht_pos.le hyδ hres_eq.le ht_ub⟩

end DeterministicLogarithmicRate

end Papers.arxiv_2201_09411
