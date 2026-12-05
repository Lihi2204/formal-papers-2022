module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.SuitablePotential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.IntermediateValue

/-!
# Master Laplace Asymptotic Engine for Bulk and Edge Number Variance

This module formalizes under standard Lean axioms the central-window Gaussian saddle-point
sandwich and the dominated-convergence Riemann-sum engine governing the bulk and edge number
variance limits of two-dimensional complex ($\beta = 2$) and symplectic ($\beta = 4$) rotational
invariant Coulomb gases:

- Exact shifted Gaussian integral formulas on $\mathbb{R}$, $(-\infty, x)$, and $(y, x)$ in terms
  of the complementary error function `TauCeti.Real.erfc`;
- Two-sided Laplace saddle-point bounds for the truncated-to-planar moment ratio
  `lowerTruncMoment N g m a / planarMoment N g m` and its complementary-error-function scaling
  limit under $N^{1/2}$-rescaled slope offsets;
- Step-function Riemann-sum representation and Gaussian-envelope dominated convergence for the
  unified finite-$N$ variance sum `momentVarianceSum` at symmetry index $d \ge 1$ ($\beta = 2 d$),
  yielding the master bulk limit (`tendsto_momentVarianceSum_bulk`) and master edge limit
  (`tendsto_momentVarianceSum_edge`) in terms of `edgeScalingFun`.

## Main declarations

- `Papers.arxiv_2206_08815.tendsto_momentVarianceSum_bulk`
- `Papers.arxiv_2206_08815.tendsto_momentVarianceSum_edge`

## Source correspondence

- `ABEv2.tex`, Proposition 1.1 (`\label{Prop_VN rep}`,
  lines 401–413), Theorem 1.2 (`\label{Thm_number variance}`, lines 422–439), and Section 4.1
  (lines 1451–1590).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology ENNReal

namespace Papers.arxiv_2206_08815

/-! ### Central window Gaussian sandwich and bulk and edge number variance universality -/

private lemma gaussian_integrals {c : ℝ} (hc : 0 < c) (s₀ : ℝ) :
    (Integrable (fun s : ℝ ↦ Real.exp (-(c ^ 2 * (s - s₀) ^ 2))) ∧
      ∫ s : ℝ, Real.exp (-(c ^ 2 * (s - s₀) ^ 2)) = Real.sqrt Real.pi / c) ∧
    (∀ x : ℝ, ∫ s in Iio x, Real.exp (-(c ^ 2 * (s - s₀) ^ 2)) =
      Real.sqrt Real.pi / (2 * c) * TauCeti.Real.erfc (c * (s₀ - x))) ∧
    (∀ y x : ℝ, y ≤ x → ∫ s in Ioo y x, Real.exp (-(c ^ 2 * (s - s₀) ^ 2)) =
      Real.sqrt Real.pi / (2 * c) *
        (TauCeti.Real.erfc (c * (s₀ - x)) - TauCeti.Real.erfc (c * (s₀ - y)))) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-(c ^ 2 * (s - s₀) ^ 2))) := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq (sq_pos_of_pos hc)).comp_sub_right s₀
  have huniv : ∫ s : ℝ, Real.exp (-(c ^ 2 * (s - s₀) ^ 2)) = Real.sqrt Real.pi / c := by
    rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(c ^ 2 * u ^ 2))) s₀,
      show (fun u : ℝ ↦ Real.exp (-(c ^ 2 * u ^ 2))) = fun u : ℝ ↦ Real.exp (-c ^ 2 * u ^ 2) by
        ext u; congr 1; ring,
      integral_gaussian (c ^ 2), Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hc.le]
  have hiio : ∀ x : ℝ, ∫ s in Iio x, Real.exp (-(c ^ 2 * (s - s₀) ^ 2)) =
      Real.sqrt Real.pi / (2 * c) * TauCeti.Real.erfc (c * (s₀ - x)) := fun x ↦ by
    let ψ : ℝ → ℝ := fun t ↦ s₀ - c⁻¹ * t
    have himg : ψ '' Ioi (c * (s₀ - x)) = Iio x := by
      ext s; simp only [mem_image, mem_Ioi, mem_Iio, ψ]
      exact ⟨fun ⟨t, ht, h⟩ ↦ by
          have h1 : s₀ - x < c⁻¹ * t := by
            simpa [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left ht (inv_pos.mpr hc)
          linarith,
        fun hs ↦ ⟨c * (s₀ - s), mul_lt_mul_of_pos_left (by linarith) hc,
          by field_simp [hc.ne']; ring⟩⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (f' := fun _ ↦ -c⁻¹)
      (fun t _ ↦ (((hasDerivAt_id' t).const_mul c⁻¹).const_sub s₀).congr_deriv
        (by ring) |>.hasDerivWithinAt)
      (fun x₁ _ x₂ _ (h : s₀ - c⁻¹ * x₁ = s₀ - c⁻¹ * x₂) ↦
        mul_left_cancel₀ (inv_ne_zero hc.ne') (by linarith))]
    have hcongr : ∫ t in Ioi (c * (s₀ - x)),
        |-c⁻¹| • (fun s ↦ Real.exp (-(c ^ 2 * (s - s₀) ^ 2))) (ψ t) =
        ∫ t in Ioi (c * (s₀ - x)), c⁻¹ * Real.exp (-t ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [ψ]
      rw [abs_neg, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
      congr 2; field_simp [hc.ne']; ring
    rw [hcongr, integral_const_mul, TauCeti.Real.integral_Ioi_exp_neg_sq]; field_simp [hc.ne']
  refine ⟨⟨hint, huniv⟩, hiio, fun y x hyx ↦ ?_⟩
  have hunion : Iio y ∪ Ico y x = Iio x := Set.ext fun s ↦ by
    simp only [mem_union, mem_Iio, mem_Ico]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans_le hyx) And.right,
      fun h ↦ (lt_or_ge s y).imp id fun hy ↦ ⟨hy, h⟩⟩
  have hsum := setIntegral_union (s := Iio y) (t := Ico y x)
    (f := fun s : ℝ ↦ Real.exp (-(c ^ 2 * (s - s₀) ^ 2)))
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1)
    measurableSet_Ico hint.integrableOn hint.integrableOn
  rw [hunion, integral_Ico_eq_integral_Ioo, hiio x, hiio y] at hsum; linarith

private lemma saddlePoint_ratio_bounds {N : ℕ} (hN : 1 ≤ N) {R_max : EReal}
    {g : ℝ → EReal} {f : ℝ → ℝ}
    (hcoe : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, g r = (f r : EReal))
    (htop : ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → g r = ⊤)
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hlap : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, 0 < radialLaplacian f r)
    (m : ℕ) (hmom : HasFiniteMoments N (m + 1) g)
    {a r₀ γ_lo γ_hi s_star : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) (hγ_lo : 0 < γ_lo)
    (hγ_le : γ_lo ≤ γ_hi)
    (hcrit : deriv (fun v ↦ f (Real.exp v)) s_star = ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ))
    (hIcc : Icc (s_star - r₀) (s_star + r₀) ⊆ logDomain R_max)
    (hsa_dist : |Real.log a - s_star| < r₀)
    (hγ_bounds : ∀ u ∈ Icc (s_star - r₀) (s_star + r₀),
      γ_lo ≤ deriv (deriv fun v ↦ f (Real.exp v)) u ∧
        deriv (deriv fun v ↦ f (Real.exp v)) u ≤ γ_hi) :
    let s_a := Real.log a
    let c_lo := Real.sqrt ((N : ℝ) * γ_lo / 2)
    let c_hi := Real.sqrt ((N : ℝ) * γ_hi / 2)
    let T_N := 2 * Real.exp (-(N : ℝ) * (γ_lo / 2) * r₀ ^ 2) / ((N : ℝ) * γ_lo * r₀)
    (Real.sqrt Real.pi / (2 * c_hi) *
        (TauCeti.Real.erfc (c_hi * (s_star - s_a)) - TauCeti.Real.erfc (c_hi * r₀))) /
      (Real.sqrt Real.pi / c_lo + T_N) ≤
      lowerTruncMoment N g m a / planarMoment N g m ∧
    lowerTruncMoment N g m a / planarMoment N g m ≤
      (Real.sqrt Real.pi / (2 * c_lo) * TauCeti.Real.erfc (c_lo * (s_star - s_a)) + T_N) /
        (Real.sqrt Real.pi / c_hi * (1 - TauCeti.Real.erfc (c_hi * r₀))) := by
  intro s_a c_lo c_hi T_N
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_hi : 0 < γ_hi := hγ_lo.trans_le hγ_le
  have hclo_pos : 0 < c_lo := Real.sqrt_pos.mpr (by positivity)
  have hchi_pos : 0 < c_hi := Real.sqrt_pos.mpr (by positivity)
  have hclo_sq : c_lo ^ 2 = (N : ℝ) * (γ_lo / 2) := by
    dsimp [c_lo]; rw [Real.sq_sqrt (by positivity)]; ring
  have hchi_sq : c_hi ^ 2 = (N : ℝ) * (γ_hi / 2) := by
    dsimp [c_hi]; rw [Real.sq_sqrt (by positivity)]; ring
  let α := ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ)
  let Φ : ℝ → ℝ := fun v ↦ f (Real.exp v); let ψ : ℝ → ℝ := fun s ↦ Φ s - α * s
  let w₀ : ℝ → ℝ := fun s ↦ Real.exp (-(N : ℝ) * (ψ s - ψ s_star))
  have hs_star_mem : s_star ∈ Icc (s_star - r₀) (s_star + r₀) := ⟨by linarith, by linarith⟩
  have hs_a_lt : s_star - r₀ < s_a ∧ s_a < s_star + r₀ := by
    have := abs_lt.mp hsa_dist; exact ⟨by linarith, by linarith⟩
  have haR : (a : EReal) < R_max := by
    simpa [s_a, Real.exp_log ha] using hIcc ⟨hs_a_lt.1.le, hs_a_lt.2.le⟩
  have hint_m := ((hasFiniteMoments_iff N (m + 1) g).mp hmom).2 m (Nat.lt_succ_self m) |>.1
  have hw₀_eq : ∀ s, w₀ s = Real.exp ((N : ℝ) * ψ s_star) * Real.exp (-(N : ℝ) * ψ s) :=
    fun s ↦ by dsimp [w₀]; rw [← Real.exp_add]; congr 1; ring
  have hint_U : IntegrableOn w₀ (logDomain R_max) volume := by
    rw [funext hw₀_eq]; exact (logIntegrand_integrableOn hN hcoe htop m hint_m).const_mul _
  have hratio_eq : lowerTruncMoment N g m a / planarMoment N g m =
      (∫ s in Iio s_a, w₀ s) / (∫ s in logDomain R_max, w₀ s) := by
    have hme := moment_eq_logIntegrals hN hcoe htop m ha haR
    rw [hme.2.1, hme.1, mul_div_mul_left _ _ two_ne_zero]
    simp_rw [hw₀_eq, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    rfl
  have htay_window : ∀ s ∈ Icc (s_star - r₀) (s_star + r₀),
      Real.exp (-(c_hi ^ 2 * (s - s_star) ^ 2)) ≤ w₀ s ∧
        w₀ s ≤ Real.exp (-(c_lo ^ 2 * (s - s_star) ^ 2)) := fun s hs ↦ by
    obtain ⟨hlo, hhi⟩ := taylor_quadratic_bounds_logProfile hf hIcc hγ_bounds hs_star_mem hs
    rw [hcrit] at hlo hhi
    exact ⟨Real.exp_le_exp.mpr (by rw [hchi_sq]; dsimp [ψ, Φ, α] at *; nlinarith),
      Real.exp_le_exp.mpr (by rw [hclo_sq]; dsimp [ψ, Φ, α] at *; nlinarith)⟩
  have hexp_l := (integrableOn_exp_neg_abs_half (by positivity : 0 < (N : ℝ) * (γ_lo * r₀))
    (s_star - r₀)).2
  have hexp_r := (integrableOn_exp_neg_abs_half (by positivity : 0 < (N : ℝ) * (γ_lo * r₀))
    (s_star + r₀)).1
  let C_tail : ℝ := Real.exp (-(N : ℝ) * (γ_lo / 2) * r₀ ^ 2)
  have htail_left : ∫ s in Iio (s_star - r₀), w₀ s ≤ T_N / 2 := by
    let s₁ := s_star - r₀
    have hs₁_mem : s₁ ∈ Icc (s_star - r₀) (s_star + r₀) := ⟨le_rfl, by linarith⟩
    have hψ_s₁ : γ_lo / 2 * r₀ ^ 2 ≤ ψ s₁ - ψ s_star := by
      have hlo := (taylor_quadratic_bounds_logProfile hf hIcc hγ_bounds hs_star_mem hs₁_mem).1
      rw [hcrit] at hlo
      have hsq : (s₁ - s_star) ^ 2 = r₀ ^ 2 := by dsimp [s₁]; ring
      dsimp [ψ, Φ, α] at *; linarith
    have hd_s₁ : deriv Φ s₁ ≤ α - γ_lo * r₀ := by
      have h1 := (deriv_logProfile_bounds hf hIcc hγ_bounds hs₁_mem hs_star_mem
        (by dsimp [s₁]; linarith)).1
      rw [hcrit] at h1; dsimp [Φ, s₁, α] at *; linarith
    have hint_cl : IntegrableOn
        (fun s ↦ C_tail * Real.exp (-((N : ℝ) * (γ_lo * r₀) * (s_star - r₀ - s))))
        (Iio (s_star - r₀)) volume := hexp_l.1.const_mul C_tail
    refine (setIntegral_mono_on (hint_U.mono_set (Iio_subset_logDomain (hIcc hs₁_mem)))
      hint_cl measurableSet_Iio fun s hs ↦ ?_).trans_eq ?_
    · have htan := tangent_le_logProfile hf hlap (hIcc hs₁_mem)
        (Iio_subset_logDomain (hIcc hs₁_mem) hs)
      have hslope : α * (s - s₁) + γ_lo * r₀ * (s₁ - s) ≤ deriv Φ s₁ * (s - s₁) := by
        have hs_lt : s < s₁ := mem_Iio.mp hs
        linarith [mul_le_mul_of_nonpos_right hd_s₁ (by linarith : s - s₁ ≤ 0),
          show (α - γ_lo * r₀) * (s - s₁) = α * (s - s₁) + γ_lo * r₀ * (s₁ - s) by ring]
      have hψ_lb : γ_lo / 2 * r₀ ^ 2 + γ_lo * r₀ * (s_star - r₀ - s) ≤ ψ s - ψ s_star := by
        dsimp [ψ, Φ, s₁] at htan hψ_s₁ hslope ⊢; linarith
      dsimp only [C_tail, w₀]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      linarith [mul_le_mul_of_nonpos_left hψ_lb (by linarith : -(N : ℝ) ≤ 0),
        show -(N : ℝ) * (γ_lo / 2 * r₀ ^ 2 + γ_lo * r₀ * (s_star - r₀ - s)) =
          -(N : ℝ) * (γ_lo / 2) * r₀ ^ 2 + -((N : ℝ) * (γ_lo * r₀) * (s_star - r₀ - s)) by ring]
    · rw [integral_const_mul, hexp_l.2]; dsimp [T_N, C_tail]
      field_simp [hNR_pos.ne', hγ_lo.ne', hr₀.ne']
  have htail_right : ∫ s in logDomain R_max ∩ Ioi (s_star + r₀), w₀ s ≤ T_N / 2 := by
    let s₂ := s_star + r₀
    have hs₂_mem : s₂ ∈ Icc (s_star - r₀) (s_star + r₀) := ⟨by linarith, le_rfl⟩
    have hψ_s₂ : γ_lo / 2 * r₀ ^ 2 ≤ ψ s₂ - ψ s_star := by
      have hlo := (taylor_quadratic_bounds_logProfile hf hIcc hγ_bounds hs_star_mem hs₂_mem).1
      rw [hcrit] at hlo
      have hsq : (s₂ - s_star) ^ 2 = r₀ ^ 2 := by dsimp [s₂]; ring
      dsimp [ψ, Φ, α] at *; linarith
    have hd_s₂ : α + γ_lo * r₀ ≤ deriv Φ s₂ := by
      have h1 := (deriv_logProfile_bounds hf hIcc hγ_bounds hs_star_mem hs₂_mem
        (by dsimp [s₂]; linarith)).1
      rw [hcrit] at h1; dsimp [Φ, s₂, α] at *; linarith
    have hint_cr : IntegrableOn
        (fun s ↦ C_tail * Real.exp (-((N : ℝ) * (γ_lo * r₀) * (s - (s_star + r₀)))))
        (Ioi (s_star + r₀)) volume := hexp_r.1.const_mul C_tail
    refine (setIntegral_mono_on (hint_U.mono_set inter_subset_left)
      (hint_cr.mono_set inter_subset_right)
      ((logDomain_open_convex R_max).1.measurableSet.inter measurableSet_Ioi) fun s hs ↦ ?_).trans
      ((setIntegral_mono_set (s := logDomain R_max ∩ Ioi (s_star + r₀)) (t := Ioi (s_star + r₀))
        hint_cr (Eventually.of_forall fun _ ↦ by dsimp [C_tail]; positivity)
        (Eventually.of_forall fun _ hs ↦ hs.2)).trans_eq ?_)
    · have htan := tangent_le_logProfile hf hlap (hIcc hs₂_mem) hs.1
      have hslope : α * (s - s₂) + γ_lo * r₀ * (s - s₂) ≤ deriv Φ s₂ * (s - s₂) := by
        have hs_gt : s₂ < s := mem_Ioi.mp hs.2
        linarith [mul_le_mul_of_nonneg_right hd_s₂ (by linarith : 0 ≤ s - s₂),
          show (α + γ_lo * r₀) * (s - s₂) = α * (s - s₂) + γ_lo * r₀ * (s - s₂) by ring]
      have hψ_lb : γ_lo / 2 * r₀ ^ 2 + γ_lo * r₀ * (s - (s_star + r₀)) ≤ ψ s - ψ s_star := by
        dsimp [ψ, Φ, s₂] at htan hψ_s₂ hslope ⊢; linarith
      dsimp only [C_tail, w₀]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      linarith [mul_le_mul_of_nonpos_left hψ_lb (by linarith : -(N : ℝ) ≤ 0),
        show -(N : ℝ) * (γ_lo / 2 * r₀ ^ 2 + γ_lo * r₀ * (s - (s_star + r₀))) =
          -(N : ℝ) * (γ_lo / 2) * r₀ ^ 2 + -((N : ℝ) * (γ_lo * r₀) * (s - (s_star + r₀))) by
          ring]
    · rw [integral_const_mul, hexp_r.2]; dsimp [T_N, C_tail]
      field_simp [hNR_pos.ne', hγ_lo.ne', hr₀.ne']
  have hG_lo := gaussian_integrals hclo_pos s_star
  have hG_hi := gaussian_integrals hchi_pos s_star
  have hT_pos : 0 < T_N := by dsimp [T_N]; positivity
  have hnum_lb : Real.sqrt Real.pi / (2 * c_hi) *
      (TauCeti.Real.erfc (c_hi * (s_star - s_a)) - TauCeti.Real.erfc (c_hi * r₀)) ≤
      ∫ s in Iio s_a, w₀ s := by
    have hsub_Icc : Ioo (s_star - r₀) s_a ⊆ Icc (s_star - r₀) (s_star + r₀) := fun _ hs ↦
      ⟨hs.1.le, hs.2.le.trans hs_a_lt.2.le⟩
    have h1 : ∫ s in Ioo (s_star - r₀) s_a, Real.exp (-(c_hi ^ 2 * (s - s_star) ^ 2)) ≤
        ∫ s in Ioo (s_star - r₀) s_a, w₀ s :=
      setIntegral_mono_on hG_hi.1.1.integrableOn (hint_U.mono_set (hsub_Icc.trans hIcc))
        measurableSet_Ioo fun s hs ↦ (htay_window s (hsub_Icc hs)).1
    rw [hG_hi.2.2 _ _ hs_a_lt.1.le, show s_star - (s_star - r₀) = r₀ by ring] at h1
    exact h1.trans (setIntegral_mono_set
      (hint_U.mono_set (Iio_subset_logDomain (hIcc ⟨hs_a_lt.1.le, hs_a_lt.2.le⟩)))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ (hs : _ ∈ Ioo (s_star - r₀) s_a) ↦ hs.2))
  have hnum_ub : ∫ s in Iio s_a, w₀ s ≤
      Real.sqrt Real.pi / (2 * c_lo) * TauCeti.Real.erfc (c_lo * (s_star - s_a)) + T_N := by
    have hint_ind := ((hint_U.mono_set
      (Iio_subset_logDomain (hIcc ⟨le_rfl, by linarith⟩))).integrable_indicator
      measurableSet_Iio).integrableOn (s := Iio s_a)
    have hpt : ∫ s in Iio s_a, w₀ s ≤ ∫ s in Iio s_a,
        ((Iio (s_star - r₀)).indicator w₀ s + Real.exp (-(c_lo ^ 2 * (s - s_star) ^ 2))) := by
      refine setIntegral_mono_on
        (hint_U.mono_set (Iio_subset_logDomain (hIcc ⟨hs_a_lt.1.le, hs_a_lt.2.le⟩)))
        (hint_ind.add hG_lo.1.1.integrableOn) measurableSet_Iio fun s hs ↦ ?_
      rcases lt_or_ge s (s_star - r₀) with hlt | hge
      · rw [indicator_of_mem hlt]; linarith [Real.exp_pos (-(c_lo ^ 2 * (s - s_star) ^ 2))]
      · rw [indicator_of_notMem (not_lt.mpr hge), zero_add]
        exact (htay_window s ⟨hge, hs.le.trans hs_a_lt.2.le⟩).2
    rw [integral_add hint_ind hG_lo.1.1.integrableOn, setIntegral_indicator measurableSet_Iio,
      inter_eq_right.mpr fun _ hs ↦ lt_trans hs hs_a_lt.1, hG_lo.2.1 s_a] at hpt
    linarith
  have hden_lb : Real.sqrt Real.pi / c_hi * (1 - TauCeti.Real.erfc (c_hi * r₀)) ≤
      ∫ s in logDomain R_max, w₀ s := by
    have hsub_U : Ioo (s_star - r₀) (s_star + r₀) ⊆ logDomain R_max :=
      Ioo_subset_Icc_self.trans hIcc
    have h1 : ∫ s in Ioo (s_star - r₀) (s_star + r₀), Real.exp (-(c_hi ^ 2 * (s - s_star) ^ 2)) ≤
        ∫ s in Ioo (s_star - r₀) (s_star + r₀), w₀ s :=
      setIntegral_mono_on hG_hi.1.1.integrableOn (hint_U.mono_set hsub_U) measurableSet_Ioo
        fun s hs ↦ (htay_window s (Ioo_subset_Icc_self hs)).1
    rw [hG_hi.2.2 _ _ (by linarith), show c_hi * (s_star - (s_star + r₀)) = -(c_hi * r₀) by ring,
      show c_hi * (s_star - (s_star - r₀)) = c_hi * r₀ by ring, TauCeti.Real.erfc_neg] at h1
    exact (by field_simp [hchi_pos.ne']; ring : Real.sqrt Real.pi / c_hi * _ = _).trans_le
      (h1.trans (setIntegral_mono_set hint_U (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall hsub_U)))
  have hden_ub : ∫ s in logDomain R_max, w₀ s ≤ Real.sqrt Real.pi / c_lo + T_N := by
    let U := logDomain R_max; have hmeasU := (logDomain_open_convex R_max).1.measurableSet
    have hint_l := ((hint_U.mono_set
      (Iio_subset_logDomain (hIcc ⟨le_rfl, by linarith⟩))).integrable_indicator
      measurableSet_Iio).integrableOn (s := U)
    have hint_r : IntegrableOn ((U ∩ Ioi (s_star + r₀)).indicator w₀) U :=
      ((hint_U.mono_set (inter_subset_left (t := Ioi (s_star + r₀)))).integrable_indicator
        (hmeasU.inter measurableSet_Ioi)).integrableOn (s := U)
    have hint_lg : IntegrableOn (fun s ↦ (Iio (s_star - r₀)).indicator w₀ s +
        Real.exp (-(c_lo ^ 2 * (s - s_star) ^ 2))) U := hint_l.add hG_lo.1.1.integrableOn
    have hpt : ∫ s in U, w₀ s ≤ ∫ s in U, ((Iio (s_star - r₀)).indicator w₀ s +
        Real.exp (-(c_lo ^ 2 * (s - s_star) ^ 2)) + (U ∩ Ioi (s_star + r₀)).indicator w₀ s) := by
      refine setIntegral_mono_on hint_U (hint_lg.add hint_r) hmeasU fun s hs ↦ ?_
      have hnn1 : 0 ≤ (Iio (s_star - r₀)).indicator w₀ s :=
        indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s
      have hnn2 : 0 ≤ (U ∩ Ioi (s_star + r₀)).indicator w₀ s :=
        indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s
      rcases lt_or_ge s (s_star - r₀) with hlt | hge
      · rw [indicator_of_mem hlt]
        linarith only [hnn2, Real.exp_pos (-(c_lo ^ 2 * (s - s_star) ^ 2))]
      · rcases le_or_gt s (s_star + r₀) with hle | hgt
        · linarith only [hnn1, hnn2, (htay_window s ⟨hge, hle⟩).2]
        · rw [indicator_of_mem (show s ∈ U ∩ Ioi (s_star + r₀) from ⟨hs, hgt⟩)]
          linarith only [hnn1, Real.exp_pos (-(c_lo ^ 2 * (s - s_star) ^ 2))]
    rw [integral_add hint_lg hint_r, integral_add hint_l hG_lo.1.1.integrableOn,
      setIntegral_indicator measurableSet_Iio,
      inter_eq_right.mpr (Iio_subset_logDomain (hIcc ⟨le_rfl, by linarith only [hr₀]⟩)),
      setIntegral_indicator (hmeasU.inter measurableSet_Ioi),
      inter_eq_right.mpr (inter_subset_left (t := Ioi (s_star + r₀)))] at hpt
    have hg_le : ∫ s in U, Real.exp (-(c_lo ^ 2 * (s - s_star) ^ 2)) ≤ Real.sqrt Real.pi / c_lo :=
      (setIntegral_le_integral hG_lo.1.1
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans_eq hG_lo.1.2
    linarith only [hpt, htail_left, htail_right, hg_le]
  have herfc_r₀_lt1 : TauCeti.Real.erfc (c_hi * r₀) < 1 := by
    rw [← TauCeti.Real.erfc_zero]; exact TauCeti.Real.strictAnti_erfc (by positivity)
  have hden_pos : 0 < ∫ s in logDomain R_max, w₀ s :=
    lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) hden_lb
  rw [hratio_eq]
  refine ⟨?_, div_le_div₀ (add_nonneg (mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)
    hT_pos.le) hnum_ub (mul_pos (by positivity) (by linarith)) hden_lb⟩
  rcases le_or_gt (TauCeti.Real.erfc (c_hi * (s_star - s_a)) - TauCeti.Real.erfc (c_hi * r₀)) 0
    with hneg | hpos
  · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
      (by positivity)).trans (div_nonneg
      (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ (Real.exp_pos _).le) hden_pos.le)
  · exact div_le_div₀ (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ (Real.exp_pos _).le)
      hnum_lb hden_pos hden_ub

private lemma tendsto_lowerTruncMoment_div_planarMoment_of_scaled_diff
    {β : ℝ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ} (h : IsSuitablePotential β gseq gLim)
    {a₀ u : ℝ} (ha₀ : a₀ ∈ Ioc 0 1) {a_seq : ℕ → ℝ} (ha_lim : Tendsto a_seq atTop (𝓝 a₀))
    {m_seq : ℕ → ℕ}
    (hu_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) *
      (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) - a_seq N * deriv gLim (a_seq N))) atTop (𝓝 u)) :
    Tendsto (fun N : ℕ ↦ lowerTruncMoment N (gseq N) (m_seq N) (a_seq N) /
      planarMoment N (gseq N) (m_seq N)) atTop
      (𝓝 (TauCeti.Real.erfc (u / (2 * a₀ * Real.sqrt (2 * radialLaplacian gLim a₀))) / 2)) := by
  have h_suit := h
  obtain ⟨R_max, fseq, hR, _, hcoe, htop, _, _, ⟨hc2Lim, hc2N⟩, _, hlapN, _, hunif⟩ :=
    (isSuitablePotential_iff _ _ _).mp h
  let s₀ := Real.log a₀; have ha₀_pos : 0 < a₀ := ha₀.1
  have hs₀_U : s₀ ∈ logDomain R_max := by
    simpa [s₀, Real.exp_log ha₀_pos] using lt_of_le_of_lt (by exact_mod_cast ha₀.2) hR
  let γ₀ : ℝ := deriv (deriv fun v ↦ gLim (Real.exp v)) s₀
  have hγ₀_eq : γ₀ = 4 * a₀ ^ 2 * radialLaplacian gLim a₀ := by
    dsimp [γ₀, s₀]
    rw [(hasDerivAt_deriv_comp_exp hc2Lim hs₀_U).deriv, two_mul, Real.exp_add,
      Real.exp_log ha₀_pos]
    ring
  have hlap_a₀ : 0 < radialLaplacian gLim a₀ := h_suit.radialLaplacian_pos ha₀
  have hγ₀_pos : 0 < γ₀ := by rw [hγ₀_eq]; positivity
  rw [show 2 * a₀ * Real.sqrt (2 * radialLaplacian gLim a₀) = Real.sqrt (2 * γ₀) by
    symm
    rw [hγ₀_eq, show 2 * (4 * a₀ ^ 2 * radialLaplacian gLim a₀) =
      (2 * a₀) ^ 2 * (2 * radialLaplacian gLim a₀) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
  obtain ⟨S_max, hS_pos, hIic_U⟩ := exists_radius_delta hR
  have hs_lim : Tendsto (fun N ↦ Real.log (a_seq N)) atTop (𝓝 s₀) :=
    (Real.continuousAt_log ha₀_pos.ne').tendsto.comp ha_lim
  let u_lo (δ_γ : ℝ) : ℝ := min (u / (γ₀ - δ_γ)) (u / (γ₀ + δ_γ))
  let u_hi (δ_γ : ℝ) : ℝ := max (u / (γ₀ - δ_γ)) (u / (γ₀ + δ_γ))
  let G_lo : ℝ → ℝ := fun δ_γ ↦
    Real.sqrt ((γ₀ - δ_γ) / (γ₀ + δ_γ)) *
      TauCeti.Real.erfc (Real.sqrt ((γ₀ + δ_γ) / 2) * u_hi δ_γ) / 2
  let G_hi : ℝ → ℝ := fun δ_γ ↦
    Real.sqrt ((γ₀ + δ_γ) / (γ₀ - δ_γ)) *
      TauCeti.Real.erfc (Real.sqrt ((γ₀ - δ_γ) / 2) * u_lo δ_γ) / 2
  have harg0 : Real.sqrt (γ₀ / 2) * (u / γ₀) = u / Real.sqrt (2 * γ₀) := by
    rw [Real.sqrt_div hγ₀_pos.le, Real.sqrt_mul zero_le_two]
    have h2 := Real.sqrt_pos.mpr two_pos; have hγs := Real.sqrt_pos.mpr hγ₀_pos
    field_simp [h2.ne', hγs.ne', hγ₀_pos.ne']; rw [Real.sq_sqrt hγ₀_pos.le]; ring
  have hGlo_0 : G_lo 0 = TauCeti.Real.erfc (u / Real.sqrt (2 * γ₀)) / 2 := by
    dsimp only [G_lo, u_hi]
    rw [sub_zero, add_zero, div_self hγ₀_pos.ne', Real.sqrt_one, one_mul, max_self, harg0]
  have hGhi_0 : G_hi 0 = TauCeti.Real.erfc (u / Real.sqrt (2 * γ₀)) / 2 := by
    dsimp only [G_hi, u_lo]
    rw [sub_zero, add_zero, div_self hγ₀_pos.ne', Real.sqrt_one, one_mul, min_self, harg0]
  have hcont_Glo : ContinuousAt G_lo 0 := by
    dsimp [G_lo, u_hi]
    refine (((ContinuousAt.sqrt (continuousAt_id.const_sub γ₀ |>.div
      (continuousAt_id.const_add γ₀) (by simp [hγ₀_pos.ne']))).mul
      (TauCeti.Real.continuous_erfc.continuousAt.comp ((ContinuousAt.sqrt (by fun_prop)).mul
        ((continuousAt_const.div (continuousAt_id.const_sub γ₀) (by simp [hγ₀_pos.ne'])).max
          (continuousAt_const.div (continuousAt_id.const_add γ₀)
            (by simp [hγ₀_pos.ne'])))))).div_const 2)
  have hcont_Ghi : ContinuousAt G_hi 0 := by
    dsimp [G_hi, u_lo]
    refine (((ContinuousAt.sqrt (continuousAt_id.const_add γ₀ |>.div
      (continuousAt_id.const_sub γ₀) (by simp [hγ₀_pos.ne']))).mul
      (TauCeti.Real.continuous_erfc.continuousAt.comp ((ContinuousAt.sqrt (by fun_prop)).mul
        ((continuousAt_const.div (continuousAt_id.const_sub γ₀) (by simp [hγ₀_pos.ne'])).min
          (continuousAt_const.div (continuousAt_id.const_add γ₀)
            (by simp [hγ₀_pos.ne'])))))).div_const 2)
  have hbox : ∀ δ_γ : ℝ, 0 < δ_γ → δ_γ < γ₀ / 2 →
      ∃ (Q_lo Q_hi : ℕ → ℝ), Tendsto Q_lo atTop (𝓝 (G_lo δ_γ)) ∧
        Tendsto Q_hi atTop (𝓝 (G_hi δ_γ)) ∧
        ∀ᶠ N : ℕ in atTop,
          Q_lo N ≤ lowerTruncMoment N (gseq N) (m_seq N) (a_seq N) /
              planarMoment N (gseq N) (m_seq N) ∧
            lowerTruncMoment N (gseq N) (m_seq N) (a_seq N) /
              planarMoment N (gseq N) (m_seq N) ≤ Q_hi N := by
    intro δ_γ hδγ_pos hδγ_lt
    have hcont_at_d2 : ContinuousAt (deriv (deriv fun v ↦ gLim (Real.exp v))) s₀ :=
      ((continuousOn_deriv2_comp_exp hc2Lim) s₀ hs₀_U).continuousAt
        ((logDomain_open_convex R_max).1.mem_nhds hs₀_U)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_d2⟩ := Metric.continuousAt_iff.mp hcont_at_d2 (δ_γ / 2)
      (half_pos hδγ_pos)
    let r₀ : ℝ := min (S_max / 3) (δ₁ / 3)
    have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
    have hs₀_le : s₀ ≤ 0 := Real.log_nonpos ha₀_pos.le ha₀.2
    have hr₀_le : r₀ ≤ S_max / 3 := min_le_left _ _
    have hIcc_2r₀ : Icc (s₀ - 2 * r₀) (s₀ + 2 * r₀) ⊆ logDomain R_max := fun _ hs ↦
      hIic_U (mem_Iic.mpr (by linarith [hs.2, hs₀_le, hr₀_le, hS_pos]))
    have hunif_2r₀ := tendstoUniformlyOn_logProfile hc2Lim hc2N hunif
      (by linarith : s₀ - 2 * r₀ ≤ s₀ + 2 * r₀) (hIcc_2r₀ ⟨by linarith, le_rfl⟩)
    let γ_lo : ℝ := γ₀ - δ_γ; let γ_hi : ℝ := γ₀ + δ_γ
    have hγ_lo_pos : 0 < γ_lo := by dsimp [γ_lo]; linarith
    have hγ_hi_pos : 0 < γ_hi := by dsimp [γ_hi]; linarith
    have hev_d2 : ∀ᶠ N : ℕ in atTop, ∀ v ∈ Icc (s₀ - 2 * r₀) (s₀ + 2 * r₀),
        γ_lo ≤ deriv (deriv fun w ↦ fseq N (Real.exp w)) v ∧
          deriv (deriv fun w ↦ fseq N (Real.exp w)) v ≤ γ_hi := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_2r₀.2) (δ_γ / 2)
        (half_pos hδγ_pos)] with N hN v hv
      have hd1 := hδ₁_d2 (show dist v s₀ < δ₁ by
        rw [Real.dist_eq, abs_lt]; have := min_le_right (S_max / 3) (δ₁ / 3)
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      have hd2 := hN v hv; rw [Real.dist_eq] at hd1 hd2
      exact ⟨by dsimp [γ_lo, γ₀] at *; linarith [abs_lt.mp hd1, abs_lt.mp hd2],
        by dsimp [γ_hi, γ₀] at *; linarith [abs_lt.mp hd1, abs_lt.mp hd2]⟩
    have hnum_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) *
        (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
          deriv (fun w ↦ fseq N (Real.exp w)) (Real.log (a_seq N)))) atTop (𝓝 u) := by
      have hrem : Tendsto (fun N : ℕ ↦
          Real.sqrt (N : ℝ) * (deriv (fun w ↦ gLim (Real.exp w)) (Real.log (a_seq N)) -
            deriv (fun w ↦ fseq N (Real.exp w)) (Real.log (a_seq N)))) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          ((Metric.tendstoUniformlyOn_iff.mp hunif_2r₀.1) ε hε)
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
          (hs_lim.eventually (Metric.ball_mem_nhds s₀ hr₀_pos))
        refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
        have hb := hN₂ N ((le_max_right N₁ N₂).trans hN)
        rw [Real.dist_eq, abs_lt] at hb
        have hu := hN₁ N ((le_max_left N₁ N₂).trans hN) (Real.log (a_seq N))
          ⟨by linarith, by linarith⟩
        rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hu
        rw [dist_zero_right, Real.norm_eq_abs, show Real.sqrt (N : ℝ) *
            (deriv (fun w ↦ gLim (Real.exp w)) (Real.log (a_seq N)) -
              deriv (fun w ↦ fseq N (Real.exp w)) (Real.log (a_seq N))) =
            -(Real.sqrt (N : ℝ) * (deriv (fun w ↦ fseq N (Real.exp w)) (Real.log (a_seq N)) -
              deriv (fun w ↦ gLim (Real.exp w)) (Real.log (a_seq N)))) by ring, abs_neg]
        exact hu
      have hsum0 : Tendsto (fun N : ℕ ↦
          Real.sqrt (N : ℝ) * (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
            a_seq N * deriv gLim (a_seq N)) +
          Real.sqrt (N : ℝ) * (deriv (fun w ↦ gLim (Real.exp w)) (Real.log (a_seq N)) -
            deriv (fun w ↦ fseq N (Real.exp w)) (Real.log (a_seq N)))) atTop (𝓝 u) := by
        simpa using hu_lim.add hrem
      refine hsum0.congr' ?_
      filter_upwards [ha_lim.eventually (eventually_gt_nhds (half_lt_self ha₀_pos)),
        hs_lim.eventually (Metric.ball_mem_nhds s₀ hr₀_pos)] with N haN hsN
      rw [Real.dist_eq, abs_lt] at hsN
      rw [(hasDerivAt_comp_exp hc2Lim (hIcc_2r₀ ⟨by linarith, by linarith⟩)).deriv,
        Real.exp_log (lt_trans (half_pos ha₀_pos) haN)]; ring
    have hdiff_zero : Tendsto (fun N : ℕ ↦
        ((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
          deriv (fun w ↦ fseq N (Real.exp w)) (Real.log (a_seq N))) atTop (𝓝 0) := by
      refine (hnum_lim.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    let D_N : ℕ → ℝ := fun N ↦ Real.sqrt (N : ℝ) *
      (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
        deriv (fun w ↦ fseq N (Real.exp w)) (Real.log (a_seq N)))
    let T_fn : ℕ → ℝ := fun N ↦
      2 * Real.exp (-(N : ℝ) * (γ_lo / 2) * r₀ ^ 2) / ((N : ℝ) * γ_lo * r₀)
    let Q_lo : ℕ → ℝ := fun N ↦
      (Real.sqrt Real.pi / (2 * Real.sqrt (γ_hi / 2)) *
        (TauCeti.Real.erfc (Real.sqrt (γ_hi / 2) * max (D_N N / γ_lo) (D_N N / γ_hi)) -
          TauCeti.Real.erfc (Real.sqrt ((N : ℝ) * γ_hi / 2) * r₀))) /
      (Real.sqrt Real.pi / Real.sqrt (γ_lo / 2) + Real.sqrt (N : ℝ) * T_fn N)
    let Q_hi : ℕ → ℝ := fun N ↦
      (Real.sqrt Real.pi / (2 * Real.sqrt (γ_lo / 2)) *
        TauCeti.Real.erfc (Real.sqrt (γ_lo / 2) * min (D_N N / γ_lo) (D_N N / γ_hi)) +
          Real.sqrt (N : ℝ) * T_fn N) /
      (Real.sqrt Real.pi / Real.sqrt (γ_hi / 2) *
        (1 - TauCeti.Real.erfc (Real.sqrt ((N : ℝ) * γ_hi / 2) * r₀)))
    have hsqrtT_zero : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * T_fn N) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N ↦ by dsimp [T_fn]; positivity) ?_
        (tendsto_exp_neg_natCast_mul (by positivity : 0 < (γ_lo / 2) * r₀ ^ 2) (2 / (γ_lo * r₀)))
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2)).trans_eq
          (Real.sqrt_sq (by linarith))
      dsimp [T_fn]
      rw [show -(N : ℝ) * (γ_lo / 2) * r₀ ^ 2 = -((γ_lo / 2) * r₀ ^ 2 * (N : ℝ)) by ring,
        show Real.sqrt (N : ℝ) * (2 * Real.exp (-((γ_lo / 2) * r₀ ^ 2 * (N : ℝ))) /
          ((N : ℝ) * γ_lo * r₀)) = (Real.sqrt (N : ℝ) / (N : ℝ)) *
          (2 / (γ_lo * r₀) * Real.exp (-((γ_lo / 2) * r₀ ^ 2 * (N : ℝ)))) by
            have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
            field_simp [hNpos.ne', hγ_lo_pos.ne', hr₀_pos.ne']]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr hsq)
    have herfc_r₀_zero : Tendsto
        (fun N : ℕ ↦ TauCeti.Real.erfc (Real.sqrt ((N : ℝ) * γ_hi / 2) * r₀)) atTop (𝓝 0) :=
      TauCeti.Real.tendsto_erfc_atTop.comp
        (((Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
          (by positivity : 0 < γ_hi / 2))).atTop_mul_const hr₀_pos).congr fun N ↦ by
            dsimp only [Function.comp_apply]; rw [mul_div_assoc])
    refine ⟨Q_lo, Q_hi, ?_, ?_, ?_⟩
    · have hnum : Tendsto (fun N : ℕ ↦ Real.sqrt Real.pi / (2 * Real.sqrt (γ_hi / 2)) *
          (TauCeti.Real.erfc (Real.sqrt (γ_hi / 2) * max (D_N N / γ_lo) (D_N N / γ_hi)) -
            TauCeti.Real.erfc (Real.sqrt ((N : ℝ) * γ_hi / 2) * r₀))) atTop
          (𝓝 (Real.sqrt Real.pi / (2 * Real.sqrt (γ_hi / 2)) *
            (TauCeti.Real.erfc (Real.sqrt (γ_hi / 2) * u_hi δ_γ) - 0))) :=
        ((TauCeti.Real.continuous_erfc.continuousAt.tendsto.comp
          (((hnum_lim.div_const γ_lo).max (hnum_lim.div_const γ_hi)).const_mul _)).sub
          herfc_r₀_zero).const_mul _
      refine (hnum.div (tendsto_const_nhds.add hsqrtT_zero)
        (by rw [add_zero]; positivity)).trans_eq ?_
      congr 1; simp only [sub_zero, add_zero, G_lo, γ_lo, γ_hi]
      rw [Real.sqrt_div (by linarith), Real.sqrt_div (by linarith), Real.sqrt_div (by linarith)]
      have h2 := Real.sqrt_pos.mpr two_pos; have hpi := Real.sqrt_pos.mpr Real.pi_pos
      have hlo := Real.sqrt_pos.mpr hγ_lo_pos; have hhi := Real.sqrt_pos.mpr hγ_hi_pos
      field_simp [h2.ne', hpi.ne', hlo.ne', hhi.ne']
    · have hnum : Tendsto (fun N : ℕ ↦ Real.sqrt Real.pi / (2 * Real.sqrt (γ_lo / 2)) *
          TauCeti.Real.erfc (Real.sqrt (γ_lo / 2) * min (D_N N / γ_lo) (D_N N / γ_hi)) +
          Real.sqrt (N : ℝ) * T_fn N) atTop
          (𝓝 (Real.sqrt Real.pi / (2 * Real.sqrt (γ_lo / 2)) *
            TauCeti.Real.erfc (Real.sqrt (γ_lo / 2) * u_lo δ_γ) + 0)) :=
        ((TauCeti.Real.continuous_erfc.continuousAt.tendsto.comp
          (((hnum_lim.div_const γ_lo).min
            (hnum_lim.div_const γ_hi)).const_mul _)).const_mul _).add hsqrtT_zero
      refine (hnum.div ((tendsto_const_nhds.sub herfc_r₀_zero).const_mul _)
        (by rw [sub_zero, mul_one]; positivity)).trans_eq ?_
      congr 1; simp only [sub_zero, add_zero, mul_one, G_hi, γ_lo, γ_hi]
      rw [Real.sqrt_div (by linarith), Real.sqrt_div (by linarith), Real.sqrt_div (by linarith)]
      have h2 := Real.sqrt_pos.mpr two_pos; have hpi := Real.sqrt_pos.mpr Real.pi_pos
      have hlo := Real.sqrt_pos.mpr hγ_lo_pos; have hhi := Real.sqrt_pos.mpr hγ_hi_pos
      field_simp [h2.ne', hpi.ne', hlo.ne', hhi.ne']
    · filter_upwards [eventually_ge_atTop 1, hev_d2,
        ha_lim.eventually (eventually_gt_nhds (half_lt_self ha₀_pos)),
        hs_lim.eventually (Metric.ball_mem_nhds s₀ (half_pos hr₀_pos)),
        hdiff_zero.eventually (Metric.ball_mem_nhds 0 (mul_pos hγ_lo_pos (half_pos hr₀_pos)))]
        with N hN hd2 haN_pos hsN hdiffN
      have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have haN : 0 < a_seq N := lt_trans (half_pos ha₀_pos) haN_pos
      let sN := Real.log (a_seq N)
      rw [Real.dist_eq, abs_lt] at hsN
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hdiffN
      let ΦN : ℝ → ℝ := fun w ↦ fseq N (Real.exp w)
      have hsub_half : Icc (sN - r₀ / 2) (sN + r₀ / 2) ⊆ Icc (s₀ - 2 * r₀) (s₀ + 2 * r₀) :=
        fun _ hv ↦ ⟨by linarith only [hv.1, hsN.1, hr₀_pos],
          by linarith only [hv.2, hsN.2, hr₀_pos]⟩
      have hsN_lo : sN - r₀ / 2 ∈ Icc (sN - r₀ / 2) (sN + r₀ / 2) :=
        ⟨le_rfl, by linarith only [hr₀_pos]⟩
      have hsN_mid : sN ∈ Icc (sN - r₀ / 2) (sN + r₀ / 2) :=
        ⟨by linarith only [hr₀_pos], by linarith only [hr₀_pos]⟩
      have hsN_hi : sN + r₀ / 2 ∈ Icc (sN - r₀ / 2) (sN + r₀ / 2) :=
        ⟨by linarith only [hr₀_pos], le_rfl⟩
      have hd_b1 := (deriv_logProfile_bounds (hc2N N hN) hIcc_2r₀ hd2
        (hsub_half hsN_lo) (hsub_half hsN_mid) (by linarith only [hr₀_pos])).1
      have hd_b2 := (deriv_logProfile_bounds (hc2N N hN) hIcc_2r₀ hd2
        (hsub_half hsN_mid) (hsub_half hsN_hi) (by linarith only [hr₀_pos])).1
      rw [show sN - (sN - r₀ / 2) = r₀ / 2 by ring] at hd_b1
      rw [show sN + r₀ / 2 - sN = r₀ / 2 by ring] at hd_b2
      obtain ⟨s_star, hs_star_mem, hcrit⟩ := intermediate_value_Icc (by linarith only [hr₀_pos])
        (fun _ hv ↦ (hasDerivAt_deriv_comp_exp (hc2N N hN)
          (hIcc_2r₀ (hsub_half hv))).continuousAt.continuousWithinAt)
        (⟨by change deriv ΦN (sN - r₀ / 2) ≤ _; linarith only [hd_b1, hdiffN.1],
          by change _ ≤ deriv ΦN (sN + r₀ / 2); linarith only [hd_b2, hdiffN.2]⟩ :
          ((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) ∈ Icc _ _)
      have hIcc_star : Icc (s_star - r₀) (s_star + r₀) ⊆ Icc (s₀ - 2 * r₀) (s₀ + 2 * r₀) :=
        fun _ hv ↦ ⟨by linarith only [hv.1, hs_star_mem.1, hsN.1],
          by linarith only [hv.2, hs_star_mem.2, hsN.2]⟩
      have hsb := saddlePoint_ratio_bounds hN (hcoe N hN) (htop N hN) (hc2N N hN) (hlapN N hN)
        (m_seq N) (h_suit.hasFiniteMoments hN (m_seq N + 1)) haN hr₀_pos hγ_lo_pos
        (by dsimp only [γ_lo, γ_hi]; linarith only [hδγ_pos])
        (hcrit : deriv (fun v ↦ fseq N (Real.exp v)) s_star = _) (hIcc_star.trans hIcc_2r₀)
        (abs_lt.mpr ⟨by linarith only [hs_star_mem.2, hr₀_pos],
          by linarith only [hs_star_mem.1, hr₀_pos]⟩)
        fun v hv ↦ hd2 v (hIcc_star hv)
      have hdiff_bounds : min (D_N N / γ_lo) (D_N N / γ_hi) ≤ Real.sqrt (N : ℝ) * (s_star - sN) ∧
          Real.sqrt (N : ℝ) * (s_star - sN) ≤ max (D_N N / γ_lo) (D_N N / γ_hi) := by
        rcases le_total sN s_star with hle | hle
        · have hb := deriv_logProfile_bounds (hc2N N hN) hIcc_2r₀ hd2
            (hsub_half hsN_mid) (hsub_half hs_star_mem) hle
          rw [hcrit] at hb
          have h1 : γ_lo * (Real.sqrt (N : ℝ) * (s_star - sN)) ≤ D_N N := by
            dsimp only [D_N]
            exact (by ring : γ_lo * (Real.sqrt (N : ℝ) * (s_star - sN)) =
              Real.sqrt (N : ℝ) * (γ_lo * (s_star - sN))).trans_le
              (mul_le_mul_of_nonneg_left hb.1 (Real.sqrt_nonneg _))
          have h2 : D_N N ≤ γ_hi * (Real.sqrt (N : ℝ) * (s_star - sN)) := by
            dsimp only [D_N]
            exact (mul_le_mul_of_nonneg_left hb.2 (Real.sqrt_nonneg _)).trans_eq (by ring)
          exact ⟨(min_le_right _ _).trans ((div_le_iff₀ hγ_hi_pos).mpr (by linarith only [h2])),
            ((le_div_iff₀ hγ_lo_pos).mpr (by linarith only [h1])).trans (le_max_left _ _)⟩
        · have hb := deriv_logProfile_bounds (hc2N N hN) hIcc_2r₀ hd2
            (hsub_half hs_star_mem) (hsub_half hsN_mid) hle
          rw [hcrit] at hb
          have h1 : γ_hi * (Real.sqrt (N : ℝ) * (s_star - sN)) ≤ D_N N := by
            dsimp only [D_N]
            have hm := mul_le_mul_of_nonneg_left hb.2 (Real.sqrt_nonneg (N : ℝ))
            have hrel : Real.sqrt (N : ℝ) * (γ_hi * (sN - s_star)) =
                -(γ_hi * (Real.sqrt (N : ℝ) * (s_star - sN))) := by ring
            have hrel2 : Real.sqrt (N : ℝ) * (deriv (fun w ↦ fseq N (Real.exp w)) sN -
                ((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ)) =
                -(Real.sqrt (N : ℝ) * (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
                  deriv (fun w ↦ fseq N (Real.exp w)) sN)) := by ring
            linarith only [hm, hrel, hrel2]
          have h2 : D_N N ≤ γ_lo * (Real.sqrt (N : ℝ) * (s_star - sN)) := by
            dsimp only [D_N]
            have hm := mul_le_mul_of_nonneg_left hb.1 (Real.sqrt_nonneg (N : ℝ))
            have hrel : Real.sqrt (N : ℝ) * (γ_lo * (sN - s_star)) =
                -(γ_lo * (Real.sqrt (N : ℝ) * (s_star - sN))) := by ring
            have hrel2 : Real.sqrt (N : ℝ) * (deriv (fun w ↦ fseq N (Real.exp w)) sN -
                ((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ)) =
                -(Real.sqrt (N : ℝ) * (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
                  deriv (fun w ↦ fseq N (Real.exp w)) sN)) := by ring
            linarith only [hm, hrel, hrel2]
          exact ⟨(min_le_left _ _).trans ((div_le_iff₀ hγ_lo_pos).mpr (by linarith only [h2])),
            ((le_div_iff₀ hγ_hi_pos).mpr (by linarith only [h1])).trans (le_max_right _ _)⟩
      have hsq_lo :
          Real.sqrt ((N : ℝ) * γ_lo / 2) = Real.sqrt (N : ℝ) * Real.sqrt (γ_lo / 2) := by
        rw [mul_div_assoc, Real.sqrt_mul hNR_pos.le]
      have hsq_hi :
          Real.sqrt ((N : ℝ) * γ_hi / 2) = Real.sqrt (N : ℝ) * Real.sqrt (γ_hi / 2) := by
        rw [mul_div_assoc, Real.sqrt_mul hNR_pos.le]
      have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
      have hcancel (c x : ℝ) :
          Real.sqrt (N : ℝ) * (Real.sqrt Real.pi / (2 * (Real.sqrt (N : ℝ) * c)) * x) =
            Real.sqrt Real.pi / (2 * c) * x := by
        field_simp [hsqrtN_ne]
      have herfc_r₀_lt1 : TauCeti.Real.erfc (Real.sqrt ((N : ℝ) * γ_hi / 2) * r₀) < 1 := by
        rw [← TauCeti.Real.erfc_zero]; exact TauCeti.Real.strictAnti_erfc (by positivity)
      constructor
      · refine le_trans ?_ hsb.1
        rw [← mul_div_mul_left _ _ hsqrtN_ne,
          show Real.sqrt (N : ℝ) * (Real.sqrt Real.pi / Real.sqrt ((N : ℝ) * γ_lo / 2) + T_fn N) =
            Real.sqrt Real.pi / Real.sqrt (γ_lo / 2) + Real.sqrt (N : ℝ) * T_fn N by
            rw [hsq_lo, mul_add]; congr 1; field_simp [hsqrtN_ne]]
        refine div_le_div_of_nonneg_right ?_ (by dsimp [T_fn]; positivity)
        rw [hsq_hi, hcancel]
        refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (by positivity)
        rw [show Real.sqrt (N : ℝ) * Real.sqrt (γ_hi / 2) * (s_star - sN) =
          Real.sqrt (γ_hi / 2) * (Real.sqrt (N : ℝ) * (s_star - sN)) by ring]
        exact TauCeti.Real.strictAnti_erfc.antitone
          (mul_le_mul_of_nonneg_left hdiff_bounds.2 (Real.sqrt_nonneg _))
      · refine le_trans hsb.2 ?_
        dsimp only [Q_hi]
        rw [← mul_div_mul_left _ _ hsqrtN_ne,
          show Real.sqrt (N : ℝ) * (Real.sqrt Real.pi / Real.sqrt ((N : ℝ) * γ_hi / 2) *
            (1 - TauCeti.Real.erfc (Real.sqrt ((N : ℝ) * γ_hi / 2) * r₀))) =
            Real.sqrt Real.pi / Real.sqrt (γ_hi / 2) *
            (1 - TauCeti.Real.erfc (Real.sqrt ((N : ℝ) * γ_hi / 2) * r₀)) by
            rw [hsq_hi]; field_simp [hsqrtN_ne]]
        refine div_le_div_of_nonneg_right ?_
          (mul_nonneg (by positivity) (by linarith only [herfc_r₀_lt1]))
        rw [hsq_lo, mul_add, hcancel]
        refine add_le_add_left ?_ (Real.sqrt (N : ℝ) * T_fn N)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show Real.sqrt (N : ℝ) * Real.sqrt (γ_lo / 2) * (s_star - sN) =
          Real.sqrt (γ_lo / 2) * (Real.sqrt (N : ℝ) * (s_star - sN)) by ring]
        exact TauCeti.Real.strictAnti_erfc.antitone
          (mul_le_mul_of_nonneg_left hdiff_bounds.1 (Real.sqrt_nonneg _))
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
      (hcont_Glo.eventually (eventually_gt_nhds (by rwa [hGlo_0])))
    let δ_γ := min (ε / 2) (γ₀ / 4)
    have hδ_pos : 0 < δ_γ := lt_min (half_pos hε_pos) (by positivity)
    have hb_lt : b < G_lo δ_γ := hε (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos))
    obtain ⟨Q_lo, _, hQlo, _, hev⟩ := hbox δ_γ hδ_pos ((min_le_right _ _).trans_lt (by linarith))
    filter_upwards [hev, hQlo.eventually (eventually_gt_nhds hb_lt)] with N hN hQ
    exact hQ.trans_le hN.1
  · intro b hb
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
      (hcont_Ghi.eventually (eventually_lt_nhds (by rwa [hGhi_0])))
    let δ_γ := min (ε / 2) (γ₀ / 4)
    have hδ_pos : 0 < δ_γ := lt_min (half_pos hε_pos) (by positivity)
    have h_lt_b : G_hi δ_γ < b := hε (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos))
    obtain ⟨_, Q_hi, _, hQhi, hev⟩ := hbox δ_γ hδ_pos ((min_le_right _ _).trans_lt (by linarith))
    filter_upwards [hev, hQhi.eventually (eventually_lt_nhds h_lt_b)] with N hN hQ
    exact hN.2.trans_lt hQ

private def stepGridFn (d N : ℕ) (c : ℝ) (f : ℕ → ℝ) (u : ℝ) : ℝ :=
  let β : ℝ := 2 * (d : ℝ)
  let h_step : ℝ := β / Real.sqrt (N : ℝ)
  ∑ j ∈ Finset.range N,
    (Ico (Real.sqrt (N : ℝ) * (β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c))
      (Real.sqrt (N : ℝ) * (β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c) + h_step)).indicator
      (fun _ ↦ f j) u

private lemma stepGridFn_props {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (c : ℝ) (f : ℕ → ℝ) :
    let β : ℝ := 2 * (d : ℝ); let h_step : ℝ := β / Real.sqrt (N : ℝ)
    let x (j : ℕ) : ℝ := Real.sqrt (N : ℝ) * (β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c)
    (∫ u : ℝ, stepGridFn d N c f u = h_step * ∑ j ∈ Finset.range N, f j) ∧
    (∀ j < N, ∀ u ∈ Ico (x j) (x j + h_step), stepGridFn d N c f u = f j) ∧
    (∀ u : ℝ, (∀ j < N, u ∉ Ico (x j) (x j + h_step)) → stepGridFn d N c f u = 0) := by
  intro β h_step x
  have hβ_pos : 0 < β := by positivity
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
  have hh_pos : 0 < h_step := div_pos hβ_pos hsq_pos
  have hx_step (j : ℕ) : x (j + 1) = x j + h_step := by
    dsimp [x, h_step]; push_cast
    have hsq_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR_pos.le
    field_simp [hNR_pos.ne', hsq_pos.ne']; nlinarith
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun j ↦ by rw [hx_step]; linarith
  have hdisj : ∀ i j : ℕ, i ≠ j →
      Disjoint (Ico (x i) (x i + h_step)) (Ico (x j) (x j + h_step)) := by
    intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := hx_mono.monotone (Nat.succ_le_of_lt hlt)
        rw [hx_step] at this; linarith [h1.2, h2.1]
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := hx_mono.monotone (Nat.succ_le_of_lt hgt)
        rw [hx_step] at this; linarith [h2.2, h1.1]
  refine ⟨?_, fun j hj u hu ↦ ?_, fun u hnot ↦ ?_⟩
  · dsimp [stepGridFn]
    have hrec : ∀ n : ℕ,
        (Integrable fun u : ℝ ↦ ∑ j ∈ Finset.range n,
          (Ico (x j) (x j + h_step)).indicator (fun _ ↦ f j) u) ∧
        (∫ u : ℝ, ∑ j ∈ Finset.range n,
          (Ico (x j) (x j + h_step)).indicator (fun _ ↦ f j) u) =
          h_step * ∑ j ∈ Finset.range n, f j := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hi : Integrable fun u : ℝ ↦
            (Ico (x n) (x n + h_step)).indicator (fun _ ↦ f n) u :=
          (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Ico
        simp_rw [Finset.sum_range_succ]
        refine ⟨ih.1.add hi, ?_⟩
        rw [integral_add ih.1 hi, ih.2, integral_indicator measurableSet_Ico, setIntegral_const,
          Real.volume_real_Ico, show x n + h_step - x n = h_step by ring,
          max_eq_left hh_pos.le, smul_eq_mul, mul_add]
    exact (hrec N).2
  · dsimp [stepGridFn]
    rw [Finset.sum_eq_single j]
    · exact indicator_of_mem hu _
    · intro k _ hne; exact indicator_of_notMem (Set.disjoint_left.mp (hdisj j k hne.symm) hu) _
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · dsimp [stepGridFn]
    exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hnot j (Finset.mem_range.mp hj)) _

private lemma stepGridFn_norm_le_gaussian {d N : ℕ} (hd : 1 ≤ d) (hN1 : 1 ≤ N)
    {R_max : EReal} {g : ℝ → EReal} {f : ℝ → ℝ}
    (hcoe : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, g r = (f r : EReal))
    (htop : ∀ r : ℝ, 0 < r → R_max ≤ (r : EReal) → g r = ⊤)
    (hf : ContDiffOn ℝ 2 f {r : ℝ | 0 < r ∧ (r : EReal) < R_max})
    (hlap : ∀ r ∈ {r : ℝ | 0 < r ∧ (r : EReal) < R_max}, 0 < radialLaplacian f r)
    (hmom_all : ∀ M : ℕ, HasFiniteMoments N M g)
    {s₀ δ K a c : ℝ} (hδ_pos : 0 < δ) (hK_pos : 0 < K) (haN : 0 < a)
    (hsN : |Real.log a - s₀| < δ / 2)
    (hIcc_U : Icc (s₀ - 2 * δ) (s₀ + 2 * δ) ⊆ logDomain R_max)
    (hNK : ∀ u ∈ Icc (s₀ - 2 * δ) (s₀ + 2 * δ), deriv (deriv fun v ↦ f (Real.exp v)) u ≤ 2 * K)
    (hd1 : |Real.sqrt (N : ℝ) * (deriv (fun v ↦ f (Real.exp v)) (Real.log a) - c)| < 1)
    (hcN : |c| ≤ 2 * (2 * (d : ℝ)))
    (hstep1 : 2 * (d : ℝ) / Real.sqrt (N : ℝ) ≤ 1) (u : ℝ) :
    let β : ℝ := 2 * (d : ℝ)
    let κ : ℝ := min (3 / (128 * K)) (3 * δ / (64 * (4 * β + 1)))
    let B₀ : ℝ := max (Real.exp 1) (Real.exp (κ * 4 ^ 2))
    ‖stepGridFn d N c
        (fun j ↦ lowerTruncMoment N g (d * j + (d - 1)) a *
          upperTruncMoment N g (d * j + (d - 1)) a / planarMoment N g (d * j + (d - 1)) ^ 2) u‖ ≤
      B₀ * Real.exp (-(κ * u ^ 2)) := by
  intro β κ B₀
  have hβ_pos : 0 < β := by positivity
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
  have hmj_eq (j : ℕ) : ((2 * (d * j + (d - 1)) + 2 : ℕ) : ℝ) = β * ((j + 1 : ℕ) : ℝ) := by
    have hnat : 2 * (d * j + (d - 1)) + 2 = 2 * d * (j + 1) := by
      have : 2 * (d - 1) + 2 = 2 * d := by omega
      linarith
    rw [hnat]; push_cast [β]; ring
  let x_pt (j : ℕ) : ℝ := Real.sqrt (N : ℝ) * (β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c)
  let h_step : ℝ := β / Real.sqrt (N : ℝ)
  let term (j : ℕ) : ℝ :=
    lowerTruncMoment N g (d * j + (d - 1)) a *
      upperTruncMoment N g (d * j + (d - 1)) a / planarMoment N g (d * j + (d - 1)) ^ 2
  have hprops := stepGridFn_props hd hN1 c term
  by_cases hex : ∃ j < N, u ∈ Ico (x_pt j) (x_pt j + h_step)
  · obtain ⟨j, hjN, hju⟩ := hex
    rw [show stepGridFn d N c term u = term j from hprops.2.1 j hjN u hju]
    let m := d * j + (d - 1); have hmom := hmom_all (m + 1)
    have hint_m := ((hasFiniteMoments_iff N (m + 1) g).mp hmom).2 m (Nat.lt_succ_self m) |>.1
    have hpm_pos := hmom.planarMoment_pos (Nat.lt_succ_self m)
    have hp_le1 : lowerTruncMoment N g m a / planarMoment N g m ≤ 1 := by
      rw [div_le_one hpm_pos, planarMoment_eq_lowerTruncMoment_add_upperTruncMoment haN.le hint_m]
      linarith [upperTruncMoment_nonneg N g m a]
    have hq_le1 : upperTruncMoment N g m a / planarMoment N g m ≤ 1 := by
      rw [div_le_one hpm_pos, planarMoment_eq_lowerTruncMoment_add_upperTruncMoment haN.le hint_m]
      linarith [lowerTruncMoment_nonneg N g m a]
    have hterm_eq : term j =
        (lowerTruncMoment N g m a / planarMoment N g m) *
          (upperTruncMoment N g m a / planarMoment N g m) := by
      dsimp [term, m]; ring
    rw [Real.norm_of_nonneg (by dsimp [term]; exact div_nonneg (mul_nonneg
      (lowerTruncMoment_nonneg _ _ _ _) (upperTruncMoment_nonneg _ _ _ _)) (sq_nonneg _))]
    rcases le_or_gt |u| 4 with hu4 | hu4
    · have hsq4 : u ^ 2 ≤ 4 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu4 2
      have ht1 : term j ≤ 1 := by
        rw [hterm_eq]
        exact (mul_le_mul hp_le1 hq_le1
          (div_nonneg (upperTruncMoment_nonneg _ _ _ _) hpm_pos.le) zero_le_one).trans_eq
          (one_mul 1)
      exact ht1.trans (((Real.one_le_exp (by nlinarith : 0 ≤ κ * 4 ^ 2 + -(κ * u ^ 2))).trans_eq
        (Real.exp_add _ _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    · let sN := Real.log a
      have hIcc_sN : Icc (sN - δ) (sN + δ) ⊆ Icc (s₀ - 2 * δ) (s₀ + 2 * δ) := fun _ hv ↦ by
        have := abs_lt.mp hsN; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      let η : ℝ := |u| / (2 * Real.sqrt (N : ℝ)); have hη_pos : 0 < η := by positivity
      have hx_le_all : |x_pt j| ≤ 3 * β * Real.sqrt (N : ℝ) := by
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
        have hfrac : 0 ≤ β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∧
            β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ β :=
          ⟨by positivity, (div_le_iff₀ hNR_pos).mpr (mul_le_mul_of_nonneg_left hj1 hβ_pos.le)⟩
        have habs_diff : |β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c| ≤ 3 * β := by
          rw [abs_le]; have := abs_le.mp hcN; exact ⟨by linarith, by linarith⟩
        dsimp [x_pt]; rw [abs_mul, abs_of_pos hsq_pos]; nlinarith
      have hu_le_all : |u| ≤ (4 * β + 1) * Real.sqrt (N : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN1)
        have hdx : |x_pt j - u| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hju.2, hstep1], by linarith [hju.1]⟩
        have htri : |u| ≤ |x_pt j| + |x_pt j - u| :=
          calc |u| = |x_pt j + (u - x_pt j)| := by ring_nf
            _ ≤ |x_pt j| + |u - x_pt j| := abs_add_le _ _
            _ = |x_pt j| + |x_pt j - u| := by rw [abs_sub_comm]
        nlinarith
      have h_exp_le : κ * u ^ 2 ≤ (3 / 8) * (N : ℝ) * η * min δ (η / (4 * K)) := by
        have hNη : (3 / 8) * (N : ℝ) * η = (3 / 16) * (|u| * Real.sqrt (N : ℝ)) := by
          have hsq_N := Real.mul_self_sqrt hNR_pos.le
          dsimp [η]; field_simp [hsq_pos.ne']; nlinarith
        rw [hNη]; have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
        rcases le_total δ (η / (4 * K)) with hmin | hmin
        · rw [min_eq_left hmin]
          have h1 : κ * u ^ 2 ≤ (3 * δ / (64 * (4 * β + 1))) *
              (|u| * ((4 * β + 1) * Real.sqrt (N : ℝ))) := by
            rw [← hu2, sq]; exact mul_le_mul (min_le_right _ _)
              (mul_le_mul_of_nonneg_left hu_le_all (abs_nonneg u))
              (by positivity) (by positivity)
          have h2 : (3 * δ / (64 * (4 * β + 1))) * (|u| * ((4 * β + 1) * Real.sqrt (N : ℝ))) =
              (3 / 64) * (|u| * Real.sqrt (N : ℝ) * δ) := by
            field_simp [(by positivity : (4 * β + 1) ≠ 0)]
          have hnn : 0 ≤ |u| * Real.sqrt (N : ℝ) * δ := by positivity
          linarith
        · rw [min_eq_right hmin]
          have hval : (3 / 16) * (|u| * Real.sqrt (N : ℝ)) * (η / (4 * K)) =
              (3 / (128 * K)) * u ^ 2 := by
            dsimp [η]; rw [← hu2]; field_simp [hsq_pos.ne', hK_pos.ne']; ring
          rw [hval]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg u)
      have htail := tailRatio_le_exp hN1 hcoe htop hf hlap
        m hmom haN hδ_pos hK_pos hη_pos (hIcc_sN.trans hIcc_U) fun v hv ↦ hNK v (hIcc_sN hv)
      have hd1_abs : |deriv (fun v ↦ f (Real.exp v)) sN - c| < 1 / Real.sqrt (N : ℝ) := by
        rw [lt_div_iff₀ hsq_pos, mul_comm, ← abs_of_pos hsq_pos, ← abs_mul]; exact hd1
      have h_m_eq : ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) - c = x_pt j / Real.sqrt (N : ℝ) := by
        dsimp [x_pt, m]; rw [hmj_eq j, mul_div_cancel_left₀ _ hsq_pos.ne']
      have htail_use : term j ≤
          Real.exp 1 * Real.exp (-(3 / 8) * (N : ℝ) * η * min δ (η / (4 * K))) := by
        rcases le_or_gt 0 u with hu_pos | hu_neg
        · have hα_ge : deriv (fun v ↦ f (Real.exp v)) sN + η ≤
              ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) := by
            have h1 := div_le_div_of_nonneg_right
              (by linarith [hju.2, hstep1] : u - 1 ≤ x_pt j) hsq_pos.le
            have h2 : 1 / Real.sqrt (N : ℝ) + η ≤ (u - 1) / Real.sqrt (N : ℝ) := by
              dsimp [η]; rw [abs_of_nonneg hu_pos]; field_simp [hsq_pos.ne']
              linarith [hu4, abs_of_nonneg hu_pos]
            linarith [(abs_lt.mp hd1_abs).2]
          rw [hterm_eq]; exact (mul_le_of_le_one_right
            (div_nonneg (lowerTruncMoment_nonneg _ _ _ _) hpm_pos.le) hq_le1).trans
            (htail.2 hα_ge)
        · have hα_le : ((2 * m + 2 : ℕ) : ℝ) / (N : ℝ) ≤
              deriv (fun v ↦ f (Real.exp v)) sN - η := by
            have h1 := div_le_div_of_nonneg_right hju.1 hsq_pos.le
            have h2 : u / Real.sqrt (N : ℝ) ≤ -(1 / Real.sqrt (N : ℝ)) - η := by
              dsimp [η]; rw [abs_of_neg hu_neg]; field_simp [hsq_pos.ne']
              linarith [hu4, abs_of_neg hu_neg]
            linarith [(abs_lt.mp hd1_abs).1]
          rw [hterm_eq]; exact (mul_le_of_le_one_left
            (div_nonneg (upperTruncMoment_nonneg _ _ _ _) hpm_pos.le) hp_le1).trans
            (htail.1 hα_le)
      exact htail_use.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le hB₀_pos.le)
  · rw [show stepGridFn d N c term u = 0 from hprops.2.2 u (fun j hj hmem ↦ hex ⟨j, hj, hmem⟩),
      norm_zero]
    positivity

private lemma tendsto_momentVarianceSum_master {d : ℕ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (hd : 1 ≤ d) (h : IsSuitablePotential (2 * (d : ℝ)) gseq gLim)
    {a₀ : ℝ} (ha₀ : a₀ ∈ Ioc 0 1) {a_seq : ℕ → ℝ} (ha_lim : Tendsto a_seq atTop (𝓝 a₀))
    {M_lim : EReal}
    (hM_lim : Tendsto (fun N : ℕ ↦
      ((Real.sqrt (N : ℝ) * (2 * (d : ℝ) - a_seq N * deriv gLim (a_seq N)) : ℝ) : EReal))
      atTop (𝓝 M_lim))
    (hM_gt_bot : ⊥ < M_lim) :
    let β : ℝ := 2 * (d : ℝ)
    let σ : ℝ := 2 * a₀ * Real.sqrt (2 * radialLaplacian gLim a₀)
    Tendsto (fun N : ℕ ↦ β / Real.sqrt (N : ℝ) * momentVarianceSum d N (gseq N) (a_seq N))
      atTop (𝓝 (∫ u in {u : ℝ | (u : EReal) < M_lim},
        TauCeti.Real.erfc (u / σ) * TauCeti.Real.erfc (-(u / σ)) / 4)) := by
  intro β σ; have ha₀_pos : 0 < a₀ := ha₀.1
  have hβ_pos : 0 < β := by positivity
  have hlap_pos : 0 < radialLaplacian gLim a₀ := h.radialLaplacian_pos ha₀
  have hσ_pos : 0 < σ := by positivity
  have h_suit := h
  obtain ⟨R_max, fseq, hR, _, hcoe, htop, _, _, ⟨hc2Lim, hc2N⟩, _, hlapN, _, hunif⟩ :=
    (isSuitablePotential_iff _ _ _).mp h
  obtain ⟨S_max, hS_pos, hIic_U⟩ := exists_radius_delta hR
  let s₀ := Real.log a₀; let δ : ℝ := S_max / 2; have hδ_pos : 0 < δ := half_pos hS_pos
  have hs₀_le : s₀ ≤ 0 := Real.log_nonpos ha₀_pos.le ha₀.2
  have hs_lim : Tendsto (fun N ↦ Real.log (a_seq N)) atTop (𝓝 s₀) :=
    (Real.continuousAt_log ha₀_pos.ne').tendsto.comp ha_lim
  have hIcc_U : Icc (s₀ - 2 * δ) (s₀ + 2 * δ) ⊆ logDomain R_max := fun _ hs ↦
    hIic_U (mem_Iic.mpr (by dsimp [δ] at hs; linarith [hs.2, hs₀_le]))
  have hunif_log := tendstoUniformlyOn_logProfile hc2Lim hc2N hunif
    (by linarith : s₀ - 2 * δ ≤ s₀ + 2 * δ) (hIcc_U ⟨by linarith, le_rfl⟩)
  obtain ⟨u_max, _, hmax_d2⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : s₀ - 2 * δ ≤ s₀ + 2 * δ))
    ((continuousOn_deriv2_comp_exp hc2Lim).mono hIcc_U)
  let K : ℝ := max 1 (deriv (deriv fun v ↦ gLim (Real.exp v)) u_max + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev_K : ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (s₀ - 2 * δ) (s₀ + 2 * δ),
      deriv (deriv fun v ↦ fseq N (Real.exp v)) u ≤ 2 * K := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_log.2) 1 zero_lt_one] with N hN u hu
    have hd2 := hN u hu; rw [Real.dist_eq] at hd2
    have hK_ge : deriv (deriv fun v ↦ gLim (Real.exp v)) u_max + 1 ≤ K := le_max_right _ _
    have hu_le : deriv (deriv fun v ↦ gLim (Real.exp v)) u ≤
        deriv (deriv fun v ↦ gLim (Real.exp v)) u_max := hmax_d2 hu
    linarith [abs_lt.mp hd2]
  let c_N (N : ℕ) : ℝ := a_seq N * deriv gLim (a_seq N)
  have hc_lim : Tendsto c_N atTop (𝓝 (a₀ * deriv gLim a₀)) :=
    (hasDerivAt_mul_deriv_eq_radialLaplacian
      (hc2Lim.contDiffAt ((activeDomain_open_convex R_max).1.mem_nhds
        ⟨ha₀_pos, lt_of_le_of_lt (by exact_mod_cast ha₀.2) hR⟩))
      ha₀_pos.ne').continuousAt.tendsto.comp ha_lim
  have hμ₀_pos : 0 < a₀ * deriv gLim a₀ := h_suit.mul_deriv_pos ha₀
  have hmj_eq (j : ℕ) : ((2 * (d * j + (d - 1)) + 2 : ℕ) : ℝ) = β * ((j + 1 : ℕ) : ℝ) := by
    have hnat : 2 * (d * j + (d - 1)) + 2 = 2 * d * (j + 1) := by
      have : 2 * (d - 1) + 2 = 2 * d := by omega
      linarith
    rw [hnat]; push_cast [β]; ring
  let x_pt (N j : ℕ) : ℝ := Real.sqrt (N : ℝ) * (β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c_N N)
  let h_step (N : ℕ) : ℝ := β / Real.sqrt (N : ℝ)
  let term (N j : ℕ) : ℝ :=
    lowerTruncMoment N (gseq N) (d * j + (d - 1)) (a_seq N) *
      upperTruncMoment N (gseq N) (d * j + (d - 1)) (a_seq N) /
      planarMoment N (gseq N) (d * j + (d - 1)) ^ 2
  let F_step (N : ℕ) : ℝ → ℝ := stepGridFn d N (c_N N) (term N)
  let F_lim (u : ℝ) : ℝ :=
    if (u : EReal) < M_lim then
      TauCeti.Real.erfc (u / σ) * TauCeti.Real.erfc (-(u / σ)) / 4
    else 0
  have hstep_tend : Tendsto h_step atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hev_setup : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ 0 < a_seq N ∧ |Real.log (a_seq N) - s₀| < δ / 2 ∧
      (∀ u ∈ Icc (s₀ - 2 * δ) (s₀ + 2 * δ),
        deriv (deriv fun v ↦ fseq N (Real.exp v)) u ≤ 2 * K) ∧
      |Real.sqrt (N : ℝ) *
        (deriv (fun v ↦ fseq N (Real.exp v)) (Real.log (a_seq N)) - c_N N)| < 1 ∧
      |c_N N| ≤ 2 * β ∧ h_step N ≤ 1 := by
    have hd1_tend : Tendsto (fun N : ℕ ↦
        Real.sqrt (N : ℝ) * (deriv (fun v ↦ fseq N (Real.exp v)) (Real.log (a_seq N)) - c_N N))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hunif_log.1) ε hε)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hs_lim.eventually (Metric.ball_mem_nhds s₀ hδ_pos))
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
        (ha_lim.eventually (eventually_gt_nhds (half_lt_self ha₀_pos)))
      refine ⟨max N₁ (max N₂ N₃), fun N hN ↦ ?_⟩
      have hb := hN₂ N ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hN))
      rw [Real.dist_eq, abs_lt] at hb
      have haN : 0 < a_seq N := lt_trans (half_pos ha₀_pos)
        (hN₃ N ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hN)))
      have hs_mem : Real.log (a_seq N) ∈ Icc (s₀ - 2 * δ) (s₀ + 2 * δ) :=
        ⟨by linarith, by linarith⟩
      have hc_eq : c_N N = deriv (fun v ↦ gLim (Real.exp v)) (Real.log (a_seq N)) := by
        dsimp [c_N]; rw [(hasDerivAt_comp_exp hc2Lim (hIcc_U hs_mem)).deriv, Real.exp_log haN]
      rw [hc_eq]; simpa [dist_zero_right, dist_zero_left] using
        hN₁ N ((le_max_left N₁ _).trans hN) (Real.log (a_seq N)) hs_mem
    have hc_le : a₀ * deriv gLim a₀ < 2 * β := by
      rcases eq_or_lt_of_le ha₀.2 with rfl | hlt
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, hone⟩, _⟩ :=
          (isSuitablePotential_iff _ _ _).mp h_suit
        simp [hone]; linarith
      · linarith [h_suit.mul_deriv_lt_beta ⟨ha₀_pos, hlt⟩]
    filter_upwards [eventually_ge_atTop 1,
      ha_lim.eventually (eventually_gt_nhds (half_lt_self ha₀_pos)),
      hs_lim.eventually (Metric.ball_mem_nhds s₀ (half_pos hδ_pos)), hev_K,
      hd1_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
      hc_lim.eventually (Ioo_mem_nhds hμ₀_pos hc_le),
      hstep_tend.eventually (eventually_lt_nhds zero_lt_one)] with N hN haN hsN hNK hd1 hcN hst
    exact ⟨hN, lt_trans (half_pos ha₀_pos) haN,
      by simpa [Real.dist_eq] using hsN, hNK,
      by simpa [dist_zero_right] using hd1,
      by rw [abs_of_pos hcN.1]; exact hcN.2.le, hst.le⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_setup
  let κ : ℝ := min (3 / (128 * K)) (3 * δ / (64 * (4 * β + 1)))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  let B₀ : ℝ := max (Real.exp 1) (Real.exp (κ * 4 ^ 2))
  let env (u : ℝ) : ℝ := B₀ * Real.exp (-(κ * u ^ 2))
  have henv_int : Integrable env := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq hκ_pos).const_mul B₀
  have hbound : ∀ N ≥ N₀, ∀ u : ℝ, ‖F_step N u‖ ≤ env u := fun N hN u ↦ by
    obtain ⟨hN1, haN, hsN, hNK, hd1, hcN, hstep1⟩ := hN₀ N hN
    exact stepGridFn_norm_le_gaussian hd hN1 (hcoe N hN1) (htop N hN1) (hc2N N hN1) (hlapN N hN1)
      (h_suit.hasFiniteMoments hN1) hδ_pos hK_pos haN hsN hIcc_U hNK hd1 hcN hstep1 u
  have hae_lim : ∀ᵐ u : ℝ ∂volume, Tendsto (fun N : ℕ ↦ F_step N u) atTop (𝓝 (F_lim u)) := by
    have hnull : (volume : Measure ℝ) {u : ℝ | (u : EReal) = M_lim} = 0 := by
      cases M_lim using EReal.rec with
      | bot => simp
      | coe M₀ =>
        rw [show {u : ℝ | (u : EReal) = (M₀ : EReal)} = {M₀} by ext u; simp]
        exact measure_singleton M₀
      | top => simp [EReal.coe_ne_top]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hx0_bot : Tendsto (fun N : ℕ ↦ x_pt N 0) atTop atBot := by
        have hdiff : Tendsto (fun N : ℕ ↦ β * (1 : ℝ) / (N : ℝ) - c_N N) atTop
            (𝓝 (0 - a₀ * deriv gLim a₀)) :=
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).sub hc_lim
        rw [zero_sub] at hdiff
        have htop_prod := (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_pos hμ₀_pos (by simpa using hdiff.neg)
        exact (tendsto_neg_atTop_atBot.comp htop_prod).congr fun N ↦ by dsimp [x_pt]; simp; ring
      have hev_top : ∀ᶠ N : ℕ in atTop, u < x_pt N (N - 1) := by
        filter_upwards [eventually_ge_atTop 1, hM_lim.eventually (Ioi_mem_nhds hlt)] with N hN hMN
        have hN_sub : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by rw [Nat.sub_add_cancel hN]
        have hx_last : x_pt N (N - 1) = Real.sqrt (N : ℝ) * (β - c_N N) := by
          dsimp [x_pt]; rw [hN_sub, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
        rw [hx_last]; dsimp [β, c_N] at hMN ⊢; exact_mod_cast hMN
      let k_seq (N : ℕ) : ℕ := ⌊(u - x_pt N 0) / h_step N⌋₊
      have hev_k : ∀ᶠ N : ℕ in atTop,
          k_seq N < N ∧ u ∈ Ico (x_pt N (k_seq N)) (x_pt N (k_seq N) + h_step N) := by
        filter_upwards [eventually_ge_atTop 1,
          hx0_bot.eventually (eventually_le_atBot u), hev_top] with N hN hx0 htopN
        have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR_pos
        have hh_pos : 0 < h_step N := div_pos hβ_pos hsq_pos
        have hxk_eq (j : ℕ) : x_pt N j = x_pt N 0 + (j : ℝ) * h_step N := by
          dsimp [x_pt, h_step, c_N]; push_cast
          field_simp [hNR_pos.ne', hsq_pos.ne']
          rw [Real.sq_sqrt hNR_pos.le]; ring
        have hfl : (k_seq N : ℝ) ≤ (u - x_pt N 0) / h_step N :=
          Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
        have hlt_fl : (u - x_pt N 0) / h_step N < (k_seq N : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hlo : x_pt N (k_seq N) ≤ u := by
          rw [hxk_eq]; linarith [(le_div_iff₀ hh_pos).mp hfl]
        have hhi : u < x_pt N (k_seq N) + h_step N := by
          rw [hxk_eq]; linarith [(div_lt_iff₀ hh_pos).mp hlt_fl]
        have hk_lt : k_seq N < N := by
          by_contra hk_ge
          have hmono_k : x_pt N (N - 1) ≤ x_pt N (k_seq N) := by
            rw [hxk_eq (N - 1), hxk_eq (k_seq N)]
            linarith [mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (by omega : N - 1 ≤ k_seq N)) hh_pos.le]
          linarith
        exact ⟨hk_lt, hlo, hhi⟩
      let m_seq (N : ℕ) : ℕ := d * k_seq N + (d - 1)
      have hu_seq : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) *
          (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
            a_seq N * deriv gLim (a_seq N))) atTop (𝓝 u) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using tendsto_const_nhds.sub hstep_tend :
            Tendsto (fun N ↦ u - h_step N) atTop (𝓝 u))
          tendsto_const_nhds ?_ ?_
        · filter_upwards [hev_k] with N hk
          rw [show Real.sqrt (N : ℝ) * (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
            a_seq N * deriv gLim (a_seq N)) = x_pt N (k_seq N) by
              dsimp [m_seq, x_pt, c_N]; rw [hmj_eq]]
          linarith [hk.2.2]
        · filter_upwards [hev_k] with N hk
          rw [show Real.sqrt (N : ℝ) * (((2 * m_seq N + 2 : ℕ) : ℝ) / (N : ℝ) -
            a_seq N * deriv gLim (a_seq N)) = x_pt N (k_seq N) by
              dsimp [m_seq, x_pt, c_N]; rw [hmj_eq]]
          exact hk.2.1
      have hp_lim :=
        tendsto_lowerTruncMoment_div_planarMoment_of_scaled_diff h_suit ha₀ ha_lim hu_seq
      have hprod_lim := hp_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim)
      have hval :
          TauCeti.Real.erfc (u / σ) / 2 * (1 - TauCeti.Real.erfc (u / σ) / 2) = F_lim u := by
        dsimp [F_lim]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), TauCeti.Real.erfc_neg]; ring
      rw [hval] at hprod_lim
      refine hprod_lim.congr' ?_
      filter_upwards [hev_k, eventually_ge_atTop N₀] with N hk hN
      obtain ⟨hN1, haN, _, _, _, _, _⟩ := hN₀ N hN
      have hmom := h_suit.hasFiniteMoments hN1 (m_seq N + 1)
      have hint_m := ((hasFiniteMoments_iff N (m_seq N + 1) (gseq N)).mp hmom).2 (m_seq N)
        (Nat.lt_succ_self _) |>.1
      have hpm_pos := hmom.planarMoment_pos (Nat.lt_succ_self _)
      have hup :
          1 - lowerTruncMoment N (gseq N) (m_seq N) (a_seq N) /
              planarMoment N (gseq N) (m_seq N) =
            upperTruncMoment N (gseq N) (m_seq N) (a_seq N) /
              planarMoment N (gseq N) (m_seq N) := by
        have hadd := planarMoment_eq_lowerTruncMoment_add_upperTruncMoment haN.le hint_m
        field_simp [hpm_pos.ne']; linarith
      rw [hup, show F_step N u = term N (k_seq N) from
        (stepGridFn_props hd hN1 (c_N N) (term N)).2.1 (k_seq N) hk.1 u hk.2]
      dsimp [term, m_seq]; ring
    · have hF0 : F_lim u = 0 := by
        dsimp [F_lim]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)
      rw [hF0]
      cases M_lim using EReal.rec with
      | bot => exact absurd hM_gt_bot (lt_irrefl _)
      | top => exact absurd hgt (not_lt.mpr le_top)
      | coe M₀ =>
        have hM₀_lt : M₀ < u := by exact_mod_cast hgt
        have hM_real : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * (β - c_N N)) atTop (𝓝 M₀) := by
          rw [tendsto_order]
          refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
          · filter_upwards [hM_lim.eventually (eventually_gt_nhds (EReal.coe_lt_coe_iff.mpr ha))]
              with N hN
            dsimp [β, c_N] at hN ⊢; exact EReal.coe_lt_coe_iff.mp hN
          · filter_upwards [hM_lim.eventually (eventually_lt_nhds (EReal.coe_lt_coe_iff.mpr hb))]
              with N hN
            dsimp [β, c_N] at hN ⊢; exact EReal.coe_lt_coe_iff.mp hN
        have hsum_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * (β - c_N N) + h_step N)
            atTop (𝓝 M₀) := by simpa using hM_real.add hstep_tend
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1, hsum_lim.eventually (eventually_lt_nhds hM₀_lt)]
          with N hN hltN
        symm; refine (stepGridFn_props hd hN (c_N N) (term N)).2.2 u fun j hjN hmem ↦ ?_
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
        have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hx_le : x_pt N j ≤ Real.sqrt (N : ℝ) * (β - c_N N) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right
            ((div_le_iff₀ hNR_pos).mpr (mul_le_mul_of_nonneg_left hj1 hβ_pos.le)) _)
            (Real.sqrt_nonneg _)
        linarith [hmem.2]
  have hmeas_F (N : ℕ) : AEStronglyMeasurable (F_step N) volume := by
    have heq : F_step N = ∑ j ∈ Finset.range N,
        (Ico (Real.sqrt (N : ℝ) * (β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c_N N))
          (Real.sqrt (N : ℝ) * (β * ((j + 1 : ℕ) : ℝ) / (N : ℝ) - c_N N) +
            β / Real.sqrt (N : ℝ))).indicator (fun _ ↦ term N j) := by
      ext u; simp [F_step, stepGridFn, β]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum _ fun _ _ ↦
      aestronglyMeasurable_const.indicator measurableSet_Ico
  have hdct_shift := MeasureTheory.tendsto_integral_of_dominated_convergence env
    (fun k : ℕ ↦ hmeas_F (k + N₀)) henv_int
    (fun k : ℕ ↦ Eventually.of_forall (hbound (k + N₀) (Nat.le_add_left N₀ k)))
    (hae_lim.mono fun _ hu ↦ hu.comp (tendsto_add_atTop_nat N₀))
  have hdct : Tendsto (fun N : ℕ ↦ ∫ u : ℝ, F_step N u) atTop (𝓝 (∫ u : ℝ, F_lim u)) :=
    (tendsto_add_atTop_iff_nat N₀).mp hdct_shift
  have hlim_eq : ∫ u : ℝ, F_lim u = ∫ u in {u : ℝ | (u : EReal) < M_lim},
      TauCeti.Real.erfc (u / σ) * TauCeti.Real.erfc (-(u / σ)) / 4 := by
    have hmeasS : MeasurableSet {u : ℝ | (u : EReal) < M_lim} := by
      cases M_lim using EReal.rec with
      | bot =>
        have h : {u : ℝ | (u : EReal) < ⊥} = ∅ := Set.ext fun _ ↦ by simp
        rw [h]; exact MeasurableSet.empty
      | coe M₀ =>
        have h : {u : ℝ | (u : EReal) < (M₀ : EReal)} = Iio M₀ := Set.ext fun _ ↦ by simp
        rw [h]; exact measurableSet_Iio
      | top =>
        have h : {u : ℝ | (u : EReal) < ⊤} = univ := Set.ext fun _ ↦ by simp [EReal.coe_lt_top]
        rw [h]; exact MeasurableSet.univ
    rw [← integral_indicator hmeasS]; congr 1; ext u; dsimp [F_lim, indicator]; split_ifs <;> rfl
  rw [hlim_eq] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [momentVarianceSum_def]
  exact (stepGridFn_props hd hN (c_N N) (term N)).1

/-- Master bulk number-variance asymptotic limit: for any $a \in (0, 1)$, symmetry index
$d \ge 1$, and suitable potential at $\beta = 2 d$,
$\frac{2 d}{\sqrt{N \Delta Q(a)}} V_N^{(2 d)}(a) \to \frac{2 a}{\sqrt{\pi}}$. -/
theorem tendsto_momentVarianceSum_bulk {d : ℕ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (hd : 1 ≤ d) (h : IsSuitablePotential (2 * (d : ℝ)) gseq gLim)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦
        (2 * (d : ℝ)) / Real.sqrt ((N : ℝ) * radialLaplacian gLim a) *
          momentVarianceSum d N (gseq N) a)
      atTop (𝓝 (2 * a / Real.sqrt Real.pi)) := by
  have ha_pos : 0 < a := ha.1
  have hlap_pos : 0 < radialLaplacian gLim a := h.radialLaplacian_pos ⟨ha_pos, ha.2.le⟩
  have hgap : 0 < 2 * (d : ℝ) - a * deriv gLim a := sub_pos.mpr (h.mul_deriv_lt_beta ha)
  have hM_top : Tendsto (fun N : ℕ ↦
      ((Real.sqrt (N : ℝ) * (2 * (d : ℝ) - a * deriv gLim a) : ℝ) : EReal)) atTop (𝓝 ⊤) := by
    rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun _ h ↦ absurd h (not_lt.mpr le_top)⟩
    cases b using EReal.rec with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hb (lt_irrefl _)
    | coe b₀ =>
      filter_upwards [((Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const hgap).eventually_gt_atTop b₀]
        with N hN
      exact EReal.coe_lt_coe_iff.mpr hN
  have hmaster := tendsto_momentVarianceSum_master hd h ⟨ha_pos, ha.2.le⟩
    tendsto_const_nhds hM_top (by simp : (⊥ : EReal) < ⊤)
  let σ : ℝ := 2 * a * Real.sqrt (2 * radialLaplacian gLim a)
  have hσ_pos : 0 < σ := by positivity
  have hint_val : ∫ u in {u : ℝ | (u : EReal) < ⊤},
      TauCeti.Real.erfc (u / σ) * TauCeti.Real.erfc (-(u / σ)) / 4 =
      σ / Real.sqrt (2 * Real.pi) := by
    rw [show {u : ℝ | (u : EReal) < ⊤} = univ by ext u; simp [EReal.coe_lt_top], setIntegral_univ]
    simp_rw [erfc_mul_erfc_neg]
    rw [Measure.integral_comp_div (fun t ↦ (1 - TauCeti.Real.erf t ^ 2) / 4) σ,
      abs_of_pos hσ_pos, smul_eq_mul, integral_one_sub_erf_sq_div_four]; ring
  dsimp only at hmaster; rw [hint_val] at hmaster
  refine ((hmaster.div_const (Real.sqrt (radialLaplacian gLim a))).congr fun N ↦ ?_).trans_eq ?_
  · rw [Real.sqrt_mul (Nat.cast_nonneg N)]; ring
  · congr 1; dsimp [σ]
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 := Real.sqrt_pos.mpr two_pos; have hpi := Real.sqrt_pos.mpr Real.pi_pos
    have hlap := Real.sqrt_pos.mpr hlap_pos
    field_simp [h2.ne', hpi.ne', hlap.ne']

/-- Master edge number-variance asymptotic limit: for any $S \in \mathbb{R}$, symmetry index
$d \ge 1$, and suitable potential at $\beta = 2 d$,
$\frac{2 d}{\sqrt{N \Delta Q(1)}} V_N^{(2 d)}\!\left(1 - \frac{S}{\sqrt{2 \Delta Q(1) N}}\right)
\to \frac{2}{\sqrt{\pi}} f(S)$. -/
theorem tendsto_momentVarianceSum_edge {d : ℕ} {gseq : ℕ → ℝ → EReal} {gLim : ℝ → ℝ}
    (hd : 1 ≤ d) (h : IsSuitablePotential (2 * (d : ℝ)) gseq gLim) (S : ℝ) :
    Tendsto (fun N : ℕ ↦
        (2 * (d : ℝ)) / Real.sqrt ((N : ℝ) * radialLaplacian gLim 1) *
          momentVarianceSum d N (gseq N)
            (1 - S / Real.sqrt (2 * radialLaplacian gLim 1 * (N : ℝ))))
      atTop (𝓝 (2 / Real.sqrt Real.pi * edgeScalingFun S)) := by
  have hlap_pos : 0 < radialLaplacian gLim 1 :=
    h.radialLaplacian_pos (right_mem_Ioc.mpr zero_lt_one)
  let σ : ℝ := 2 * 1 * Real.sqrt (2 * radialLaplacian gLim 1)
  have hσ_pos : 0 < σ := by positivity
  let a_seq : ℕ → ℝ := fun N ↦ 1 - S / Real.sqrt (2 * radialLaplacian gLim 1 * (N : ℝ))
  have ha_lim : Tendsto a_seq atTop (𝓝 1) := by
    have hden : Tendsto (fun N : ℕ ↦
        Real.sqrt (2 * radialLaplacian gLim 1 * (N : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    simpa [a_seq] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hden)
  have hM_real : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) *
      (2 * (d : ℝ) - a_seq N * deriv gLim (a_seq N))) atTop (𝓝 (σ * S)) := by
    obtain ⟨R_max, _, hR, _, _, _, _, _, ⟨hc2Lim, _⟩, _, _, ⟨_, hone⟩, _⟩ :=
      (isSuitablePotential_iff _ _ _).mp h
    have hd_at1 := hasDerivAt_mul_deriv_eq_radialLaplacian
      (hc2Lim.contDiffAt ((activeDomain_open_convex R_max).1.mem_nhds ⟨zero_lt_one, hR⟩))
      one_ne_zero
    have hslope : Tendsto (fun r ↦ (r * deriv gLim r - 1 * deriv gLim 1) / (r - 1))
        (𝓝[≠] 1) (𝓝 (4 * 1 * radialLaplacian gLim 1)) := by
      have h0 := hasDerivAt_iff_tendsto_slope.mp hd_at1
      refine h0.congr fun r ↦ ?_
      simp [slope_def_field]
    by_cases hS0 : S = 0
    · subst hS0; simp only [a_seq, zero_div, sub_zero, one_mul, hone, sub_self, mul_zero]
      exact tendsto_const_nhds
    · have ha_ne1 : ∀ᶠ N : ℕ in atTop, a_seq N ≠ 1 := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        dsimp [a_seq]
        have hden : Real.sqrt (2 * radialLaplacian gLim 1 * (N : ℝ)) ≠ 0 := by
          have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega); positivity
        intro heq; exact div_ne_zero hS0 hden (by linarith)
      have hcomp := (hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨ha_lim, ha_ne1⟩)).const_mul
        (S / Real.sqrt (2 * radialLaplacian gLim 1))
      refine (hcomp.congr' ?_).trans_eq ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiff : a_seq N - 1 =
            -(S / (Real.sqrt (2 * radialLaplacian gLim 1) * Real.sqrt (N : ℝ))) := by
          dsimp [a_seq]; rw [Real.sqrt_mul (by positivity)]; ring
        simp only [Function.comp_apply, hone, one_mul, hdiff]
        field_simp [hS0, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * radialLaplacian gLim 1)).ne',
          (Real.sqrt_pos.mpr hNR_pos).ne']
        ring
      · congr 1; dsimp [σ]
        have hpos := Real.sqrt_pos.mpr (by positivity : 0 < 2 * radialLaplacian gLim 1)
        field_simp [hpos.ne']; rw [Real.sq_sqrt (by positivity)]; ring
  have hM_lim : Tendsto (fun N : ℕ ↦
      ((Real.sqrt (N : ℝ) * (2 * (d : ℝ) - a_seq N * deriv gLim (a_seq N)) : ℝ) : EReal))
      atTop (𝓝 ((σ * S : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hM_real
  have hmaster := tendsto_momentVarianceSum_master hd h (right_mem_Ioc.mpr zero_lt_one) ha_lim
    hM_lim (EReal.bot_lt_coe _)
  have hint_val : ∫ u in {u : ℝ | (u : EReal) < ((σ * S : ℝ) : EReal)},
      TauCeti.Real.erfc (u / σ) * TauCeti.Real.erfc (-(u / σ)) / 4 =
      σ / Real.sqrt (2 * Real.pi) * edgeScalingFun S := by
    rw [show {u : ℝ | (u : EReal) < ((σ * S : ℝ) : EReal)} = Iio (σ * S) by
        ext u; simp only [mem_ofPred_eq, mem_Iio, EReal.coe_lt_coe_iff],
      ← integral_Iic_eq_integral_Iio]
    have himg : (fun t : ℝ ↦ σ * t) '' Iic S = Iic (σ * S) := by
      ext u; simp only [mem_image, mem_Iic]
      exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left ht hσ_pos.le,
        fun hu ↦ ⟨u / σ, (div_le_iff₀' hσ_pos).mpr hu, mul_div_cancel₀ u hσ_pos.ne'⟩⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Iic (f' := fun _ ↦ σ)
      (fun t _ ↦ ((hasDerivAt_id' t).const_mul σ).congr_deriv (by ring) |>.hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hσ_pos.ne' h)]
    simp_rw [abs_of_pos hσ_pos, smul_eq_mul, mul_div_cancel_left₀ _ hσ_pos.ne']
    rw [integral_const_mul, edgeScalingFun_def]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  dsimp only at hmaster; rw [hint_val] at hmaster
  refine ((hmaster.div_const (Real.sqrt (radialLaplacian gLim 1))).congr fun N ↦ ?_).trans_eq ?_
  · rw [Real.sqrt_mul (Nat.cast_nonneg N)]; ring
  · congr 1; dsimp [σ]
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 := Real.sqrt_pos.mpr two_pos; have hpi := Real.sqrt_pos.mpr Real.pi_pos
    have hlap := Real.sqrt_pos.mpr hlap_pos
    field_simp [h2.ne', hpi.ne', hlap.ne']

end Papers.arxiv_2206_08815
