module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2201_04526.FormalComposition
public import Papers.arxiv_2201_04526.GevreyResummation
import Papers.arxiv_2201_04526.FormalExtractionAux
import Papers.arxiv_2201_04526.FormalExtractionLip

/-!
# Formal Solution Extraction from Parametric Gevrey-1 PDE Solutions

Extracts `IsFormalSolution` from a holomorphic PDE solution `ℏ ∂_x f = F_an(x, ℏ, f)` admitting
a uniform Gevrey-1 expansion (`isFormalSolution_of_ODE_PDE`).
-/

public section

open Asymptotics Metric Set
open scoped BigOperators

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_range_succ')

section FormalExtraction

/-- Any holomorphic PDE solution `f` of `ℏ ∂_x f = F_an (x, ℏ, f)` admitting a uniform Gevrey-$1$
expansion `c` on `U ×ˢ borelDisc θ d` with `c 0 x ∈ U_y` has `IsFormalSolution U F_ser c`. -/
theorem isFormalSolution_of_ODE_PDE {N : ℕ} {U : Set ℂ} {U_y : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hUy : IsOpen U_y) {θ d : ℝ} (hd : 0 < d)
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {F_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF_an : DifferentiableOn ℂ F_an (U ×ˢ borelDisc θ d ×ˢ U_y))
    (hF_ser : ∀ k, DifferentiableOn ℂ (F_ser k) (U ×ˢ U_y))
    (hF_gev : ∀ x ∈ U, ∀ y₀ ∈ U_y, ∃ δ_y > 0, Metric.ball y₀ δ_y ⊆ U_y ∧
      ∀ n : ℕ, ∃ C_F M_F : ℝ, 0 < C_F ∧ 0 < M_F ∧
        ∀ y ∈ Metric.ball y₀ δ_y, ∀ h ∈ borelDisc θ d,
          ‖F_an (x, h, y) - ∑ k ∈ range n, h ^ k • F_ser k (x, y)‖ ≤
            C_F * M_F ^ n * (n.factorial : ℝ) * ‖h‖ ^ n)
    {f : ℂ → ℂ → Fin N → ℂ} {c : ℕ → ℂ → Fin N → ℂ}
    (hf_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ f p.1 p.2) (U ×ˢ borelDisc θ d))
    (hf_gev : HasUniformGevrey1Param U (borelDisc θ d) f c)
    (hc0 : ∀ x ∈ U, c 0 x ∈ U_y)
    (hpde : ∀ x ∈ U, ∀ h ∈ borelDisc θ d,
      h • deriv (fun u ↦ f u h) x = F_an (x, h, f x h)) :
    IsFormalSolution U U_y F_ser c := by
  have hc_diff := hf_gev.differentiableOn_coeff hU hd hf_diff
  refine isFormalSolution_iff.mpr ⟨hU, hUy, hc_diff, hc0, fun x hx ↦ ?_⟩
  obtain ⟨δ_x, hδ_x, hball_x⟩ := Metric.isOpen_iff.mp hU x hx
  have hdx_gev : HasUniformGevrey1Param (ball x (δ_x / 2)) (borelDisc θ d)
      (fun u h ↦ deriv (fun v ↦ f v h) u) (fun k u ↦ deriv (c k) u) :=
    hf_gev.deriv_x hU hd (half_pos hδ_x) (fun u hu ↦ (ball_subset_ball' (by
      have := mem_ball.mp hu; linarith)).trans hball_x) hf_diff
  obtain ⟨δ_y, hδ_y, hball_y, hF_loc⟩ := hF_gev x hx (c 0 x) (hc0 x hx)
  obtain ⟨C₁, M₁, hC₁, hM₁, hF1⟩ := hF_loc 1
  have hF1' : ∀ y ∈ ball (c 0 x) δ_y, ∀ h ∈ borelDisc θ d,
      ‖F_an (x, h, y) - F_ser 0 (x, y)‖ ≤ C₁ * M₁ * ‖h‖ := fun y hy h hh ↦ by
    simpa [Finset.sum_range_one] using hF1 y hy h hh
  obtain ⟨K_an, hK_an, hFan_lip⟩ := fan_local_lipschitz hUy hd hx hδ_y hball_y hF_an
    (hF_ser 0) hC₁ hM₁ hF1'
  have hextract (m : ℕ) :
      (if m = 0 then (0 : Fin N → ℂ) else deriv (c (m - 1)) x) =
        formalComposeCoeff F_ser c m x := by
    induction m using Nat.strongRecOn with | ind m ih =>
    obtain ⟨C_f, hC_f, M_f, hM_f, hbf⟩ := hasUniformGevrey1Param_iff.mp hf_gev
    obtain ⟨C_dx, hC_dx, M_dx, hM_dx, hbdx⟩ := hasUniformGevrey1Param_iff.mp hdx_gev
    obtain ⟨C_F, M_F, hC_F, hM_F, hF_m⟩ := hF_loc (m + 1)
    let P (h : ℂ) := ∑ j ∈ range (m + 1), h ^ j • c j x
    have hP0 : P 0 = c 0 x := by simp [P, sum_range_succ']
    have hP_cont : Continuous P := by fun_prop
    obtain ⟨r₀, hr₀, hP_ball⟩ := Metric.mem_nhds_iff.mp
      (hP_cont.continuousAt.preimage_mem_nhds (by
        rw [hP0]; exact Metric.ball_mem_nhds (c 0 x) (by positivity : 0 < δ_y / 4)))
    let r₁ := min r₀ (min (min d 1) (δ_y / (4 * (C_f * M_f + 1))))
    have hr₁ : 0 < r₁ := lt_min hr₀ (lt_min (lt_min hd zero_lt_one) (by positivity))
    have hr₁_le1 : r₁ ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hP_ball_r₁ : ∀ h ∈ ball (0 : ℂ) r₁, P h ∈ ball (c 0 x) (δ_y / 4) := fun h hh ↦
      hP_ball (ball_subset_ball (min_le_left _ _) hh)
    obtain ⟨K_T, hK_T, hT_err⟩ := trunc_poly_compose_err hUy hF_ser hx c (hc0 x hx) hδ_y
      hball_y m hr₁ hr₁_le1 hP_ball_r₁
    have hS_pt (ε : ℝ) (hε : 0 < ε) : ∃ h ∈ borelDisc θ d ∩ ball (0 : ℂ) (r₁ / 2),
        h ≠ 0 ∧ ‖h‖ < ε := by
      let t := min (ε / 2) (min (r₁ / 4) (d / 2))
      have ht : 0 < t := lt_min (half_pos hε) (lt_min (by positivity) (half_pos hd))
      let h_pt := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hh_norm : ‖h_pt‖ = t := by simp [h_pt, Real.norm_of_nonneg ht.le]
      have hh_disc : h_pt ∈ borelDisc θ d := by
        refine mem_borelDisc_rotate_iff.mpr (mem_borelDisc_iff.mpr ⟨?_, ?_⟩)
        · dsimp [h_pt]; rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
            neg_add_cancel, Complex.exp_zero, mul_one]; exact Complex.ofReal_ne_zero.mpr ht.ne'
        · dsimp [h_pt]; rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add,
            neg_add_cancel, Complex.exp_zero, mul_one]; simp only [zero_mul,
            Complex.exp_zero, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
          exact inv_strictAnti₀ ht ((min_le_right _ _).trans_lt
            ((min_le_right _ _).trans_lt (half_lt_self hd)))
      exact ⟨h_pt, ⟨hh_disc, mem_ball_zero_iff.mpr (hh_norm.trans_lt
        ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))))⟩,
        (mem_borelDisc_iff.mp hh_disc).1, hh_norm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self
          hε))⟩
    let err_coeff (r : ℕ) :=
      (if r = 0 then (0 : Fin N → ℂ) else deriv (c (r - 1)) x) - formalComposeCoeff F_ser c r x
    let C_lhs := C_dx * max (r₁ / 2) 0 + C_dx / M_dx + 1
    let K_all := C_lhs * M_dx ^ (m + 1) * ((m + 1).factorial : ℝ) +
      (8 * K_an / δ_y) * (C_f * M_f ^ (m + 1) * ((m + 1).factorial : ℝ)) +
      C_F * M_F ^ (m + 1) * ((m + 1).factorial : ℝ) + K_T
    have hbd_m {h : ℂ} (hh : h ∈ borelDisc θ d ∩ ball (0 : ℂ) (r₁ / 2)) :
        ‖h ^ m • err_coeff m‖ ≤ K_all * ‖h‖ ^ (m + 1) := by
      have hh_disc := hh.1; have hh_ball := hh.2
      have hh_lt : ‖h‖ < r₁ / 2 := mem_ball_zero_iff.mp hh_ball
      have hh_min : ‖h‖ ≤ min d 1 := hh_lt.le.trans (by
        have : r₁ ≤ min d 1 := (min_le_right _ _).trans (min_le_left _ _)
        linarith)
      have hP_mem : P h ∈ closedBall (c 0 x) (δ_y / 4) := ball_subset_closedBall (hP_ball_r₁ h
        (ball_subset_ball (half_le_self hr₁.le) hh_ball))
      have hf_mem_loc : f x h ∈ closedBall (c 0 x) (δ_y / 4) := by
        have hb1 := hbf 1 x hx h hh_disc
        rw [Finset.sum_range_one, pow_zero, one_smul, pow_one, Nat.factorial_one,
          Nat.cast_one, mul_one, pow_one] at hb1
        rw [mem_closedBall, dist_eq_norm]
        have hr_le : r₁ ≤ δ_y / (4 * (C_f * M_f + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        calc ‖f x h - c 0 x‖ ≤ C_f * M_f * ‖h‖ := hb1
          _ ≤ (C_f * M_f + 1) * (r₁ / 2) := mul_le_mul (by linarith) hh_lt.le (norm_nonneg _)
              (by positivity)
          _ ≤ (C_f * M_f + 1) * r₁ := mul_le_mul_of_nonneg_left (half_le_self hr₁.le)
              (by positivity)
          _ ≤ (C_f * M_f + 1) * (δ_y / (4 * (C_f * M_f + 1))) :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
          _ = δ_y / 4 := by field_simp [show (C_f * M_f + 1 : ℝ) ≠ 0 by positivity]
      have h_lhs_bd : ‖h • deriv (fun v ↦ f v h) x -
            ∑ r ∈ range (m + 1), h ^ r • (if r = 0 then 0 else deriv (c (r - 1)) x)‖ ≤
          C_lhs * M_dx ^ (m + 1) * ((m + 1).factorial : ℝ) * ‖h‖ ^ (m + 1) := by
        have hb := hbdx m x (mem_ball_self (half_pos hδ_x)) h hh_disc
        have hs_eq : ∑ r ∈ range (m + 1), h ^ r •
            (if r = 0 then (0 : Fin N → ℂ) else deriv (c (r - 1)) x) =
            h • ∑ j ∈ range m, h ^ j • deriv (c j) x := by
          rw [sum_range_succ']
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            add_tsub_cancel_right, pow_zero, smul_zero, add_zero, Finset.smul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, pow_succ']
        rw [hs_eq, ← smul_sub, norm_smul]
        have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ m)
        calc ‖h‖ * ‖deriv (fun v ↦ f v h) x - ∑ j ∈ range m, h ^ j • deriv (c j) x‖
            ≤ ‖h‖ * (C_dx * M_dx ^ m * m.factorial * ‖h‖ ^ m) :=
              mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = (C_dx / M_dx) * M_dx ^ (m + 1) * m.factorial * ‖h‖ ^ (m + 1) := by
              rw [pow_succ M_dx, pow_succ ‖h‖]; field_simp [hM_dx.ne']
          _ ≤ C_lhs * M_dx ^ (m + 1) * (m + 1).factorial * ‖h‖ ^ (m + 1) := by
              gcongr; dsimp [C_lhs]; linarith [mul_nonneg hC_dx.le (le_max_right (r₁ / 2) 0)]
      have h1 : ‖F_an (x, h, f x h) - F_an (x, h, P h)‖ ≤ (8 * K_an / δ_y) *
          (C_f * M_f ^ (m + 1) * ((m + 1).factorial : ℝ)) * ‖h‖ ^ (m + 1) := by
        refine (hFan_lip (f x h) hf_mem_loc (P h) hP_mem h hh_disc hh_min).trans ?_
        calc (8 * K_an / δ_y) * ‖f x h - P h‖
            ≤ (8 * K_an / δ_y) * (C_f * M_f ^ (m + 1) * (m + 1).factorial * ‖h‖ ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left (hbf (m + 1) x hx h hh_disc) (by positivity)
          _ = _ := by ring
      have h2 := hF_m (P h) (ball_subset_ball (by linarith) (hP_ball_r₁ h (ball_subset_ball
        (half_le_self hr₁.le) hh_ball))) h hh_disc
      have h3 := hT_err h hh_ball
      have h0 : h ^ m • err_coeff m = ∑ r ∈ range (m + 1), h ^ r • err_coeff r := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦ by
          rw [show err_coeff r = 0 from sub_eq_zero.mpr (ih r (Finset.mem_range.mp hr)),
            smul_zero], zero_add]
      have hsplit : -(h ^ m • err_coeff m) =
          (∑ r ∈ range (m + 1), h ^ r • formalComposeCoeff F_ser c r x -
            ∑ k ∈ range (m + 1), h ^ k • F_ser k (x, P h)) +
          (∑ k ∈ range (m + 1), h ^ k • F_ser k (x, P h) - F_an (x, h, P h)) +
          (F_an (x, h, P h) - F_an (x, h, f x h)) +
          (h • deriv (fun v ↦ f v h) x -
            ∑ r ∈ range (m + 1), h ^ r • (if r = 0 then 0 else deriv (c (r - 1)) x)) := by
        rw [h0, hpde x hx h hh_disc]; simp only [err_coeff, smul_sub, Finset.sum_sub_distrib]
        abel_nf
      rw [← norm_neg, hsplit]
      calc ‖(∑ r ∈ range (m + 1), h ^ r • formalComposeCoeff F_ser c r x -
              ∑ k ∈ range (m + 1), h ^ k • F_ser k (x, P h)) +
            (∑ k ∈ range (m + 1), h ^ k • F_ser k (x, P h) - F_an (x, h, P h)) +
            (F_an (x, h, P h) - F_an (x, h, f x h)) +
            (h • deriv (fun v ↦ f v h) x -
              ∑ r ∈ range (m + 1), h ^ r • (if r = 0 then 0 else deriv (c (r - 1)) x))‖
          ≤ (‖∑ r ∈ range (m + 1), h ^ r • formalComposeCoeff F_ser c r x -
                ∑ k ∈ range (m + 1), h ^ k • F_ser k (x, P h)‖ +
              ‖∑ k ∈ range (m + 1), h ^ k • F_ser k (x, P h) - F_an (x, h, P h)‖) +
            ‖F_an (x, h, P h) - F_an (x, h, f x h)‖ +
            ‖h • deriv (fun v ↦ f v h) x -
              ∑ r ∈ range (m + 1), h ^ r • (if r = 0 then 0 else deriv (c (r - 1)) x)‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
              (norm_add_le _ _) le_rfl)) le_rfl)
        _ ≤ (K_T * ‖h‖ ^ (m + 1) +
              C_F * M_F ^ (m + 1) * (m + 1).factorial * ‖h‖ ^ (m + 1)) +
            (8 * K_an / δ_y) * (C_f * M_f ^ (m + 1) * (m + 1).factorial) * ‖h‖ ^ (m + 1) +
            C_lhs * M_dx ^ (m + 1) * (m + 1).factorial * ‖h‖ ^ (m + 1) := by
            refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) h_lhs_bd
            · rw [norm_sub_rev]; exact h3
            · rw [norm_sub_rev]; exact h2
            · rw [norm_sub_rev]; exact h1
        _ = K_all * ‖h‖ ^ (m + 1) := by dsimp [K_all]; ring
    have hnorm0 : ‖err_coeff m‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hK_all : 0 < K_all := by positivity
      obtain ⟨h, hh_mem, hh0, hh_lt⟩ := hS_pt (ε / K_all) (by positivity)
      have hb := hbd_m hh_mem
      rw [norm_smul, norm_pow, pow_succ ‖h‖] at hb
      have hb' : ‖h‖ ^ m * ‖err_coeff m‖ ≤ ‖h‖ ^ m * (K_all * ‖h‖) := hb.trans_eq (by ring)
      have h1 := le_of_mul_le_mul_left hb' (pow_pos (norm_pos_iff.mpr hh0) m)
      have h2 : ‖h‖ * K_all < ε := by
        have := mul_lt_mul_of_pos_right hh_lt hK_all
        rwa [div_mul_cancel₀ _ hK_all.ne'] at this
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))
  refine ⟨?_, fun n ↦ ?_⟩
  · simpa using (hextract 0).symm
  · simpa using hextract (n + 1)

end FormalExtraction

end Papers.arxiv_2201_04526
