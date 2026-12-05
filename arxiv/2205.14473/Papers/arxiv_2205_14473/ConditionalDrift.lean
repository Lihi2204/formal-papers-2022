module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congliang Chen, Li Shen, Wei Liu, Zhi-Quan
   Luo, "Efficient-Adam: Communication-Efficient Distributed Adam", arXiv:2205.14473 (v1),
   https://arxiv.org/abs/2205.14473. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14473.StepDescent

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Efficient-Adam: Conditional Inner-Product Drift Recursion (`arXiv:2205.14473v1`)

Coordinatewise conditional decomposition of the Adam update direction and one-step
conditional inner-product drift recursion (`expected_inner_grad_delta_cond_le`) for
Congliang Chen, Li Shen, Wei Liu, and Zhi-Quan Luo, *"Efficient-Adam: Communication-Efficient
Distributed Adam"* (`arXiv:2205.14473v1`, Appendix A, proof of Lemma `\ref{Mtmulbit}`).
-/

@[expose] public section

namespace Papers.arxiv_2205_14473

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Cumulative Virtual-Descent Drift Bound (Repaired Lemma 7) -/

private lemma adam_cond_decomp_alg
    {α₁ β θ₁ m_curr g_val σ s_vn s_vc s_vh s_1mθ : ℝ}
    (hs_vn_pos : 0 < s_vn) (hs_vc_pos : 0 < s_vc) (hs_vh_pos : 0 < s_vh)
    (hs_1mθ : s_1mθ ^ 2 = 1 - θ₁)
    (h_ug_vc : (1 - θ₁) * g_val ^ 2 = (s_vn - s_vc) * (s_vn + s_vc))
    (h_us_vc : (1 - θ₁) * σ ^ 2 = (s_vh - s_vc) * (s_vh + s_vc)) :
    -α₁ * (β * m_curr + (1 - β) * g_val) / s_vn + β * α₁ * m_curr / s_vc =
      -(1 - β) * (α₁ / s_vh) * g_val -
        (α₁ / s_vh) * g_val * ((1 - θ₁) * g_val / s_vn) *
          (-(β * m_curr / (s_vn + s_vc)) - (1 - β) * g_val / (s_vn + s_vh)) -
        (α₁ / s_vh) * σ * ((1 - θ₁) * g_val / s_vn) *
          ((1 - β) * σ / (s_vn + s_vh) -
            β * m_curr / s_vc * (s_1mθ * g_val / (s_vn + s_vc)) *
              (s_1mθ * σ / (s_vh + s_vc))) := by
  have h_ug_vh : (1 - θ₁) * g_val ^ 2 - (1 - θ₁) * σ ^ 2 = (s_vn - s_vh) * (s_vn + s_vh) := by
    linarith
  have hsum_vc : s_vn + s_vc ≠ 0 := (add_pos hs_vn_pos hs_vc_pos).ne'
  have hsum_vh : s_vn + s_vh ≠ 0 := (add_pos hs_vn_pos hs_vh_pos).ne'
  have hsum_hv : s_vh + s_vc ≠ 0 := (add_pos hs_vh_pos hs_vc_pos).ne'
  have hb1 :
      σ * (((1 - θ₁) * g_val / s_vn) * (s_1mθ * g_val / (s_vn + s_vc)) *
          (s_1mθ * σ / (s_vh + s_vc))) = ((s_vn - s_vc) * (s_vh - s_vc)) / s_vn := by
    have h1 : σ * (((1 - θ₁) * g_val / s_vn) * (s_1mθ * g_val / (s_vn + s_vc)) *
          (s_1mθ * σ / (s_vh + s_vc))) =
        (1 / s_vn) * (((1 - θ₁) * g_val ^ 2) / (s_vn + s_vc)) *
          ((s_1mθ ^ 2 * σ ^ 2) / (s_vh + s_vc)) := by ring
    rw [h1, hs_1mθ, h_ug_vc, h_us_vc, mul_div_cancel_right₀ _ hsum_vc,
      mul_div_cancel_right₀ _ hsum_hv]; ring
  have ha1 :
      g_val * ((1 - θ₁) * g_val / s_vn) * (-(β * m_curr / (s_vn + s_vc))) =
        -(β * m_curr * (s_vn - s_vc)) / s_vn := by
    have h1 : g_val * ((1 - θ₁) * g_val / s_vn) * (-(β * m_curr / (s_vn + s_vc))) =
        -(β * m_curr / s_vn) * (((1 - θ₁) * g_val ^ 2) / (s_vn + s_vc)) := by ring
    rw [h1, h_ug_vc, mul_div_cancel_right₀ _ hsum_vc]; ring
  have ha2b2 :
      -((α₁ / s_vh) * g_val * ((1 - θ₁) * g_val / s_vn) * (-((1 - β) * g_val / (s_vn + s_vh)))) -
          (α₁ / s_vh) * σ * ((1 - θ₁) * g_val / s_vn) * ((1 - β) * σ / (s_vn + s_vh)) =
        (α₁ * (1 - β) * g_val * (s_vn - s_vh)) / (s_vn * s_vh) := by
    have h1 : -((α₁ / s_vh) * g_val * ((1 - θ₁) * g_val / s_vn) *
            (-((1 - β) * g_val / (s_vn + s_vh)))) -
          (α₁ / s_vh) * σ * ((1 - θ₁) * g_val / s_vn) * ((1 - β) * σ / (s_vn + s_vh)) =
        (α₁ * (1 - β) * g_val / s_vh / s_vn) *
          (((1 - θ₁) * g_val ^ 2 - (1 - θ₁) * σ ^ 2) / (s_vn + s_vh)) := by ring
    rw [h1, h_ug_vh, mul_div_cancel_right₀ _ hsum_vh]; ring
  have hsplit_rhs :
      -(1 - β) * (α₁ / s_vh) * g_val -
          (α₁ / s_vh) * g_val * ((1 - θ₁) * g_val / s_vn) *
            (-(β * m_curr / (s_vn + s_vc)) - (1 - β) * g_val / (s_vn + s_vh)) -
          (α₁ / s_vh) * σ * ((1 - θ₁) * g_val / s_vn) *
            ((1 - β) * σ / (s_vn + s_vh) -
              β * m_curr / s_vc * (s_1mθ * g_val / (s_vn + s_vc)) *
                (s_1mθ * σ / (s_vh + s_vc))) =
        -(1 - β) * (α₁ / s_vh) * g_val -
          (α₁ / s_vh) * (g_val * ((1 - θ₁) * g_val / s_vn) * (-(β * m_curr / (s_vn + s_vc)))) +
          (-((α₁ / s_vh) * g_val * ((1 - θ₁) * g_val / s_vn) *
              (-((1 - β) * g_val / (s_vn + s_vh)))) -
            (α₁ / s_vh) * σ * ((1 - θ₁) * g_val / s_vn) * ((1 - β) * σ / (s_vn + s_vh))) +
          (α₁ / s_vh) * (β * m_curr / s_vc) *
            (σ * (((1 - θ₁) * g_val / s_vn) * (s_1mθ * g_val / (s_vn + s_vc)) *
              (s_1mθ * σ / (s_vh + s_vc)))) := by ring
  rw [hsplit_rhs, ha1, ha2b2, hb1]
  field_simp [hs_vn_pos.ne', hs_vc_pos.ne', hs_vh_pos.ne']; ring

private lemma adam_delta_cond_decomp {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hθ0 : 0 < θ) (hθT : θ < (T : ℝ)) (heps : 0 < eps)
    (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    let θ₁ := adamThetaStep θ T
    let α₁ := adamAlphaStep α T
    let st := fun k ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) k
    let v_curr := (st t).v i j
    let v_next := (st (t + 1)).v i j
    let m_curr := (st t).m i j
    let g_val := g t i ω j
    let σ := Real.sqrt (adamCondSecondMoment ℱ g t i j ω)
    let vhat := adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω
    let etahat := adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω
    let A :=
      -(β * m_curr / (Real.sqrt v_next + Real.sqrt (θ₁ * v_curr))) -
        ((1 - β) * g_val / (Real.sqrt v_next + Real.sqrt vhat))
    let B :=
      ((1 - β) * σ / (Real.sqrt v_next + Real.sqrt vhat)) -
        (β * m_curr / Real.sqrt (θ₁ * v_curr)) *
          (Real.sqrt (1 - θ₁) * g_val / (Real.sqrt v_next + Real.sqrt (θ₁ * v_curr))) *
          (Real.sqrt (1 - θ₁) * σ / (Real.sqrt vhat + Real.sqrt (θ₁ * v_curr)))
    adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t i j +
        β * α₁ * m_curr / Real.sqrt (θ₁ * v_curr) =
      -(1 - β) * etahat * g_val -
        etahat * g_val * ((1 - θ₁) * g_val / Real.sqrt v_next) * A -
        etahat * σ * ((1 - θ₁) * g_val / Real.sqrt v_next) * B := by
  intro θ₁ α₁ st v_curr v_next m_curr g_val σ vhat etahat A B
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ_pos : 0 < θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  have h1mθ_pos : 0 < 1 - θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_sub_cancel]; exact div_pos hθ0 hT_pos
  have hv_curr : 0 < v_curr := efficientAdamRun_v_pos x₁ α β θ eps T Q_s Q_w
    (fun m i' ↦ g m i' ω) (heps := heps) (hθ_pos := hθ_pos) (hθ_lt1 := sub_pos.mp h1mθ_pos) t i j
  have hv_next : 0 < v_next := efficientAdamRun_v_pos x₁ α β θ eps T Q_s Q_w
    (fun m i' ↦ g m i' ω) (heps := heps) (hθ_pos := hθ_pos) (hθ_lt1 := sub_pos.mp h1mθ_pos)
    (t + 1) i j
  have hvhat : 0 < adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω :=
    adamCondVHat_pos ℱ x₁ α β θ eps T Q_s Q_w g hT hθ0 hθT heps t i j ω
  have hs_vn : Real.sqrt v_next ^ 2 = θ₁ * v_curr + (1 - θ₁) * g_val ^ 2 := by
    rw [Real.sq_sqrt hv_next.le]; exact efficientAdamRun_v_succ x₁ α β θ eps T Q_s Q_w _ t i j
  have hs_vc : Real.sqrt (θ₁ * v_curr) ^ 2 = θ₁ * v_curr :=
    Real.sq_sqrt (mul_pos hθ_pos hv_curr).le
  have hs_vh : Real.sqrt vhat ^ 2 = θ₁ * v_curr + (1 - θ₁) * σ ^ 2 := by
    change Real.sqrt (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω) ^ 2 = _
    rw [Real.sq_sqrt hvhat.le, adamCondVHat_def,
      Real.sq_sqrt (adamCondSecondMoment_nonneg _ _ _ _ _ _)]
  rw [adamDelta_apply, efficientAdamRun_m_succ]
  dsimp only [A, B, etahat]; rw [adamCondEtaHat_def]
  exact adam_cond_decomp_alg (Real.sqrt_pos.mpr hv_next)
    (Real.sqrt_pos.mpr (mul_pos hθ_pos hv_curr)) (Real.sqrt_pos.mpr hvhat)
    (Real.sq_sqrt h1mθ_pos.le) (by linarith) (by linarith)

private lemma adam_decomp_coeff_abs_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hT : 0 < T) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (t : ℕ) (i : Fin N) (j : Fin d) (ω : Ω) :
    let θ₁ := adamThetaStep θ T
    let st := fun k ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) k
    let v_curr := (st t).v i j
    let v_next := (st (t + 1)).v i j
    let m_curr := (st t).m i j
    let g_val := g t i ω j
    let σ := Real.sqrt (adamCondSecondMoment ℱ g t i j ω)
    let vhat := adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω
    let A :=
      -(β * m_curr / (Real.sqrt v_next + Real.sqrt (θ₁ * v_curr))) -
        ((1 - β) * g_val / (Real.sqrt v_next + Real.sqrt vhat))
    let B :=
      ((1 - β) * σ / (Real.sqrt v_next + Real.sqrt vhat)) -
        (β * m_curr / Real.sqrt (θ₁ * v_curr)) *
          (Real.sqrt (1 - θ₁) * g_val / (Real.sqrt v_next + Real.sqrt (θ₁ * v_curr))) *
          (Real.sqrt (1 - θ₁) * σ / (Real.sqrt vhat + Real.sqrt (θ₁ * v_curr)))
    |A| ≤ (1 - β) * Real.sqrt (adamC1 β θ T) / Real.sqrt (1 - θ₁) ∧
      |B| ≤ (1 - β) * Real.sqrt (adamC1 β θ T) / Real.sqrt (1 - θ₁) := by
  intro θ₁ st v_curr v_next m_curr g_val σ vhat A B
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1mθ_pos : 0 < 1 - θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_sub_cancel]; exact div_pos hθ0 hT_pos
  have hθT : θ < (T : ℝ) := by rw [← div_lt_one hT_pos]; linarith
  have hθ_pos : 0 < θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have h1mγ_pos : 0 < 1 - adamGamma β θ T :=
    sub_pos.mpr (by rw [adamGamma_def, ← adamThetaStep_def, div_lt_one hθ_pos]; exact hγ)
  have hv_curr : 0 < v_curr := efficientAdamRun_v_pos x₁ α β θ eps T Q_s Q_w
    (fun m i' ↦ g m i' ω) (heps := heps) (hθ_pos := hθ_pos) (hθ_lt1 := sub_pos.mp h1mθ_pos) t i j
  have hv_next : 0 < v_next := efficientAdamRun_v_pos x₁ α β θ eps T Q_s Q_w
    (fun m i' ↦ g m i' ω) (heps := heps) (hθ_pos := hθ_pos) (hθ_lt1 := sub_pos.mp h1mθ_pos)
    (t + 1) i j
  have hvhat := adamCondVHat_pos ℱ x₁ α β θ eps T Q_s Q_w g hT hθ0 hθT heps t i j ω
  set s_vn := Real.sqrt v_next
  set s_vc := Real.sqrt (θ₁ * v_curr)
  set s_vh := Real.sqrt vhat
  set s_1mθ := Real.sqrt (1 - θ₁)
  have hs_vn_pos : 0 < s_vn := Real.sqrt_pos.mpr hv_next
  have hs_vc_pos : 0 < s_vc := Real.sqrt_pos.mpr (mul_pos hθ_pos hv_curr)
  have hs_vh_pos : 0 < s_vh := Real.sqrt_pos.mpr hvhat
  have hs_1mθ_pos : 0 < s_1mθ := Real.sqrt_pos.mpr h1mθ_pos
  have hM_bd : |β * m_curr / s_vc| ≤ (β / Real.sqrt ((1 - adamGamma β θ T) * θ₁)) / s_1mθ := by
    have hm_sq : m_curr ^ 2 ≤ (1 / ((1 - adamGamma β θ T) * (1 - θ₁))) * v_curr :=
      adam_m_sq_le x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) hT hβ0 hβ1 hθ0 heps.le hγ t i j
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity :
      0 ≤ (β / Real.sqrt ((1 - adamGamma β θ T) * θ₁)) / s_1mθ)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hθ_pos hv_curr).le, div_pow, div_pow,
      Real.sq_sqrt (mul_pos h1mγ_pos hθ_pos).le, Real.sq_sqrt h1mθ_pos.le]
    calc
      β ^ 2 * m_curr ^ 2 / (θ₁ * v_curr)
          ≤ β ^ 2 * ((1 / ((1 - adamGamma β θ T) * (1 - θ₁))) * v_curr) / (θ₁ * v_curr) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_sq (sq_nonneg β)) (mul_pos hθ_pos hv_curr).le
      _ = β ^ 2 / ((1 - adamGamma β θ T) * θ₁) / (1 - θ₁) := by
            field_simp [hv_curr.ne', hθ_pos.ne', h1mγ_pos.ne', h1mθ_pos.ne']
  have hg_vn : s_1mθ * |g_val| ≤ s_vn := by
    refine (sq_le_sq₀ (by positivity) hs_vn_pos.le).mp ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt h1mθ_pos.le, Real.sq_sqrt hv_next.le]
    linarith [efficientAdamRun_v_succ x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t i j,
      mul_pos hθ_pos hv_curr]
  have hσ_vh : s_1mθ * σ ≤ s_vh := by
    refine (sq_le_sq₀ (by positivity) hs_vh_pos.le).mp ?_
    have hvh_sq : s_vh ^ 2 = θ₁ * v_curr + (1 - θ₁) * σ ^ 2 := by
      change Real.sqrt (adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω) ^ 2 = _
      rw [Real.sq_sqrt hvhat.le, adamCondVHat_def,
        Real.sq_sqrt (adamCondSecondMoment_nonneg _ _ _ _ _ _)]
    rw [mul_pow, Real.sq_sqrt h1mθ_pos.le, hvh_sq]; linarith [mul_pos hθ_pos hv_curr]
  have h_div_bd : ∀ {x d1 d2 : ℝ}, 0 < d1 → 0 ≤ d2 → 0 ≤ x → s_1mθ * x ≤ d1 →
      (1 - β) * x / (d1 + d2) ≤ (1 - β) / s_1mθ := fun {x d1 d2} hd1 hd2 hx hxd1 ↦ by
    calc
      (1 - β) * x / (d1 + d2) ≤ (1 - β) * x / d1 :=
        div_le_div_of_nonneg_left (mul_nonneg h1mβ_pos.le hx) hd1 (by linarith)
      _ ≤ (1 - β) * (d1 / s_1mθ) / d1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((le_div_iff₀' hs_1mθ_pos).mpr hxd1) h1mβ_pos.le) hd1.le
      _ = (1 - β) / s_1mθ := by field_simp [hd1.ne', hs_1mθ_pos.ne']
  have h_mvc : |β * m_curr / (s_vn + s_vc)| ≤ |β * m_curr / s_vc| := by
    rw [abs_div, abs_div, abs_of_pos (add_pos hs_vn_pos hs_vc_pos), abs_of_pos hs_vc_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hs_vc_pos (by linarith)
  have h_gvh : |(1 - β) * g_val / (s_vn + s_vh)| ≤ (1 - β) / s_1mθ := by
    rw [abs_div, abs_mul, abs_of_pos h1mβ_pos, abs_of_pos (add_pos hs_vn_pos hs_vh_pos)]
    exact h_div_bd hs_vn_pos hs_vh_pos.le (abs_nonneg _) hg_vn
  have h_svh : |(1 - β) * σ / (s_vn + s_vh)| ≤ (1 - β) / s_1mθ := by
    rw [abs_div, abs_mul, abs_of_pos h1mβ_pos, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (add_pos hs_vn_pos hs_vh_pos), add_comm s_vn s_vh]
    exact h_div_bd hs_vh_pos hs_vn_pos.le (Real.sqrt_nonneg _) hσ_vh
  have h_g1 : |s_1mθ * g_val / (s_vn + s_vc)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hs_1mθ_pos, abs_of_pos (add_pos hs_vn_pos hs_vc_pos),
      div_le_one (add_pos hs_vn_pos hs_vc_pos)]; linarith
  have h_s1 : |s_1mθ * σ / (s_vh + s_vc)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hs_1mθ_pos, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (add_pos hs_vh_pos hs_vc_pos), div_le_one (add_pos hs_vh_pos hs_vc_pos)]
    linarith
  have hK_eq :
      (β / Real.sqrt ((1 - adamGamma β θ T) * θ₁)) / s_1mθ + (1 - β) / s_1mθ =
        (1 - β) * Real.sqrt (adamC1 β θ T) / s_1mθ := by
    rw [adamC1_def, Real.sqrt_sq (by positivity)]
    change (β / Real.sqrt ((1 - adamGamma β θ T) * θ₁)) / s_1mθ + (1 - β) / s_1mθ =
      (1 - β) * ((β / (1 - β)) / Real.sqrt ((1 - adamGamma β θ T) * θ₁) + 1) / s_1mθ
    field_simp [h1mβ_pos.ne', hs_1mθ_pos.ne']
  have hA : |A| ≤ (1 - β) * Real.sqrt (adamC1 β θ T) / s_1mθ := by
    have htri : |-(β * m_curr / (s_vn + s_vc)) - (1 - β) * g_val / (s_vn + s_vh)| ≤
        |β * m_curr / (s_vn + s_vc)| + |(1 - β) * g_val / (s_vn + s_vh)| := by
      simpa only [abs_neg] using
        abs_sub (-(β * m_curr / (s_vn + s_vc))) ((1 - β) * g_val / (s_vn + s_vh))
    dsimp only [A]; linarith
  have hB : |B| ≤ (1 - β) * Real.sqrt (adamC1 β θ T) / s_1mθ := by
    have htri := abs_sub ((1 - β) * σ / (s_vn + s_vh))
      ((β * m_curr / s_vc) * (s_1mθ * g_val / (s_vn + s_vc)) * (s_1mθ * σ / (s_vh + s_vc)))
    have hprod_le :
        |(β * m_curr / s_vc) * (s_1mθ * g_val / (s_vn + s_vc)) * (s_1mθ * σ / (s_vh + s_vc))| ≤
          (β / Real.sqrt ((1 - adamGamma β θ T) * θ₁)) / s_1mθ := by
      rw [abs_mul, abs_mul]
      exact le_trans (mul_le_mul (mul_le_mul hM_bd h_g1 (abs_nonneg _) (by positivity))
        h_s1 (abs_nonneg _) (by positivity)) (by ring_nf; rfl)
    dsimp only [B]; linarith
  exact ⟨hA, hB⟩

private lemma adamCondEtaHat_mul_sq_ae_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)) {G : ℝ}
    (hT : 0 < T) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hθ0 : 0 < θ) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (t : ℕ) (i : Fin N) (j : Fin d) (hg : ∀ ω, ‖g t i ω‖ ≤ G) :
    (fun ω ↦
        adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω *
          adamCondSecondMoment ℱ g t i j ω) ≤ᵐ[volume]
      fun _ ↦ G * α / Real.sqrt θ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθT : θ < (T : ℝ) := by rw [← div_lt_one hT_pos]; linarith
  have h1mθ_pos : 0 < 1 - adamThetaStep θ T := by
    rw [adamThetaStep_def, sub_sub_cancel]; exact div_pos hθ0 hT_pos
  have hθ_pos : 0 < adamThetaStep θ T := by
    rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  filter_upwards [adamCondSecondMoment_ae_le ℱ g t i j hg] with ω hσ2
  set σ2 := adamCondSecondMoment ℱ g t i j ω
  have hσ2_nn : 0 ≤ σ2 := adamCondSecondMoment_nonneg ℱ g t i j ω
  have hv_pos := efficientAdamRun_v_pos x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω)
    (heps := heps) (hθ_pos := hθ_pos)
    (hθ_lt1 := by rw [adamThetaStep_def, sub_lt_self_iff]; exact div_pos hθ0 hT_pos) t i j
  rw [adamCondEtaHat_def, adamAlphaStep_def, adamCondVHat_def]
  rcases eq_or_lt_of_le hσ2_nn with hσ0 | hσ_pos
  · rw [← hσ0, mul_zero]; positivity
  have h_eq1 :
      Real.sqrt (T : ℝ) * Real.sqrt ((1 - adamThetaStep θ T) * σ2) =
        Real.sqrt θ * Real.sqrt σ2 := by
    rw [show 1 - adamThetaStep θ T = θ / (T : ℝ) by rw [adamThetaStep_def]; ring,
      ← Real.sqrt_mul hT_pos.le,
      show (T : ℝ) * (θ / (T : ℝ) * σ2) = θ * σ2 by field_simp [hT_pos.ne'],
      Real.sqrt_mul hθ0.le]
  calc
    (α / Real.sqrt (T : ℝ)) /
        Real.sqrt (adamThetaStep θ T *
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).v i j +
        (1 - adamThetaStep θ T) * σ2) * σ2
        ≤ (α / Real.sqrt (T : ℝ)) / Real.sqrt ((1 - adamThetaStep θ T) * σ2) * σ2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
            (div_nonneg hα (Real.sqrt_nonneg T))
            (Real.sqrt_pos.mpr (mul_pos h1mθ_pos hσ_pos))
            (Real.sqrt_le_sqrt (by linarith [mul_pos hθ_pos hv_pos]))) hσ2_nn
    _ = α * σ2 / (Real.sqrt (T : ℝ) * Real.sqrt ((1 - adamThetaStep θ T) * σ2)) := by ring
    _ = Real.sqrt σ2 * α / Real.sqrt θ := by
          rw [h_eq1]; conv_lhs => arg 1; arg 2; rw [← Real.mul_self_sqrt hσ2_nn]
          field_simp [(Real.sqrt_pos.mpr hσ_pos).ne', (Real.sqrt_pos.mpr hθ0).ne']
    _ ≤ G * α / Real.sqrt θ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨hG, hσ2⟩) hα)
            (Real.sqrt_nonneg θ)

private lemma grad_eq_zero_ae_of_condSecondMoment_zero {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d)
    (hgj_sq_int : Integrable (fun ω ↦ (g t i ω j) ^ 2) volume) :
    ∀ᵐ ω ∂volume, adamCondSecondMoment ℱ g t i j ω = 0 → g t i ω j = 0 := by
  let σ2 := adamCondSecondMoment ℱ g t i j
  have hS0_meas : MeasurableSet[ℱ t] {ω | σ2 ω = 0} :=
    (stronglyMeasurable_adamCondSecondMoment ℱ g t i j).measurable (measurableSet_singleton 0)
  have hset : ∫ ω in {ω | σ2 ω = 0}, (g t i ω j) ^ 2 ∂volume = 0 := by
    have h1 := setIntegral_condExp (ℱ.le t) hgj_sq_int hS0_meas
    have h2 : ∫ ω in {ω | σ2 ω = 0}, volume[fun ω' ↦ (g t i ω' j) ^ 2 | ℱ t] ω ∂volume =
        ∫ ω in {ω | σ2 ω = 0}, σ2 ω ∂volume :=
      setIntegral_congr_ae (ℱ.le t _ hS0_meas)
        ((adamCondSecondMoment_ae_eq ℱ g t i j).symm.mono fun ω hω _ ↦ hω)
    have h3 : ∫ ω in {ω | σ2 ω = 0}, σ2 ω ∂volume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hω
    linarith
  have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun ω ↦ sq_nonneg (g t i ω j)) hgj_sq_int.integrableOn).mp hset
  change ∀ᵐ ω ∂volume.restrict {ω | σ2 ω = 0}, (g t i ω j) ^ 2 = 0 at h_ae_zero
  rw [ae_restrict_iff' (ℱ.le t _ hS0_meas)] at h_ae_zero
  filter_upwards [h_ae_zero] with ω hω hσ0
  exact sq_eq_zero_iff.mp (hω hσ0)

private lemma integral_weighted_grad_sq_ratio_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin N) (j : Fin d) {G : ℝ}
    (hg_meas : Measurable (g t i)) (hg_bound : ∀ ω, ‖g t i ω‖ ≤ G)
    {φ : Ω → ℝ} (hφ_meas : StronglyMeasurable[ℱ t] φ)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bound : ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ M) :
    let σ2 := adamCondSecondMoment ℱ g t i j
    let f_raw := fun ω ↦ if σ2 ω = 0 then 0 else φ ω * ((g t i ω j) ^ 2 / σ2 ω)
    Integrable f_raw volume ∧ ∫ ω, f_raw ω ∂volume ≤ ∫ ω, φ ω ∂volume := by
  intro σ2 f_raw
  have hgj_meas : Measurable fun ω ↦ g t i ω j :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hg_meas
  have hgj_sq_le : ∀ ω, (g t i ω j) ^ 2 ≤ G ^ 2 := fun ω ↦ le_trans
    (show (g t i ω j) ^ 2 ≤ ‖g t i ω‖ ^ 2 from by
      rw [norm_sq_eq_sum_sq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    (pow_le_pow_left₀ (norm_nonneg _) (hg_bound ω) 2)
  have hgj_sq_int : Integrable (fun ω ↦ (g t i ω j) ^ 2) volume :=
    Integrable.of_bound (hgj_meas.pow_const 2).aestronglyMeasurable (G ^ 2)
      (ae_of_all volume fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgj_sq_le ω)
  have hσ2_meas : StronglyMeasurable[ℱ t] σ2 := stronglyMeasurable_adamCondSecondMoment ℱ g t i j
  have hφ_int : Integrable φ volume :=
    Integrable.of_bound (hφ_meas.mono (ℱ.le t)).aestronglyMeasurable M
      (ae_of_all volume fun ω ↦ by rw [Real.norm_of_nonneg (hφ_bound ω).1]; exact (hφ_bound ω).2)
  have hf_nn : ∀ ω, 0 ≤ f_raw ω := fun ω ↦ by
    dsimp only [f_raw]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hφ_bound ω).1
        (div_nonneg (sq_nonneg _) (adamCondSecondMoment_nonneg _ _ _ _ _ _))
  have hf_meas : Measurable f_raw :=
    Measurable.ite ((hσ2_meas.measurable.mono (ℱ.le t) le_rfl) (measurableSet_singleton 0))
      measurable_const ((hφ_meas.measurable.mono (ℱ.le t) le_rfl).mul
        ((hgj_meas.pow_const 2).div (hσ2_meas.measurable.mono (ℱ.le t) le_rfl)))
  let h : ℕ → Ω → ℝ := fun n ω ↦ φ ω * ((g t i ω j) ^ 2 / (σ2 ω + ((n : ℝ) + 1)⁻¹))
  have hh_int : ∀ n : ℕ, Integrable (h n) volume := fun n ↦ by
    have hm : Measurable (h n) :=
      (hφ_meas.measurable.mono (ℱ.le t) le_rfl).mul ((hgj_meas.pow_const 2).div
        ((hσ2_meas.measurable.mono (ℱ.le t) le_rfl).add measurable_const))
    refine Integrable.of_bound hm.aestronglyMeasurable (((n : ℝ) + 1) * M * G ^ 2)
      (ae_of_all volume fun ω ↦ ?_)
    have hdenom_pos : 0 < σ2 ω + ((n : ℝ) + 1)⁻¹ :=
      add_pos_of_nonneg_of_pos (adamCondSecondMoment_nonneg _ _ _ _ _ _) (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bound ω).1 (div_nonneg (sq_nonneg _) hdenom_pos.le))]
    have hinv_le : (σ2 ω + ((n : ℝ) + 1)⁻¹)⁻¹ ≤ (n : ℝ) + 1 := by
      simpa using inv_anti₀ (by positivity)
        (le_add_of_nonneg_left (adamCondSecondMoment_nonneg _ _ _ _ _ _) :
          ((n : ℝ) + 1)⁻¹ ≤ σ2 ω + ((n : ℝ) + 1)⁻¹)
    calc
      φ ω * ((g t i ω j) ^ 2 / (σ2 ω + ((n : ℝ) + 1)⁻¹))
          = (σ2 ω + ((n : ℝ) + 1)⁻¹)⁻¹ * φ ω * (g t i ω j) ^ 2 := by ring
      _ ≤ ((n : ℝ) + 1) * M * G ^ 2 := mul_le_mul
          (mul_le_mul hinv_le (hφ_bound ω).2 (hφ_bound ω).1 (by positivity))
          (hgj_sq_le ω) (sq_nonneg _) (by positivity)
  have hce_le : ∀ n : ℕ, ∫ ω, h n ω ∂volume ≤ ∫ ω, φ ω ∂volume := fun n ↦ by
    let c : Ω → ℝ := fun ω ↦ φ ω / (σ2 ω + ((n : ℝ) + 1)⁻¹)
    have heq_fn : h n = c * fun ω ↦ (g t i ω j) ^ 2 := by
      ext ω; dsimp only [Pi.mul_apply, h, c]; ring
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (hφ_meas.div (hσ2_meas.add stronglyMeasurable_const)) (heq_fn ▸ hh_int n) hgj_sq_int
    have h_ae : volume[h n | ℱ t] ≤ᵐ[volume] φ := by
      rw [heq_fn, show (c : Ω → ℝ) = φ / (σ2 + fun _ ↦ ((n : ℝ) + 1)⁻¹) from rfl]
      filter_upwards [hpull, adamCondSecondMoment_ae_eq ℱ g t i j] with ω hω1 hω2
      rw [hω1, Pi.mul_apply, Pi.div_apply, Pi.add_apply, ← hω2]
      dsimp only [σ2]
      have hdenom_pos : 0 < adamCondSecondMoment ℱ g t i j ω + ((n : ℝ) + 1)⁻¹ :=
        add_pos_of_nonneg_of_pos (adamCondSecondMoment_nonneg _ _ _ _ _ _) (by positivity)
      have hfrac_le : adamCondSecondMoment ℱ g t i j ω /
          (adamCondSecondMoment ℱ g t i j ω + ((n : ℝ) + 1)⁻¹) ≤ 1 :=
        (div_le_one hdenom_pos).mpr (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])
      rw [div_mul_comm (φ ω)]
      exact le_trans (mul_le_mul_of_nonneg_right hfrac_le (hφ_bound ω).1) (one_mul _).le
    exact (integral_condExp (ℱ.le t)).symm.trans_le
      (integral_mono_ae integrable_condExp hφ_int h_ae)
  have hmono_enn : ∀ᵐ ω ∂volume, Monotone fun n ↦ ENNReal.ofReal (h n ω) := by
    refine ae_of_all volume fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _)
        (add_pos_of_nonneg_of_pos (adamCondSecondMoment_nonneg _ _ _ _ _ _) (by positivity))
        (by linarith [inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn :
          (m : ℝ) + 1 ≤ (n : ℝ) + 1)])) (hφ_bound ω).1)
  have htend_enn : ∀ᵐ ω ∂volume,
      Tendsto (fun n ↦ ENNReal.ofReal (h n ω)) atTop (𝓝 (ENNReal.ofReal (f_raw ω))) := by
    filter_upwards [grad_eq_zero_ae_of_condSecondMoment_zero ℱ g t i j hgj_sq_int] with ω hω
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    dsimp only [h, f_raw]
    rcases eq_or_ne (σ2 ω) 0 with hσ0 | hσne
    · simp [hσ0, hω hσ0]
    · simp only [hσne, ↓reduceIte]
      have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht_den : Tendsto (fun n : ℕ ↦ σ2 ω + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (σ2 ω)) := by
        simpa only [add_zero] using tendsto_const_nhds.add ht_inv
      exact tendsto_const_nhds.mul (tendsto_const_nhds.div ht_den hσne)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hh_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hmono_enn htend_enn
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (f_raw ω) ∂volume ≤ ENNReal.ofReal (∫ ω, φ ω ∂volume) := by
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hh_nn : 0 ≤ᵐ[volume] h n := ae_of_all volume fun ω ↦ mul_nonneg (hφ_bound ω).1
      (div_nonneg (sq_nonneg _)
        (add_pos_of_nonneg_of_pos (adamCondSecondMoment_nonneg _ _ _ _ _ _) (by positivity)).le)
    rw [← ofReal_integral_eq_lintegral_ofReal (hh_int n) hh_nn]
    exact ENNReal.ofReal_le_ofReal (hce_le n)
  have hf_int : Integrable f_raw volume := ⟨hf_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [Real.eNorm_eq_ofReal_abs, fun ω ↦ abs_of_nonneg (hf_nn ω)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all volume hf_nn)] at hlint_le
  exact ⟨hf_int, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω ↦ (hφ_bound ω).1)).mp
    hlint_le⟩

private lemma pathwise_inner_grad_succ_delta_le {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    (Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) {δ_s δ_w : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hδs2 : 0 ≤ 2 - δ_s) (hδw2 : 0 ≤ 2 - δ_w) (s : ℕ)
    (hQs : QsNormAt x₁ α β θ eps T Q_s Q_w g δ_s s)
    (hQw : ∀ i : Fin N, QwNormAt x₁ α β θ eps T Q_s Q_w g δ_w s i) :
    ⟪gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (s + 1)).x,
        adamDeltaBar x₁ α β θ eps T Q_s Q_w g s⟫_ℝ ≤
      mtTerm F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g s := by
  let st := efficientAdamRun x₁ α β θ eps T Q_s Q_w g s
  let x_succ := (efficientAdamRun x₁ α β θ eps T Q_s Q_w g (s + 1)).x
  let Δ := adamDelta x₁ α β θ eps T Q_s Q_w g s
  let Δbar := adamDeltaBar x₁ α β θ eps T Q_s Q_w g s
  have hΔbar_norm := norm_adamDeltaBar_le_avg x₁ α β θ eps T Q_s Q_w g s
  have hsavg : ‖adamServerAvg x₁ α β θ eps T Q_s Q_w g s‖ ≤
      ((2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, (‖Δ i‖ + ‖st.eWorker i‖) := by
    rw [adamServerAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
      div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ le_trans (hQw i) (mul_le_mul_of_nonneg_left
      (by simpa only [norm_neg] using norm_add_le (-Δ i) (st.eWorker i)) hδw2)
  have hdx : ‖x_succ - st.x‖ ≤ (2 - δ_s) *
      (((2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, (‖Δ i‖ + ‖st.eWorker i‖) + ‖st.eServer‖) := by
    have hx_eq : x_succ - st.x = -adamServerBroadcast x₁ α β θ eps T Q_s Q_w g s := by
      dsimp only [x_succ, st]; rw [efficientAdamRun_x_succ]; abel
    rw [hx_eq, norm_neg, adamServerBroadcast_def]
    exact le_trans hQs (mul_le_mul_of_nonneg_left
      (le_trans (norm_add_le _ _) (add_le_add hsavg le_rfl)) hδs2)
  have hquad_Δ : ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i‖) * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i‖ ^ 2 := by
    simpa only [sq] using avg_norm_sq_le N Δ
  have h_lip_mul : L * ‖x_succ - st.x‖ * ‖Δbar‖ ≤
      (L * (2 - δ_s) / (N : ℝ)) * ∑ i : Fin N, ‖st.eServer‖ * ‖Δ i‖ +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, ‖Δ i‖ ^ 2 +
      (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j : Fin N, ‖st.eWorker i‖ * ‖Δ j‖ := by
    have hsum_nn : 0 ≤ ((2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, (‖Δ i‖ + ‖st.eWorker i‖) +
        ‖st.eServer‖ := by positivity
    have h1 : L * ‖x_succ - st.x‖ * ‖Δbar‖ ≤ L * ((2 - δ_s) *
        (((2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, (‖Δ i‖ + ‖st.eWorker i‖) + ‖st.eServer‖)) *
        ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdx hL) hΔbar_norm (norm_nonneg _) (by positivity)
    have h_expand : L * ((2 - δ_s) *
        (((2 - δ_w) / (N : ℝ)) * ∑ i : Fin N, (‖Δ i‖ + ‖st.eWorker i‖) + ‖st.eServer‖)) *
        ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖) =
        (L * (2 - δ_s) / (N : ℝ)) * ∑ j : Fin N, ‖st.eServer‖ * ‖Δ j‖ +
        (L * (2 - δ_s) * (2 - δ_w)) *
          (((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Δ i‖) * ((N : ℝ)⁻¹ * ∑ j : Fin N, ‖Δ j‖)) +
        (L * (2 - δ_s) * (2 - δ_w) / (N : ℝ) ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N, ‖st.eWorker i‖ * ‖Δ j‖ := by
      have h1 : (∑ i : Fin N, (‖Δ i‖ + ‖st.eWorker i‖)) =
          (∑ i : Fin N, ‖Δ i‖) + ∑ i : Fin N, ‖st.eWorker i‖ := Finset.sum_add_distrib
      have h2 : (∑ j : Fin N, ‖st.eServer‖ * ‖Δ j‖) =
          ‖st.eServer‖ * ∑ j : Fin N, ‖Δ j‖ := by rw [Finset.mul_sum]
      have h3 : (∑ i : Fin N, ∑ j : Fin N, ‖st.eWorker i‖ * ‖Δ j‖) =
          (∑ i : Fin N, ‖st.eWorker i‖) * ∑ j : Fin N, ‖Δ j‖ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [h1, h2, h3]
      ring
    rw [h_expand] at h1
    have h2 := mul_le_mul_of_nonneg_left hquad_Δ (mul_nonneg (mul_nonneg hL hδs2) hδw2)
    simp_rw [div_eq_mul_inv, mul_assoc] at h1 h2 ⊢
    linarith
  have hsplit : ⟪gradient F x_succ, Δbar⟫_ℝ =
      ⟪gradient F st.x, Δbar⟫_ℝ + ⟪gradient F x_succ - gradient F st.x, Δbar⟫_ℝ := by
    rw [inner_sub_left]; ring
  have h_in : ⟪gradient F x_succ - gradient F st.x, Δbar⟫_ℝ ≤ L * ‖x_succ - st.x‖ * ‖Δbar‖ :=
    le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right (hF_lip x_succ st.x)
      (norm_nonneg _))
  dsimp only [st, x_succ, Δ, Δbar] at hsplit h_in h_lip_mul ⊢
  rw [mtTerm_def]
  linarith

private lemma am_gm_weighted_le {w a b : ℝ} (hw : 0 < w) :
    a * b ≤ (w / 4) * a ^ 2 + (1 / w) * b ^ 2 := by
  have hsq : 0 ≤ ((w / 2) * a - b) ^ 2 := sq_nonneg _
  have h1 : w * (a * b) ≤ (w ^ 2 / 4) * a ^ 2 + b ^ 2 := by nlinarith
  have h2 := div_le_div_of_nonneg_right h1 hw.le
  rw [mul_div_cancel_left₀ _ hw.ne'] at h2
  refine h2.trans_eq ?_
  field_simp [hw.ne']

/-- One-step conditional inner-product recursion for the Adam update direction under
trajectory-restricted quantization conditions. -/
theorem expected_inner_grad_delta_cond_le {Ω : Type*} [mΩ : MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (ℱ : Filtration ℕ mΩ.toMeasurableSpace) {d N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (α β θ eps L : ℝ) (T : ℕ)
    {Q_s Q_w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (g : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {G δ_s δ_s' δ_w δ_w' : ℝ}
    (hL : 0 ≤ L) (hF_lip : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (heps : 0 < eps)
    (hγ : β < 1 - θ / (T : ℝ)) (hG : 0 ≤ G)
    (hQs_meas : Measurable Q_s) (hQw_meas : Measurable Q_w)
    (hg_meas : ∀ k i, StronglyMeasurable[ℱ (k + 1)] (g k i))
    (hg_bound : ∀ k i ω, ‖g k i ω‖ ≤ G)
    (hg_unbiased : ∀ s < T, ∀ i,
      volume[g s i | ℱ s] =ᵐ[volume]
        fun ω ↦ gradient F
          (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) s).x)
    (hδs0 : 0 < δ_s) (hδs1 : δ_s ≤ 1) (hδs' : 0 ≤ δ_s')
    (hδw0 : 0 < δ_w) (hδw1 : δ_w ≤ 1) (hδw' : 0 ≤ δ_w')
    (hQs_err : ∀ l < T, ∀ ω, QsErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s δ_s' l)
    (hQs_norm : ∀ l < T, ∀ ω, QsNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_s l)
    (hQw_err : ∀ l < T, ∀ i, ∀ ω,
      QwErrAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w δ_w' l i)
    (hQw_norm : ∀ l < T, ∀ i, ∀ ω,
      QwNormAt x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) δ_w l i)
    (t : ℕ) (ht : t < T) :
    ∫ ω, ⟪gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x,
        adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t⟫_ℝ ∂volume ≤
      (if t = 0 then 0 else
        (β / Real.sqrt (adamThetaStep θ T)) *
          adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g (t - 1)) -
      ((1 - β) / (2 * (N : ℝ))) *
        ∑ i : Fin N, ∫ ω,
          weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
            (gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x)
          ∂volume +
      (2 * adamC1 β θ T * G * α / Real.sqrt θ) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ∑ j : Fin d,
          (1 - adamThetaStep θ T) * (g t i ω j) ^ 2 /
            (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) (t + 1)).v i j
          ∂volume) := by
  by_cases hN : N = 0
  · subst hN
    have hmt0 : ∀ s, adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g s = 0 := fun s ↦ by
      simp [adamNotationMt_def, adamDeltaBar_def]
    simp [adamDeltaBar_def, hmt0]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1mβ_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hθT : θ < (T : ℝ) := lt_of_lt_of_le hθ1 (by exact_mod_cast hT)
  let θ₁ := adamThetaStep θ T
  let α₁ := adamAlphaStep α T
  have hθ_pos : 0 < θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_pos, div_lt_one hT_pos]; exact hθT
  have h1mθ_pos : 0 < 1 - θ₁ := by
    dsimp only [θ₁]; rw [adamThetaStep_def, sub_sub_cancel]; exact div_pos hθ0 hT_pos
  let st : Ω → ℕ → EfficientAdamState d N :=
    fun ω k ↦ efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) k
  let grad_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ gradient F (st ω t).x
  have hst_t := measurable_efficientAdamState_lt ℱ x₁ α β θ eps T hQs_meas hQw_meas g
    (fun k _ i ↦ hg_meas k i) (Nat.le_refl t)
  have hst_succ := measurable_efficientAdamState_lt ℱ x₁ α β θ eps T hQs_meas hQw_meas g
    (fun k _ i ↦ hg_meas k i) (Nat.le_refl (t + 1))
  have hgrad_meas : StronglyMeasurable[ℱ t] grad_t :=
    ((continuous_gradient_of_lip hL hF_lip).measurable.comp hst_t.1).stronglyMeasurable
  have hgradj_meas : ∀ j : Fin d, StronglyMeasurable[ℱ t] (fun ω ↦ grad_t ω j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).stronglyMeasurable.comp_measurable
      hgrad_meas.measurable
  obtain ⟨B_grad, _, _, _, hBg_nn, _, _, _, hbd_t⟩ :=
    trajectory_bounds_of_quant F x₁ α β θ eps L T Q_s Q_w hF_lip
      hT hβ0 hβ1 hθ0 heps.le hγ hδs0 hδs1 hδs' hδw0 hδw1 hδw' t
  have hgrad_bd : ∀ ω, ‖grad_t ω‖ ≤ B_grad := fun ω ↦
    (hbd_t (fun k i' ↦ g k i' ω) (fun l hl ↦ hQs_err l (lt_trans hl ht) ω)
      (fun l hl i ↦ hQw_err l (lt_trans hl ht) i ω)
      (fun l hl i ↦ hQw_norm l (lt_trans hl ht) i ω)).1
  have hgradj_bd : ∀ j ω, |grad_t ω j| ≤ B_grad := fun j ω ↦
    (sq_le_sq.mp (le_trans (show (grad_t ω j) ^ 2 ≤ ‖grad_t ω‖ ^ 2 from by
      rw [norm_sq_eq_sum_sq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      (pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd ω) 2))).trans_eq (abs_of_nonneg hBg_nn)
  have hv_lb : ∀ k i j ω, θ₁ ^ k * eps ≤ (st ω k).v i j := fun k i j ω ↦ by
    have h0 := theta_pow_mul_v_le_v x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω)
      (hθ_pos := hθ_pos)
      (hθ_lt1 := by rw [adamThetaStep_def, sub_lt_self_iff]; exact div_pos hθ0 hT_pos)
      (Nat.zero_le k) i j
    simpa only [Nat.sub_zero, efficientAdamRun_v_zero] using h0
  have hv_succ_pos : ∀ i j ω, 0 < (st ω (t + 1)).v i j := fun i j ω ↦
    lt_of_lt_of_le (mul_pos (pow_pos hθ_pos _) heps) (hv_lb (t + 1) i j ω)
  let M_η : ℝ := (α / Real.sqrt T) / Real.sqrt (θ₁ ^ (t + 1) * eps)
  have hMη_nn : 0 ≤ M_η := by positivity
  have hη_bd : ∀ i j ω,
      0 ≤ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω ∧
        adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω ≤ M_η := fun i j ω ↦ by
    refine ⟨adamCondEtaHat_nonneg ℱ x₁ α β θ eps T Q_s Q_w g hα t i j ω, ?_⟩
    rw [adamCondEtaHat_def, adamAlphaStep_def]
    refine div_le_div_of_nonneg_left (div_nonneg hα (Real.sqrt_nonneg T))
      (Real.sqrt_pos.mpr (mul_pos (pow_pos hθ_pos _) heps)) (Real.sqrt_le_sqrt ?_)
    rw [adamCondVHat_def]
    have h1 : θ₁ ^ (t + 1) * eps ≤ θ₁ * (st ω t).v i j := by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (hv_lb t i j ω) hθ_pos.le
    linarith [mul_nonneg h1mθ_pos.le (adamCondSecondMoment_nonneg ℱ g t i j ω)]
  have hc1_nn : 0 ≤ adamC1 β θ T := by rw [adamC1_def]; exact sq_nonneg _
  let K_c : ℝ := adamC1 β θ T * G * α / Real.sqrt θ
  have hKc_nn : 0 ≤ K_c :=
    div_nonneg (mul_nonneg (mul_nonneg hc1_nn hG) hα) (Real.sqrt_nonneg θ)
  have hcoord : ∀ (i : Fin N) (j : Fin d),
      let ηhat := adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j
      let sg := fun ω ↦ (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j
      let rem := fun ω ↦
        grad_t ω j * (adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t i j +
          β * α₁ * (st ω t).m i j / Real.sqrt (θ₁ * (st ω t).v i j))
      Integrable sg volume ∧ Integrable rem volume ∧
        ∫ ω, rem ω ∂volume ≤
          -((1 - β) / 2) * ∫ ω, ηhat ω * (grad_t ω j) ^ 2 ∂volume +
            (2 * K_c) * ∫ ω, sg ω ∂volume := by
    intro i j ηhat sg rem
    have hgj_meas : Measurable fun ω ↦ g t i ω j :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
        ((hg_meas t i).measurable.mono (ℱ.le (t + 1)) le_rfl)
    have hgj_bd : ∀ ω, |g t i ω j| ≤ G := fun ω ↦
      (sq_le_sq.mp (le_trans (show (g t i ω j) ^ 2 ≤ ‖g t i ω‖ ^ 2 from by
        rw [norm_sq_eq_sum_sq]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        (pow_le_pow_left₀ (norm_nonneg _) (hg_bound t i ω) 2))).trans_eq (abs_of_nonneg hG)
    have hgj_int : Integrable (fun ω ↦ g t i ω j) volume :=
      Integrable.of_bound hgj_meas.aestronglyMeasurable G
        (ae_of_all volume fun ω ↦ by rw [Real.norm_eq_abs]; exact hgj_bd ω)
    have hgj_sq_int : Integrable (fun ω ↦ (g t i ω j) ^ 2) volume :=
      Integrable.of_bound (hgj_meas.pow_const 2).aestronglyMeasurable (G ^ 2)
        (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgj_bd ω) 2)
    have hsg_meas : Measurable sg :=
      (measurable_const.mul (hgj_meas.pow_const 2)).div
        ((hst_succ.2.2.2.2 i j).mono (ℱ.le (t + 1)) le_rfl)
    have hsg_int : Integrable sg volume :=
      Integrable.of_bound hsg_meas.aestronglyMeasurable
        ((1 - θ₁) * G ^ 2 / (θ₁ ^ (t + 1) * eps)) (ae_of_all volume fun ω ↦ by
          have hnn : 0 ≤ sg ω :=
            div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg _)) (hv_succ_pos i j ω).le
          rw [Real.norm_of_nonneg hnn]
          refine div_le_div₀ (mul_nonneg h1mθ_pos.le (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (show (g t i ω j) ^ 2 ≤ G ^ 2 from by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgj_bd ω) 2) h1mθ_pos.le)
            (mul_pos (pow_pos hθ_pos _) heps) (hv_lb (t + 1) i j ω))
    have hη_meas : StronglyMeasurable[ℱ t] ηhat :=
      stronglyMeasurable_adamCondEtaHat ℱ x₁ α β θ eps T hQs_meas hQw_meas g t
        (fun k _ i' ↦ hg_meas k i') i j
    let σ2 := adamCondSecondMoment ℱ g t i j
    let σ : Ω → ℝ := fun ω ↦ Real.sqrt (σ2 ω)
    let vhat := adamCondVHat ℱ x₁ α β θ eps T Q_s Q_w g t i j
    let A : Ω → ℝ := fun ω ↦
      -(β * (st ω t).m i j / (Real.sqrt ((st ω (t + 1)).v i j) + Real.sqrt (θ₁ * (st ω t).v i j))) -
        ((1 - β) * g t i ω j / (Real.sqrt ((st ω (t + 1)).v i j) + Real.sqrt (vhat ω)))
    let B : Ω → ℝ := fun ω ↦
      ((1 - β) * σ ω / (Real.sqrt ((st ω (t + 1)).v i j) + Real.sqrt (vhat ω))) -
        (β * (st ω t).m i j / Real.sqrt (θ₁ * (st ω t).v i j)) *
          (Real.sqrt (1 - θ₁) * g t i ω j /
            (Real.sqrt ((st ω (t + 1)).v i j) + Real.sqrt (θ₁ * (st ω t).v i j))) *
          (Real.sqrt (1 - θ₁) * σ ω / (Real.sqrt (vhat ω) + Real.sqrt (θ₁ * (st ω t).v i j)))
    let t1 : Ω → ℝ := fun ω ↦ (grad_t ω j * ηhat ω) * g t i ω j
    let t2 : Ω → ℝ := fun ω ↦
      -(grad_t ω j * ηhat ω * g t i ω j *
        ((1 - θ₁) * g t i ω j / Real.sqrt ((st ω (t + 1)).v i j)) * A ω)
    let t3 : Ω → ℝ := fun ω ↦
      -(grad_t ω j * ηhat ω * σ ω *
        ((1 - θ₁) * g t i ω j / Real.sqrt ((st ω (t + 1)).v i j)) * B ω)
    have ht1_int : Integrable t1 volume := by
      have hm : Measurable t1 :=
        (((hgradj_meas j).measurable.mono (ℱ.le t) le_rfl).mul
          (hη_meas.measurable.mono (ℱ.le t) le_rfl)).mul hgj_meas
      refine Integrable.of_bound hm.aestronglyMeasurable (B_grad * M_η * G)
        (ae_of_all volume fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hη_bd i j ω).1]
      exact mul_le_mul (mul_le_mul (hgradj_bd j ω) (hη_bd i j ω).2 (hη_bd i j ω).1 hBg_nn)
        (hgj_bd ω) (abs_nonneg _) (mul_nonneg hBg_nn hMη_nn)
    have ht1_eq : ∫ ω, t1 ω ∂volume = ∫ ω, ηhat ω * (grad_t ω j) ^ 2 ∂volume := by
      let ψ : Ω → ℝ := fun ω ↦ grad_t ω j * ηhat ω
      have hψ_meas : StronglyMeasurable[ℱ t] ψ := (hgradj_meas j).mul hη_meas
      have heq_t1 : t1 = ψ * fun ω ↦ g t i ω j := rfl
      have hpull := condExp_mul_of_stronglyMeasurable_left hψ_meas (heq_t1 ▸ ht1_int) hgj_int
      have hgj_ce : volume[fun ω ↦ g t i ω j | ℱ t] =ᵐ[volume] fun ω ↦ grad_t ω j := by
        have hg_full_int : Integrable (g t i) volume :=
          Integrable.of_bound ((hg_meas t i).mono (ℱ.le (t + 1))).aestronglyMeasurable G
            (ae_of_all volume fun ω ↦ hg_bound t i ω)
        have h1 := (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j).comp_condExp_comm (m := ℱ t) hg_full_int
        filter_upwards [h1, hg_unbiased t ht i] with ω hω1 hω2
        exact hω1.symm.trans (congrArg (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j) hω2)
      have h_ae_ce : volume[t1 | ℱ t] =ᵐ[volume] fun ω ↦ ηhat ω * (grad_t ω j) ^ 2 := by
        rw [heq_t1]
        filter_upwards [hpull, hgj_ce] with ω hω1 hω2
        rw [hω1, Pi.mul_apply, hω2]
        dsimp only [ψ]; ring
      rw [← integral_condExp (ℱ.le t)]
      exact integral_congr_ae h_ae_ce
    let φ : Ω → ℝ := fun ω ↦ ((1 - β) / 4) * (ηhat ω * (grad_t ω j) ^ 2)
    have hφ_meas : StronglyMeasurable[ℱ t] φ :=
      (hη_meas.mul ((hgradj_meas j).pow 2)).const_mul _
    have hφ_bd : ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ ((1 - β) / 4) * (M_η * B_grad ^ 2) := fun ω ↦
      ⟨mul_nonneg (div_nonneg h1mβ_pos.le (by norm_num))
        (mul_nonneg (hη_bd i j ω).1 (sq_nonneg _)),
      mul_le_mul_of_nonneg_left (mul_le_mul (hη_bd i j ω).2
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgradj_bd j ω) 2)
        (sq_nonneg _) hMη_nn) (div_nonneg h1mβ_pos.le (by norm_num))⟩
    have hφ_int : Integrable φ volume :=
      Integrable.of_bound (hφ_meas.mono (ℱ.le t)).aestronglyMeasurable
        (((1 - β) / 4) * (M_η * B_grad ^ 2)) (ae_of_all volume fun ω ↦ by
          rw [Real.norm_of_nonneg (hφ_bd ω).1]; exact (hφ_bd ω).2)
    obtain ⟨hratio_int, hratio_le⟩ := integral_weighted_grad_sq_ratio_le ℱ g t i j
      ((hg_meas t i).measurable.mono (ℱ.le (t + 1)) le_rfl) (hg_bound t i) hφ_meas
      (mul_nonneg (div_nonneg h1mβ_pos.le (by norm_num)) (mul_nonneg hMη_nn (sq_nonneg _))) hφ_bd
    let ratio : Ω → ℝ := fun ω ↦ if σ2 ω = 0 then 0 else φ ω * ((g t i ω j) ^ 2 / σ2 ω)
    change Integrable ratio volume at hratio_int
    change ∫ ω, ratio ω ∂volume ≤ ∫ ω, φ ω ∂volume at hratio_le
    have hratio_nn : ∀ ω, 0 ≤ ratio ω := fun ω ↦ by
      dsimp only [ratio]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (hφ_bd ω).1
          (div_nonneg (sq_nonneg _) (adamCondSecondMoment_nonneg _ _ _ _ _ _))
    have hησ_ae := adamCondEtaHat_mul_sq_ae_le ℱ x₁ α β θ eps T Q_s Q_w g
      hT hα hβ0 hθ0 heps hγ hG t i j (hg_bound t i)
    have hAB : ∀ ω,
        |A ω| ≤ (1 - β) * Real.sqrt (adamC1 β θ T) / Real.sqrt (1 - θ₁) ∧
          |B ω| ≤ (1 - β) * Real.sqrt (adamC1 β θ T) / Real.sqrt (1 - θ₁) := fun ω ↦
      adam_decomp_coeff_abs_le ℱ x₁ α β θ eps T Q_s Q_w g hT hβ0 hβ1 hθ0 heps hγ t i j ω
    have h_term_le : ∀ (a_fn ra_fn C F_term : Ω → ℝ),
        Measurable F_term → Integrable ra_fn volume →
        (∀ ω, 0 ≤ ra_fn ω) →
        ∫ ω, ra_fn ω ∂volume ≤ ∫ ω, φ ω ∂volume →
        (∀ ω, σ2 ω ≠ 0 → ((1 - β) / 4) * a_fn ω ^ 2 = ra_fn ω) →
        (∀ ω, |C ω| ≤ (1 - β) * Real.sqrt (adamC1 β θ T) / Real.sqrt (1 - θ₁)) →
        (∀ᵐ ω ∂volume, σ2 ω = 0 → F_term ω = 0) →
        (∀ ω, σ2 ω ≠ 0 → |F_term ω| ≤
          a_fn ω *
          (Real.sqrt (ηhat ω) * σ ω * |C ω| *
            ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j)))) →
        Integrable F_term volume ∧
          ∫ ω, F_term ω ∂volume ≤ ∫ ω, φ ω ∂volume + K_c * ∫ ω, sg ω ∂volume := by
      intro a_fn ra_fn C F_term hF_meas hra_int hra_nn hra_le ha_sq hC_bd hF0_ae hF_prod
      have hub_int : Integrable (fun ω ↦ ra_fn ω + K_c * sg ω) volume :=
        hra_int.add (hsg_int.const_mul K_c)
      have hF_ae : ∀ᵐ ω ∂volume, ‖F_term ω‖ ≤ ra_fn ω + K_c * sg ω := by
        filter_upwards [hησ_ae, hF0_ae] with ω hησ hF0
        rw [Real.norm_eq_abs]
        rcases eq_or_ne (σ2 ω) 0 with hσ0 | hσne
        · rw [hF0 hσ0, abs_zero]
          exact add_nonneg (hra_nn ω)
            (mul_nonneg hKc_nn (div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg _))
              (hv_succ_pos i j ω).le))
        · have hσ2_pos : 0 < σ2 ω :=
            lt_of_le_of_ne (adamCondSecondMoment_nonneg _ _ _ _ _ _) hσne.symm
          have hσ_pos : 0 < σ ω := Real.sqrt_pos.mpr hσ2_pos
          set a := a_fn ω
          set b := Real.sqrt (ηhat ω) * σ ω * |C ω| *
            ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j))
          have hb_sq : (1 / (1 - β)) * b ^ 2 ≤ K_c * sg ω := by
            have hC_sq : |C ω| ^ 2 ≤ (1 - β) ^ 2 * adamC1 β θ T / (1 - θ₁) := by
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hC_bd ω) 2
              rw [div_pow, mul_pow, Real.sq_sqrt hc1_nn,
                Real.sq_sqrt h1mθ_pos.le] at h1
              exact h1
            have hb_eq : (1 / (1 - β)) * b ^ 2 =
                (1 / (1 - β)) * (ηhat ω * σ2 ω) * |C ω| ^ 2 * (1 - θ₁) * sg ω := by
              have hvpos' : 0 < (st ω (1 + t)).v i j := by
                rw [add_comm]; exact hv_succ_pos i j ω
              dsimp only [b, sg, ηhat]
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hη_bd i j ω).1,
                Real.sq_sqrt hσ2_pos.le, div_pow, mul_pow, sq_abs,
                Real.sq_sqrt (hv_succ_pos i j ω).le]
              field_simp [h1mβ_pos.ne', hσ2_pos.ne', hvpos'.ne']
              rw [sq_abs]
            have hsg_nn : 0 ≤ sg ω :=
              div_nonneg (mul_nonneg h1mθ_pos.le (sq_nonneg _)) (hv_succ_pos i j ω).le
            have h_coeff : (1 / (1 - β)) * (ηhat ω * σ2 ω) * |C ω| ^ 2 * (1 - θ₁) ≤ K_c := by
              have h1 : (1 / (1 - β)) * (ηhat ω * σ2 ω) * |C ω| ^ 2 * (1 - θ₁) ≤
                  (1 / (1 - β)) * (G * α / Real.sqrt θ) *
                    ((1 - β) ^ 2 * adamC1 β θ T / (1 - θ₁)) * (1 - θ₁) :=
                mul_le_mul_of_nonneg_right (mul_le_mul
                  (mul_le_mul_of_nonneg_left hησ (div_nonneg zero_le_one h1mβ_pos.le))
                  hC_sq (sq_nonneg _) (by positivity)) h1mθ_pos.le
              have h2 : (1 / (1 - β)) * (G * α / Real.sqrt θ) *
                    ((1 - β) ^ 2 * adamC1 β θ T / (1 - θ₁)) * (1 - θ₁) =
                  (1 - β) * K_c := by
                dsimp only [K_c]; field_simp [h1mβ_pos.ne', h1mθ_pos.ne']
              have h3 : (1 - β) * K_c ≤ 1 * K_c :=
                mul_le_mul_of_nonneg_right (by linarith) hKc_nn
              linarith
            rw [hb_eq]
            exact mul_le_mul_of_nonneg_right h_coeff hsg_nn
          have ham := am_gm_weighted_le (a := a) (b := b) h1mβ_pos
          have ha_eq := ha_sq ω hσne
          linarith [hF_prod ω hσne]
      have hF_int : Integrable F_term volume := hub_int.mono' hF_meas.aestronglyMeasurable hF_ae
      have hF_le : ∫ ω, F_term ω ∂volume ≤ ∫ ω, ra_fn ω ∂volume + K_c * ∫ ω, sg ω ∂volume := by
        have h1 : ∫ ω, F_term ω ∂volume ≤ ∫ ω, ra_fn ω + K_c * sg ω ∂volume :=
          integral_mono_ae hF_int hub_int (hF_ae.mono fun ω hω ↦ le_trans (le_abs_self _) hω)
        rwa [integral_add hra_int (hsg_int.const_mul K_c), integral_const_mul] at h1
      exact ⟨hF_int, hF_le.trans (by gcongr)⟩
    have hgrad_m : Measurable fun ω ↦ grad_t ω j :=
      (hgradj_meas j).measurable.mono (ℱ.le t) le_rfl
    have hη_m : Measurable ηhat := hη_meas.measurable.mono (ℱ.le t) le_rfl
    have hm_m : Measurable fun ω ↦ (st ω t).m i j := (hst_t.2.2.2.1 i j).mono (ℱ.le t) le_rfl
    have hvc_m : Measurable fun ω ↦ (st ω t).v i j := (hst_t.2.2.2.2 i j).mono (ℱ.le t) le_rfl
    have hvn_m : Measurable fun ω ↦ (st ω (t + 1)).v i j :=
      (hst_succ.2.2.2.2 i j).mono (ℱ.le (t + 1)) le_rfl
    have hσ2_m : Measurable σ2 :=
      (stronglyMeasurable_adamCondSecondMoment ℱ g t i j).measurable.mono (ℱ.le t) le_rfl
    have hvh_m : Measurable vhat :=
      (stronglyMeasurable_adamCondVHat ℱ x₁ α β θ eps T hQs_meas hQw_meas g t
        (fun k _ i' ↦ hg_meas k i') i j).measurable.mono (ℱ.le t) le_rfl
    have hA_m : Measurable A :=
      ((measurable_const.mul hm_m).div (hvn_m.sqrt.add (measurable_const.mul hvc_m).sqrt)).neg.sub
        ((measurable_const.mul hgj_meas).div (hvn_m.sqrt.add hvh_m.sqrt))
    have hB_m : Measurable B :=
      ((measurable_const.mul hσ2_m.sqrt).div (hvn_m.sqrt.add hvh_m.sqrt)).sub
        ((((measurable_const.mul hm_m).div (measurable_const.mul hvc_m).sqrt).mul
          ((measurable_const.mul hgj_meas).div
            (hvn_m.sqrt.add (measurable_const.mul hvc_m).sqrt))).mul
          ((measurable_const.mul hσ2_m.sqrt).div
            (hvh_m.sqrt.add (measurable_const.mul hvc_m).sqrt)))
    have ht2_m : Measurable t2 :=
      ((((hgrad_m.mul hη_m).mul hgj_meas).mul
        ((measurable_const.mul hgj_meas).div hvn_m.sqrt)).mul hA_m).neg
    have ht3_m : Measurable t3 :=
      ((((hgrad_m.mul hη_m).mul hσ2_m.sqrt).mul
        ((measurable_const.mul hgj_meas).div hvn_m.sqrt)).mul hB_m).neg
    obtain ⟨ht2_int, ht2_le⟩ := h_term_le
      (fun ω ↦ Real.sqrt (ηhat ω) * |grad_t ω j| * |g t i ω j| / σ ω) ratio A t2
      ht2_m hratio_int hratio_nn hratio_le
      (fun ω hσne ↦ by
        have hσ2_pos : 0 < σ2 ω :=
          lt_of_le_of_ne (adamCondSecondMoment_nonneg _ _ _ _ _ _) hσne.symm
        dsimp only [ratio, φ]
        split_ifs with hσ0
        · exact absurd hσ0 hσne
        · rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (hη_bd i j ω).1,
            sq_abs, sq_abs, Real.sq_sqrt hσ2_pos.le]
          ring)
      (fun ω ↦ (hAB ω).1)
      (by filter_upwards [grad_eq_zero_ae_of_condSecondMoment_zero ℱ g t i j hgj_sq_int]
            with ω hω hσ0; simp [t2, hω hσ0])
      (fun ω hσne ↦ by
        have hσ2_pos : 0 < σ2 ω :=
          lt_of_le_of_ne (adamCondSecondMoment_nonneg _ _ _ _ _ _) hσne.symm
        have hσ_pos : 0 < σ ω := Real.sqrt_pos.mpr hσ2_pos
        dsimp only [t2]
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_mul,
          abs_of_nonneg h1mθ_pos.le, abs_of_pos (Real.sqrt_pos.mpr (hv_succ_pos i j ω)),
          abs_of_nonneg (hη_bd i j ω).1]
        have h_eq :
            |grad_t ω j| * ηhat ω * |g t i ω j| *
                ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j)) * |A ω| =
              (Real.sqrt (ηhat ω) * |grad_t ω j| * |g t i ω j| / σ ω) *
              (Real.sqrt (ηhat ω) * σ ω * |A ω| *
                ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j))) := by
          have hηsq : Real.sqrt (ηhat ω) * Real.sqrt (ηhat ω) = ηhat ω :=
            Real.mul_self_sqrt (hη_bd i j ω).1
          calc
            |grad_t ω j| * ηhat ω * |g t i ω j| *
                ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j)) * |A ω|
                = |grad_t ω j| * (Real.sqrt (ηhat ω) * Real.sqrt (ηhat ω)) * |g t i ω j| *
                    ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j)) * |A ω| := by
                  rw [hηsq]
              _ = (Real.sqrt (ηhat ω) * |grad_t ω j| * |g t i ω j| / σ ω) *
                    (Real.sqrt (ηhat ω) * σ ω * |A ω| *
                      ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j))) := by
                  field_simp [hσ_pos.ne']
        exact le_of_eq h_eq)
    obtain ⟨ht3_int, ht3_le⟩ := h_term_le
      (fun ω ↦ Real.sqrt (ηhat ω) * |grad_t ω j|) φ B t3
      ht3_m hφ_int (fun ω ↦ (hφ_bd ω).1) le_rfl
      (fun ω _ ↦ by
        dsimp only [φ]
        rw [mul_pow, Real.sq_sqrt (hη_bd i j ω).1, sq_abs])
      (fun ω ↦ (hAB ω).2)
      (ae_of_all volume fun ω hσ0 ↦ by simp [t3, σ, hσ0])
      (fun ω _ ↦ by
        dsimp only [t3]
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_mul,
          abs_of_nonneg h1mθ_pos.le, abs_of_pos (Real.sqrt_pos.mpr (hv_succ_pos i j ω)),
          abs_of_nonneg (hη_bd i j ω).1, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h_eq :
            |grad_t ω j| * ηhat ω * σ ω *
                ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j)) * |B ω| =
              (Real.sqrt (ηhat ω) * |grad_t ω j|) *
              (Real.sqrt (ηhat ω) * σ ω * |B ω| *
                ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j))) := by
          have hηsq : Real.sqrt (ηhat ω) * Real.sqrt (ηhat ω) = ηhat ω :=
            Real.mul_self_sqrt (hη_bd i j ω).1
          calc
            |grad_t ω j| * ηhat ω * σ ω *
                ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j)) * |B ω|
                = |grad_t ω j| * (Real.sqrt (ηhat ω) * Real.sqrt (ηhat ω)) * σ ω *
                    ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j)) * |B ω| := by
                  rw [hηsq]
              _ = (Real.sqrt (ηhat ω) * |grad_t ω j|) *
                    (Real.sqrt (ηhat ω) * σ ω * |B ω| *
                      ((1 - θ₁) * |g t i ω j| / Real.sqrt ((st ω (t + 1)).v i j))) := by
                  ring
        exact le_of_eq h_eq)
    have hrem_eq : rem = fun ω ↦ -(1 - β) * t1 ω + t2 ω + t3 ω := by
      ext ω
      dsimp only [rem, t1, t2, t3]
      have hdecomp := adam_delta_cond_decomp ℱ x₁ α β θ eps T Q_s Q_w g hT hθ0 hθT heps t i j ω
      dsimp only at hdecomp
      linear_combination grad_t ω j * hdecomp
    have h12_int : Integrable (fun ω ↦ -(1 - β) * t1 ω + t2 ω) volume :=
      (ht1_int.const_mul (-(1 - β))).add ht2_int
    have hrem_int : Integrable rem volume := by
      rw [hrem_eq]; exact h12_int.add ht3_int
    refine ⟨hsg_int, hrem_int, ?_⟩
    have hint_rem : ∫ ω, rem ω ∂volume =
        -(1 - β) * ∫ ω, t1 ω ∂volume + ∫ ω, t2 ω ∂volume + ∫ ω, t3 ω ∂volume := by
      rw [show rem = fun ω ↦ (-(1 - β) * t1 ω + t2 ω) + t3 ω from hrem_eq,
        integral_add h12_int ht3_int, integral_add (ht1_int.const_mul (-(1 - β))) ht2_int,
        integral_const_mul]
    rw [hint_rem, ht1_eq]
    have hφ_eq : ∫ ω, φ ω ∂volume = ((1 - β) / 4) * ∫ ω, ηhat ω * (grad_t ω j) ^ 2 ∂volume := by
      dsimp only [φ]; rw [integral_const_mul]
    linarith
  let rem : Fin N → Fin d → Ω → ℝ := fun i j ω ↦
    grad_t ω j * (adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t i j +
      β * α₁ * (st ω t).m i j / Real.sqrt (θ₁ * (st ω t).v i j))
  let mom : Ω → ℝ := fun ω ↦
    if t = 0 then 0 else
      (β / Real.sqrt θ₁) * ⟪grad_t ω, adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω)
        (t - 1)⟫_ℝ
  have hinner_eq : (fun ω ↦ ⟪grad_t ω,
        adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t⟫_ℝ) =
      fun ω ↦ mom ω + (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, rem i j ω := by
    ext ω
    rw [adamDeltaBar_def, inner_smul_right, inner_sum]
    have hcoord_sum : (∑ i : Fin N, ⟪grad_t ω,
          adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t i⟫_ℝ) =
        ∑ i : Fin N, ∑ j : Fin d,
          grad_t ω j * adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial]; ring
    have hmom_sum : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d,
          grad_t ω j * (β * α₁ * (st ω t).m i j / Real.sqrt (θ₁ * (st ω t).v i j)) = - mom ω := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [mom, st]
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        simp only [mom, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
        rw [adamDeltaBar_def, inner_smul_right, inner_sum]
        rw [show -(β / Real.sqrt θ₁ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            ⟪grad_t ω, adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s i⟫_ℝ)) =
            (N : ℝ)⁻¹ * ∑ i : Fin N, (-(β / Real.sqrt θ₁) *
              ⟪grad_t ω, adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s i⟫_ℝ) by
          rw [← Finset.mul_sum]; ring]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, adamDelta_apply]
        have hv_pos : 0 < (st ω (s + 1)).v i j :=
          lt_of_lt_of_le (mul_pos (pow_pos hθ_pos _) heps) (hv_lb (s + 1) i j ω)
        rw [Real.sqrt_mul hθ_pos.le]
        dsimp only [α₁]; ring
    rw [hcoord_sum]
    have hrem_split : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, rem i j ω =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d,
          grad_t ω j * adamDelta x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t i j +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d,
          grad_t ω j * (β * α₁ * (st ω t).m i j / Real.sqrt (θ₁ * (st ω t).v i j)) := by
      simp_rw [rem, mul_add, Finset.sum_add_distrib, mul_add]
    rw [hrem_split, hmom_sum]
    ring
  have hmom_int : Integrable mom volume := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [mom]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      simp only [mom, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hst_s := measurable_efficientAdamState_lt ℱ x₁ α β θ eps T hQs_meas hQw_meas g
        (fun k _ i ↦ hg_meas k i) (Nat.le_succ s)
      have hm_Δs := measurable_adamDelta_lt x₁ α β θ eps T hQs_meas hQw_meas g
        (Nat.lt_of_succ_lt ht) (fun k _ i ↦ (hg_meas k i).measurable.mono (ℱ.le (k + 1)) le_rfl)
      have hm_Δbar_s : Measurable fun ω ↦
          adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s := by
        simp_rw [adamDeltaBar_def]
        exact Measurable.const_smul (Finset.measurable_sum Finset.univ fun i _ ↦ hm_Δs i)
          ((N : ℝ)⁻¹)
      have hm_in : Measurable fun ω ↦
          ⟪grad_t ω, adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s⟫_ℝ :=
        Continuous.measurable2 continuous_inner (hgrad_meas.measurable.mono (ℱ.le (s + 1)) le_rfl)
          hm_Δbar_s
      have hΔbar_s_bd : ∀ ω,
          ‖adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s‖ ≤
            Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)) := fun ω ↦
        norm_adamDeltaBar_le x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω)
          hT hβ0 hβ1 hθ0 heps.le hγ s
      have hint_in : Integrable (fun ω ↦
          ⟪grad_t ω, adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s⟫_ℝ) volume :=
        Integrable.of_bound hm_in.aestronglyMeasurable
          (B_grad * Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)))
          (ae_of_all volume fun ω ↦ le_trans (norm_inner_le_norm _ _)
            (mul_le_mul (hgrad_bd ω) (hΔbar_s_bd ω) (norm_nonneg _) hBg_nn))
      exact hint_in.const_mul (β / Real.sqrt θ₁)
  have hmom_le : ∫ ω, mom ω ∂volume ≤ if t = 0 then 0 else
      (β / Real.sqrt θ₁) * adamNotationMt volume F x₁ α β θ eps L δ_s δ_w T Q_s Q_w g (t - 1) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [mom]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      simp only [mom, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hβ0 (Real.sqrt_nonneg _))
      have hint_mt := integrable_mtTerm F x₁ α β θ eps L T g hL hF_lip hT hβ0 hβ1 hθ0 heps.le
        hγ hQs_meas hQw_meas hδs0 hδs1 hδs' hδw0 hδw1 hδw' s (Nat.lt_of_succ_lt ht)
        (fun k _ i ↦ (hg_meas k i).measurable.mono (ℱ.le (k + 1)) le_rfl)
        (fun l hl ω ↦ hQs_err l (lt_trans hl (Nat.lt_of_succ_lt ht)) ω)
        (fun l hl i ω ↦ hQw_err l (lt_trans hl (Nat.lt_of_succ_lt ht)) i ω)
        (fun l hl i ω ↦ hQw_norm l (lt_trans hl (Nat.lt_of_succ_lt ht)) i ω)
      have hint_in : Integrable (fun ω ↦
          ⟪grad_t ω, adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s⟫_ℝ) volume := by
        have hm_Δs := measurable_adamDelta_lt x₁ α β θ eps T hQs_meas hQw_meas g
          (Nat.lt_of_succ_lt ht) (fun k _ i ↦ (hg_meas k i).measurable.mono (ℱ.le (k + 1)) le_rfl)
        have hm_Δbar_s : Measurable fun ω ↦
            adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) s := by
          simp_rw [adamDeltaBar_def]
          exact Measurable.const_smul (Finset.measurable_sum Finset.univ fun i _ ↦ hm_Δs i)
            ((N : ℝ)⁻¹)
        exact Integrable.of_bound
          (Continuous.measurable2 continuous_inner
            (hgrad_meas.measurable.mono (ℱ.le (s + 1)) le_rfl)
            hm_Δbar_s).aestronglyMeasurable
          (B_grad * Real.sqrt ((d : ℝ) * α ^ 2 / ((1 - adamGamma β θ T) * θ)))
          (ae_of_all volume fun ω ↦ le_trans (norm_inner_le_norm _ _)
            (mul_le_mul (hgrad_bd ω)
              (norm_adamDeltaBar_le x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω)
                hT hβ0 hβ1 hθ0 heps.le hγ s)
              (norm_nonneg _) hBg_nn))
      exact integral_mono hint_in hint_mt fun ω ↦ pathwise_inner_grad_succ_delta_le F x₁ α β θ eps
        L T Q_s Q_w (fun m i' ↦ g m i' ω) hL hF_lip (by linarith) (by linarith) s
        (hQs_norm s (Nat.lt_of_succ_lt ht) ω) (hQw_norm s (Nat.lt_of_succ_lt ht) · ω)
  have hrem_sum_int : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, rem i j ω) volume :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hcoord i j).2.1).const_mul ((N : ℝ)⁻¹)
  have htot_eq : ∫ ω, ⟪gradient F (st ω t).x,
        adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t⟫_ℝ ∂volume =
      ∫ ω, mom ω ∂volume + (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, ∫ ω, rem i j ω ∂volume := by
    rw [show (fun ω ↦ ⟪gradient F (st ω t).x,
          adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun m i' ↦ g m i' ω) t⟫_ℝ) =
        fun ω ↦ mom ω + (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, rem i j ω from hinner_eq,
      integral_add hmom_int hrem_sum_int, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (hcoord i j).2.1]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum Finset.univ fun j _ ↦ (hcoord i j).2.1
  have hsum_le : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, ∫ ω, rem i j ω ∂volume ≤
      -((1 - β) / (2 * (N : ℝ))) * ∑ i : Fin N, ∫ ω,
        weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
          (grad_t ω) ∂volume +
      (2 * K_c) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ∑ j : Fin d,
        (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j ∂volume) := by
    have h1 : ∑ i : Fin N, ∑ j : Fin d, ∫ ω, rem i j ω ∂volume ≤
        ∑ i : Fin N, ∑ j : Fin d,
          (-((1 - β) / 2) * ∫ ω,
              adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω * (grad_t ω j) ^ 2 ∂volume +
            (2 * K_c) * ∫ ω, (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j ∂volume) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hcoord i j).2.2
    have h2 : ∀ i : Fin N,
        (∑ j : Fin d, ∫ ω,
            adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω * (grad_t ω j) ^ 2 ∂volume) =
          ∫ ω, weightedSqNorm (fun j ↦ adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω)
            (grad_t ω) ∂volume := fun i ↦ by
      have hint_j : ∀ j : Fin d, Integrable (fun ω ↦
          adamCondEtaHat ℱ x₁ α β θ eps T Q_s Q_w g t i j ω * (grad_t ω j) ^ 2) volume := fun j ↦
        Integrable.of_bound
          (((stronglyMeasurable_adamCondEtaHat ℱ x₁ α β θ eps T hQs_meas hQw_meas g t
            (fun k _ i' ↦ hg_meas k i') i j).measurable.mono (ℱ.le t) le_rfl).mul
            (((hgradj_meas j).pow 2).measurable.mono (ℱ.le t) le_rfl)).aestronglyMeasurable
          (M_η * B_grad ^ 2) (ae_of_all volume fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hη_bd i j ω).1 (sq_nonneg _))]
            exact mul_le_mul (hη_bd i j ω).2
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgradj_bd j ω) 2)
              (sq_nonneg _) hMη_nn)
      rw [← integral_finsetSum _ fun j _ ↦ hint_j j]
      exact integral_congr_ae (ae_of_all volume fun ω ↦ (weightedSqNorm_def _ _).symm)
    have h3 : ∀ i : Fin N,
        (∑ j : Fin d, ∫ ω, (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j ∂volume) =
          ∫ ω, ∑ j : Fin d,
            (1 - θ₁) * (g t i ω j) ^ 2 / (st ω (t + 1)).v i j ∂volume := fun i ↦
      (integral_finsetSum _ fun j _ ↦ (hcoord i j).1).symm
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
    have hcoeff : (N : ℝ)⁻¹ * -((1 - β) / 2) = -((1 - β) / (2 * (N : ℝ))) := by ring
    rw [mul_add, ← mul_assoc, hcoeff, mul_left_comm (N : ℝ)⁻¹ (2 * K_c)] at h4
    exact h4
  dsimp only [θ₁, K_c, st, grad_t] at htot_eq hmom_le hsum_le ⊢
  change ∫ ω, ⟪gradient F (efficientAdamRun x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t).x,
      adamDeltaBar x₁ α β θ eps T Q_s Q_w (fun k i' ↦ g k i' ω) t⟫_ℝ ∂volume =
    ∫ ω, mom ω ∂volume + (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin d, ∫ ω, rem i j ω ∂volume at htot_eq
  have hkc_assoc :
      2 * (adamC1 β θ T * G * α / Real.sqrt θ) = 2 * adamC1 β θ T * G * α / Real.sqrt θ := by
    ring
  rw [hkc_assoc] at hsum_le
  linarith

end Papers.arxiv_2205_14473

