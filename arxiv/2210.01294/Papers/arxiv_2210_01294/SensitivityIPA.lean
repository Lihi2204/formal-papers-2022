module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Hall, Sean B. Andersson, Christos G.
   Cassandras, "Optimal Persistent Monitoring of Mobile Targets in One Dimension",
   arXiv:2210.01294, https://arxiv.org/abs/2210.01294. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01294.Defs
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Infinitesimal Perturbation Analysis (IPA): Cost Gradient and Uncertainty Sensitivity

Formalizes the parameterization-independent Infinitesimal Perturbation Analysis (IPA) equations
from Section V (`sections/optimization.tex:1-36`) of `arXiv:2210.01294v1`:
1. Telescoping Leibniz differentiation of the finite-horizon average uncertainty cost across
   moving hybrid event times (`leibniz_integral_moving_events`, `leibniz_cost_moving_events`).
2. Hybrid state and uncertainty sensitivity jump equations and inter-event ODEs
   (`ipa_state_boundary_jump`, `ipa_uncertainty_rate_hasDerivAt`, `ipa_uncertainty_ode`,
   `ipa_uncertainty_cont_of_pos`, `ipa_uncertainty_reset`).

Mode-specific IPA sensitivity equations for the optimal and practical parameterizations live in
`Papers.arxiv_2210_01294.ParamSensitivity`, and the simplex projected steepest-descent direction
subproblem (Quadratic Program (21a)–(21c)) and Section V witness live in
`Papers.arxiv_2210_01294.SimplexDescent`.

## Main declarations
- `Papers.arxiv_2210_01294.leibniz_integral_moving_events`: single-target cost gradient formula
  over moving event intervals with telescopic boundary cancellation.
- `Papers.arxiv_2210_01294.leibniz_cost_moving_events`: multi-target double-sum cost gradient
  formula (`sections/optimization.tex:5-7`).
- `Papers.arxiv_2210_01294.ipa_state_boundary_jump`: hybrid sensitivity jump equation
  `x'(τ_k^+) = x'(τ_k^-) + (f_{k-1}(τ_k^-) - f_k(τ_k^+)) τ'_k` (Eqs. (16), (20)).
- `Papers.arxiv_2210_01294.ipa_uncertainty_rate_hasDerivAt`: active-sensing drift derivative.
- `Papers.arxiv_2210_01294.ipa_uncertainty_ode`: active-sensing uncertainty sensitivity ODE
  (Eq. (17)).
- `Papers.arxiv_2210_01294.ipa_uncertainty_cont_of_pos`: continuity of `dR_i` when `R_i(τ_k) > 0`
  (Eq. (18)).
- `Papers.arxiv_2210_01294.ipa_uncertainty_reset`: reset `dR_i(τ_k^+) = 0` when `R_i(τ_k) = 0`
  (Eq. (18)).

## Source correspondence
- Section V, Eqs. (15)–(20) (`sections/optimization.tex:1-36`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set Filter Topology

/-! ### 1. Leibniz Cost Derivative Identity Across Moving Events -/

private lemma fin_sum_sub_telescoping {K : ℕ} (g : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (g k.succ - g k.castSucc) = g (Fin.last K) - g 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j ↦ g j.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero, Fin.succ_last] at h1 ⊢
    linarith

/-- Telescoping Leibniz differentiation of the piecewise-smooth average cost across moving event
times `0 = τ_0(θ) ≤ τ_1(θ) ≤ ⋯ ≤ τ_K(θ) = T`: when `R` is continuous across each interior event
`τ_k(θ₀)`, the moving-boundary terms `(R(τ_k^-) - R(τ_k^+)) τ'_k` cancel telescopically. -/
theorem leibniz_integral_moving_events {K : ℕ} {T δ θ₀ : ℝ} (hδ : 0 < δ)
    {τ : Fin (K + 1) → ℝ → ℝ} {dτ : Fin (K + 1) → ℝ}
    (hτ0 : ∀ θ, τ 0 θ = 0) (hτK : ∀ θ, τ (Fin.last K) θ = T)
    (hτ_mem : ∀ k : Fin (K + 1), ∀ᶠ θ in 𝓝 θ₀, τ k θ ∈ Icc (0 : ℝ) T)
    (hτ_deriv : ∀ k : Fin (K + 1), HasDerivAt (τ k) (dτ k) θ₀)
    {R_seg dR_seg : Fin K → ℝ → ℝ → ℝ}
    (hR_cont : ∀ k : Fin K,
      ContinuousOn (Function.uncurry fun t θ ↦ R_seg k θ t)
        (Icc (0 : ℝ) T ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hdR_cont : ∀ k : Fin K,
      ContinuousOn (Function.uncurry fun t θ ↦ dR_seg k θ t)
        (Icc (0 : ℝ) T ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hR_deriv : ∀ k : Fin K, ∀ t ∈ Icc (0 : ℝ) T, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ R_seg k η t) (dR_seg k θ t) θ)
    (hcont_event : ∀ (k : Fin K) (hk : k.1 + 1 < K),
      R_seg k θ₀ (τ k.succ θ₀) =
        R_seg ⟨k.1 + 1, hk⟩ θ₀ (τ (⟨k.1 + 1, hk⟩ : Fin K).castSucc θ₀)) :
    HasDerivAt
      (fun θ ↦ (1 / T) * ∑ k : Fin K, ∫ t in (τ k.castSucc θ)..(τ k.succ θ), R_seg k θ t)
      ((1 / T) * ∑ k : Fin K, ∫ t in (τ k.castSucc θ₀)..(τ k.succ θ₀), dR_seg k θ₀ t) θ₀ := by
  have hdτ0 : dτ 0 = 0 :=
    (hτ_deriv 0).unique ((hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hτ0))
  have hdτK : dτ (Fin.last K) = 0 :=
    (hτ_deriv (Fin.last K)).unique ((hasDerivAt_const θ₀ T).congr_of_eventuallyEq
      (Eventually.of_forall hτK))
  have hsum :
      HasDerivAt (fun θ ↦ ∑ k : Fin K, ∫ t in (τ k.castSucc θ)..(τ k.succ θ), R_seg k θ t)
        (∑ k : Fin K,
          (R_seg k θ₀ (τ k.succ θ₀) * dτ k.succ - R_seg k θ₀ (τ k.castSucc θ₀) * dτ k.castSucc +
            ∫ t in (τ k.castSucc θ₀)..(τ k.succ θ₀), dR_seg k θ₀ t)) θ₀ :=
    HasDerivAt.fun_sum fun k _ ↦
      intervalIntegral.hasDerivAt_integral_of_continuousOn hδ (hR_cont k) (hdR_cont k)
        (hR_deriv k) (hτ_mem k.castSucc) (hτ_mem k.succ)
        (hτ_deriv k.castSucc) (hτ_deriv k.succ)
  let R_node : Fin (K + 1) → ℝ := fun j ↦
    if h : j.1 < K then R_seg ⟨j.1, h⟩ θ₀ (τ j θ₀)
    else if hK : 0 < K then R_seg ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ θ₀ (τ j θ₀)
    else 0
  have hnode_cast : ∀ k : Fin K, R_node k.castSucc = R_seg k θ₀ (τ k.castSucc θ₀) := by
    intro k; dsimp [R_node]; split_ifs with h
    · rfl
    all_goals exact absurd k.2 h
  have hnode_succ : ∀ k : Fin K, R_node k.succ = R_seg k θ₀ (τ k.succ θ₀) := by
    intro k; dsimp [R_node]; split_ifs with hk hK_pos
    · exact (hcont_event k hk).symm
    · have hk_eq : k.1 + 1 = K := Nat.le_antisymm k.2 (Nat.not_lt.mp hk)
      have hidx : (⟨K - 1, Nat.sub_lt hK_pos zero_lt_one⟩ : Fin K) = k := by
        ext; exact Nat.sub_eq_of_eq_add hk_eq.symm
      rw [hidx]
    · exact absurd (Nat.zero_lt_of_lt k.2) hK_pos
  have htele :
      (∑ k : Fin K,
        (R_seg k θ₀ (τ k.succ θ₀) * dτ k.succ - R_seg k θ₀ (τ k.castSucc θ₀) * dτ k.castSucc)) =
        0 := by
    have hrew :
        (∑ k : Fin K,
          (R_seg k θ₀ (τ k.succ θ₀) * dτ k.succ - R_seg k θ₀ (τ k.castSucc θ₀) * dτ k.castSucc)) =
        ∑ k : Fin K, (R_node k.succ * dτ k.succ - R_node k.castSucc * dτ k.castSucc) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hnode_succ k, hnode_cast k]
    rw [hrew, fin_sum_sub_telescoping (fun j ↦ R_node j * dτ j), hdτK, hdτ0]
    ring
  refine (hsum.const_mul (1 / T)).congr_deriv ?_
  rw [Finset.sum_add_distrib, htele, zero_add]

/-- Multi-target Leibniz differentiation of the finite-horizon average uncertainty cost across
moving hybrid event times `0 = τ_0(θ) ≤ τ_1(θ) ≤ ⋯ ≤ τ_K(θ) = T`: summing the single-target
telescoping formula over all `M` targets yields the double-sum cost gradient formula. -/
theorem leibniz_cost_moving_events {M K : ℕ} {T δ θ₀ : ℝ} (hδ : 0 < δ)
    {τ : Fin (K + 1) → ℝ → ℝ} {dτ : Fin (K + 1) → ℝ}
    (hτ0 : ∀ θ, τ 0 θ = 0) (hτK : ∀ θ, τ (Fin.last K) θ = T)
    (hτ_mem : ∀ k : Fin (K + 1), ∀ᶠ θ in 𝓝 θ₀, τ k θ ∈ Icc (0 : ℝ) T)
    (hτ_deriv : ∀ k : Fin (K + 1), HasDerivAt (τ k) (dτ k) θ₀)
    {R_seg dR_seg : Fin M → Fin K → ℝ → ℝ → ℝ}
    (hR_cont : ∀ i : Fin M, ∀ k : Fin K,
      ContinuousOn (Function.uncurry fun t θ ↦ R_seg i k θ t)
        (Icc (0 : ℝ) T ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hdR_cont : ∀ i : Fin M, ∀ k : Fin K,
      ContinuousOn (Function.uncurry fun t θ ↦ dR_seg i k θ t)
        (Icc (0 : ℝ) T ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hR_deriv : ∀ i : Fin M, ∀ k : Fin K, ∀ t ∈ Icc (0 : ℝ) T, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ R_seg i k η t) (dR_seg i k θ t) θ)
    (hcont_event : ∀ (i : Fin M) (k : Fin K) (hk : k.1 + 1 < K),
      R_seg i k θ₀ (τ k.succ θ₀) =
        R_seg i ⟨k.1 + 1, hk⟩ θ₀ (τ (⟨k.1 + 1, hk⟩ : Fin K).castSucc θ₀)) :
    HasDerivAt
      (fun θ ↦ (1 / T) * ∑ i : Fin M, ∑ k : Fin K,
        ∫ t in (τ k.castSucc θ)..(τ k.succ θ), R_seg i k θ t)
      ((1 / T) * ∑ i : Fin M, ∑ k : Fin K,
        ∫ t in (τ k.castSucc θ₀)..(τ k.succ θ₀), dR_seg i k θ₀ t) θ₀ := by
  have hsum :
      HasDerivAt
        (fun θ ↦ ∑ i : Fin M, (1 / T) * ∑ k : Fin K,
          ∫ t in (τ k.castSucc θ)..(τ k.succ θ), R_seg i k θ t)
        (∑ i : Fin M, (1 / T) * ∑ k : Fin K,
          ∫ t in (τ k.castSucc θ₀)..(τ k.succ θ₀), dR_seg i k θ₀ t) θ₀ :=
    HasDerivAt.fun_sum fun i _ ↦
      leibniz_integral_moving_events hδ hτ0 hτK hτ_mem hτ_deriv
        (hR_cont i) (hdR_cont i) (hR_deriv i) (hcont_event i)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
  · rw [Finset.mul_sum]
  · rw [Finset.mul_sum]

/-! ### 2. IPA State and Uncertainty Sensitivity Equations (Eqs. (15)–(20)) -/

/-- Hybrid state boundary jump condition at a moving event `τ(θ)` (Eqs. (16), (20)):
`x'(τ^+) = x'(τ^-) + (f_left(τ^-) - f_right(τ^+)) τ'`. -/
theorem ipa_state_boundary_jump {x_left x_right : ℝ → ℝ → ℝ} {τ : ℝ → ℝ}
    {θ₀ dτ dx_left f_left dx_right f_right : ℝ}
    (hx_left_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ x_left θ t) (τ θ₀, θ₀))
    (hx_right_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ x_right θ t) (τ θ₀, θ₀))
    (hf_left : HasDerivAt (fun t ↦ x_left θ₀ t) f_left (τ θ₀))
    (hdx_left : HasDerivAt (fun θ ↦ x_left θ (τ θ₀)) dx_left θ₀)
    (hf_right : HasDerivAt (fun t ↦ x_right θ₀ t) f_right (τ θ₀))
    (hdx_right : HasDerivAt (fun θ ↦ x_right θ (τ θ₀)) dx_right θ₀)
    (hτ : HasDerivAt τ dτ θ₀)
    (hcont : ∀ᶠ θ in 𝓝 θ₀, x_left θ (τ θ) = x_right θ (τ θ)) :
    dx_right = dx_left + (f_left - f_right) * dτ := by
  have h1 := hasDerivAt_comp_moving_interface hx_left_diff hf_left hdx_left hτ
  have h2 := (hasDerivAt_comp_moving_interface hx_right_diff hf_right hdx_right hτ)
    |>.congr_of_eventuallyEq hcont
  linarith [h1.unique h2]

private lemma abs_sub_const_hasDerivAt {ϑ₀ x₀ : ℝ} (hne : ϑ₀ - x₀ ≠ 0) :
    HasDerivAt (fun x ↦ |ϑ₀ - x|) (-Real.sign (ϑ₀ - x₀)) x₀ := by
  rcases lt_trichotomy (ϑ₀ - x₀) 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, neg_neg]
    have hd : HasDerivAt (fun x ↦ x - ϑ₀) 1 x₀ := (hasDerivAt_id x₀).sub_const ϑ₀
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (sub_neg.mp hlt)] with x hx
    rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
  · exact absurd heq hne
  · rw [Real.sign_of_pos hgt]
    have hd : HasDerivAt (fun x ↦ ϑ₀ - x) (-1) x₀ :=
      ((hasDerivAt_const x₀ ϑ₀).fun_sub (hasDerivAt_id x₀)).congr_deriv (by ring)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (sub_pos.mp hgt)] with x hx
    rw [abs_of_pos (sub_pos.mpr hx)]

private lemma monitoringFun_hasDerivAt_active {N : ℕ} {r : Fin N → ℝ} {j : Fin N}
    (hr : 0 < r j) {ϑᵢ x₀ : ℝ} (hpos : 0 < |ϑᵢ - x₀|) (hlt : |ϑᵢ - x₀| < r j) :
    HasDerivAt (fun x ↦ monitoringFun r j ϑᵢ x) (Real.sign (ϑᵢ - x₀) / r j) x₀ := by
  have hlin : HasDerivAt (fun x ↦ 1 - |ϑᵢ - x| / r j) (Real.sign (ϑᵢ - x₀) / r j) x₀ :=
    ((hasDerivAt_const x₀ (1 : ℝ)).fun_sub
      ((abs_sub_const_hasDerivAt (abs_pos.mp hpos)).div_const (r j))).congr_deriv (by ring)
  have hpos_val : 0 < 1 - |ϑᵢ - x₀| / r j := by
    have hdiv : |ϑᵢ - x₀| / r j < 1 := (div_lt_one hr).mpr hlt
    linarith
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [hlin.continuousAt.eventually (eventually_gt_nhds hpos_val)] with x hx
  rw [monitoringFun_def, max_eq_right hx.le]

/-- Parametric derivative of the unconstrained uncertainty drift rate `c_i = A_i - B_i P(ϑ_i, s)`
with respect to agent `j`'s position on the active sensing interior `0 < |ϑ_i - s_j| < r_j`. -/
theorem ipa_uncertainty_rate_hasDerivAt {N M : ℕ} (A B : Fin M → ℝ) {r : Fin N → ℝ}
    {j : Fin N} (hr : 0 < r j) (i : Fin M) (ϑᵢ : ℝ) (s : Fin N → ℝ)
    {s_traj : ℝ → ℝ} {θ₀ dsⱼ : ℝ} (hs₀ : s_traj θ₀ = s j)
    (hpos : 0 < |ϑᵢ - s j|) (hlt : |ϑᵢ - s j| < r j)
    (hs_deriv : HasDerivAt s_traj dsⱼ θ₀) :
    HasDerivAt (fun θ ↦ uncertaintyRate A B r (fun _ _ ↦ ϑᵢ)
        (fun ℓ _ ↦ Function.update s j (s_traj θ) ℓ) i 0)
      (-B i * (Real.sign (ϑᵢ - s j) / r j) *
        (∏ ℓ ∈ Finset.univ.erase j, (1 - monitoringFun r ℓ ϑᵢ (s ℓ))) * dsⱼ) θ₀ := by
  let P_other : ℝ := ∏ ℓ ∈ Finset.univ.erase j, (1 - monitoringFun r ℓ ϑᵢ (s ℓ))
  have h1 : HasDerivAt (fun x ↦ monitoringFun r j ϑᵢ x)
      (Real.sign (ϑᵢ - s_traj θ₀) / r j) (s_traj θ₀) := by
    rw [hs₀]; exact monitoringFun_hasDerivAt_active hr hpos hlt
  have hp_comp : HasDerivAt (fun θ ↦ monitoringFun r j ϑᵢ (s_traj θ))
      ((Real.sign (ϑᵢ - s j) / r j) * dsⱼ) θ₀ := by
    have hc : HasDerivAt ((fun x ↦ monitoringFun r j ϑᵢ x) ∘ s_traj)
        ((Real.sign (ϑᵢ - s_traj θ₀) / r j) * dsⱼ) θ₀ := h1.comp θ₀ hs_deriv
    rw [hs₀] at hc; exact hc
  have hprod_eq : ∀ θ,
      (∏ ℓ : Fin N, (1 - monitoringFun r ℓ ϑᵢ (Function.update s j (s_traj θ) ℓ))) =
        (1 - monitoringFun r j ϑᵢ (s_traj θ)) * P_other := by
    intro θ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun ℓ hℓ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
  have h1m : HasDerivAt (fun θ ↦ 1 - monitoringFun r j ϑᵢ (s_traj θ))
      (-((Real.sign (ϑᵢ - s j) / r j) * dsⱼ)) θ₀ :=
    ((hasDerivAt_const θ₀ (1 : ℝ)).fun_sub hp_comp).congr_deriv (by ring)
  have hd : HasDerivAt (fun θ ↦ A i - B i * (1 - (1 - monitoringFun r j ϑᵢ (s_traj θ)) * P_other))
      (-B i * (Real.sign (ϑᵢ - s j) / r j) * P_other * dsⱼ) θ₀ :=
    ((hasDerivAt_const θ₀ (A i)).fun_sub
      (((hasDerivAt_const θ₀ (1 : ℝ)).fun_sub (h1m.mul_const P_other)).const_mul (B i))).congr_deriv
      (by ring)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [uncertaintyRate_def, jointMonitoring_def, hprod_eq θ]

private lemma continuousOn_finset_prod_box {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (S : Finset ι) (f : ι → X → Y → ℝ) {s : Set X} {t : Set Y}
    (hf : ∀ j ∈ S, ContinuousOn (Function.uncurry (f j)) (s ×ˢ t)) :
    ContinuousOn (Function.uncurry fun x y ↦ ∏ j ∈ S, f j x y) (s ×ˢ t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact (continuousOn_const : ContinuousOn (fun _ : X × Y ↦ (1 : ℝ)) (s ×ˢ t)).congr
      fun p _ ↦ Finset.prod_empty (f := fun j ↦ f j p.1 p.2)
  | @insert a S ha ih =>
    have hmul : ContinuousOn
        (Function.uncurry fun x y ↦ f a x y * ∏ j ∈ S, f j x y) (s ×ˢ t) :=
      (hf a (Finset.mem_insert_self a S)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact hmul.congr fun p _ ↦ Finset.prod_insert (f := fun j ↦ f j p.1 p.2) ha

private lemma continuousOn_sign_of_ne_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {s : Set X} (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    ContinuousOn (fun x ↦ Real.sign (f x)) s := by
  intro x hx
  rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
  · have hev : ∀ᶠ y in nhdsWithin x s, Real.sign (f y) = -1 := by
      filter_upwards [(hf x hx).eventually (eventually_lt_nhds hlt)] with y hy
      exact Real.sign_of_neg hy
    have hc : ContinuousWithinAt (fun _ : X ↦ (-1 : ℝ)) s x := continuousWithinAt_const
    exact hc.congr_of_eventuallyEq hev (Real.sign_of_neg hlt)
  · have hev : ∀ᶠ y in nhdsWithin x s, Real.sign (f y) = 1 := by
      filter_upwards [(hf x hx).eventually (eventually_gt_nhds hgt)] with y hy
      exact Real.sign_of_pos hy
    have hc : ContinuousWithinAt (fun _ : X ↦ (1 : ℝ)) s x := continuousWithinAt_const
    exact hc.congr_of_eventuallyEq hev (Real.sign_of_pos hgt)

private lemma continuous_finset_prod_aux {X : Type*} [TopologicalSpace X] {ι : Type*}
    (S : Finset ι) (f : ι → X → ℝ) (hf : ∀ j ∈ S, Continuous (f j)) :
    Continuous (fun x ↦ ∏ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ih =>
    have hmul : Continuous (fun x ↦ f a x * ∏ j ∈ S, f j x) :=
      (hf a (Finset.mem_insert_self a S)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact hmul.congr fun x ↦ (Finset.prod_insert (f := fun j ↦ f j x) ha).symm

private lemma hasDerivAt_integral_box_rhs {F Ft : ℝ → ℝ → ℝ} {t₀ t₁ δ θ₀ t : ℝ}
    (hδ : 0 < δ) (ht : t ∈ Ioo t₀ t₁)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hF_deriv : ∀ u ∈ Icc t₀ t₁, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ F u η) (Ft u θ) θ)
    {φ : ℝ → ℝ} (hφ : ∀ σ ∈ Icc t₀ t₁,
      HasDerivAt (fun θ ↦ ∫ u in t₀..σ, F u θ) (φ σ) θ₀) :
    HasDerivAt φ (Ft t θ₀) t := by
  have ht_Icc : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
  have ht₀_Icc : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 (le_of_lt (lt_trans ht.1 ht.2))
  have hθ₀_Icc : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hφ_eq : ∀ σ ∈ Icc t₀ t₁, φ σ = ∫ u in t₀..σ, Ft u θ₀ := by
    intro σ hσ
    have hint := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF_cont hFt_cont
      hF_deriv (Eventually.of_forall fun _ ↦ ht₀_Icc) (Eventually.of_forall fun _ ↦ hσ)
      (hasDerivAt_const θ₀ t₀) (hasDerivAt_const θ₀ σ)
    have huniq := (hφ σ hσ).unique hint
    linarith
  have hFt_slice : ContinuousOn (fun u ↦ Ft u θ₀) (Icc t₀ t₁) :=
    intervalIntegral.continuousOn_slice_left hFt_cont hθ₀_Icc
  have hint_t : IntervalIntegrable (fun u ↦ Ft u θ₀) volume t₀ t :=
    (hFt_slice.mono (Icc_subset_Icc le_rfl (le_of_lt ht.2))).intervalIntegrable_of_Icc
      (le_of_lt ht.1)
  have hmeas_t : StronglyMeasurableAtFilter (fun u ↦ Ft u θ₀) (nhds t) volume :=
    (hFt_slice.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hcont_t : ContinuousAt (fun u ↦ Ft u θ₀) t :=
    (hFt_slice t ht_Icc).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hftc := intervalIntegral.integral_hasDerivAt_right hint_t hmeas_t hcont_t
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with σ hσ
  exact hφ_eq σ (Ioo_subset_Icc_self hσ)

/-- Inter-event uncertainty sensitivity ODE (Eq. (17)): on the active sensing interior
`0 < |ϑ_i(σ) - s_j(θ, σ)| < r_j`, differentiating the integral equation for `R_i(θ, τ)` with
respect to `θ` and `τ` yields
`d/dt (∂ R_i / ∂ θ_j) = -B_i (sign(ϑ_i - s_j) / r_j) (∏_{ℓ ≠ j} (1 - p_{iℓ})) ∂ s_j / ∂ θ_j`. -/
theorem ipa_uncertainty_ode {N M : ℕ} (A B : Fin M → ℝ) {r : Fin N → ℝ}
    {j : Fin N} (hr : 0 < r j) (i : Fin M) (ϑ : Fin M → ℝ → ℝ)
    (s : Fin N → ℝ → ℝ) (s_j : ℝ → ℝ → ℝ) (ds_j : ℝ → ℝ → ℝ)
    (R_i : ℝ → ℝ → ℝ) (dR_i : ℝ → ℝ) {t₀ t₁ δ θ₀ dR₀ t : ℝ}
    (hδ : 0 < δ) (ht : t ∈ Ioo t₀ t₁)
    (hϑ_cont : ∀ m, Continuous (ϑ m))
    (hs_cont : ∀ m, Continuous (s m))
    (hsj_cont : ContinuousOn (Function.uncurry fun σ θ ↦ s_j θ σ)
      (Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hdsj_cont : ContinuousOn (Function.uncurry fun σ θ ↦ ds_j θ σ)
      (Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hsj_deriv : ∀ σ ∈ Icc t₀ t₁, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ s_j η σ) (ds_j θ σ) θ)
    (hactive : ∀ σ ∈ Icc t₀ t₁, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      0 < |ϑ i σ - s_j θ σ| ∧ |ϑ i σ - s_j θ σ| < r j)
    (hs₀ : ∀ σ ∈ Icc t₀ t₁, s_j θ₀ σ = s j σ)
    (hR₀ : HasDerivAt (fun θ ↦ R_i θ t₀) dR₀ θ₀)
    (hR_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ R_i θ τ) (dR_i τ) θ₀)
    (hR_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ τ ∈ Icc t₀ t₁,
      R_i θ τ = R_i θ t₀ + ∫ σ in t₀..τ,
        uncertaintyRate A B r ϑ
          (fun ℓ u ↦ Function.update (fun m ↦ s m u) j (s_j θ u) ℓ) i σ) :
    HasDerivAt dR_i
      (-B i * (Real.sign (ϑ i t - s j t) / r j) *
        (∏ ℓ ∈ Finset.univ.erase j, (1 - monitoringFun r ℓ (ϑ i t) (s ℓ t))) *
        ds_j θ₀ t) t := by
  let Bbox : Set (ℝ × ℝ) := Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)
  let s_upd : ℝ → Fin N → ℝ → ℝ := fun θ ℓ u ↦ Function.update (fun m ↦ s m u) j (s_j θ u) ℓ
  let F : ℝ → ℝ → ℝ := fun σ θ ↦ uncertaintyRate A B r ϑ (s_upd θ) i σ
  let P_other : ℝ → ℝ := fun σ ↦
    ∏ ℓ ∈ Finset.univ.erase j, (1 - monitoringFun r ℓ (ϑ i σ) (s ℓ σ))
  let Ft : ℝ → ℝ → ℝ := fun σ θ ↦
    -B i * (Real.sign (ϑ i σ - s_j θ σ) / r j) * P_other σ * ds_j θ σ
  have hs_upd_cont : ∀ ℓ : Fin N,
      ContinuousOn (Function.uncurry fun σ θ ↦ s_upd θ ℓ σ) Bbox := by
    intro ℓ
    by_cases hℓ : ℓ = j
    · subst hℓ
      refine hsj_cont.congr fun p _ ↦ ?_
      simp [s_upd]
    · have hcont_ℓ : ContinuousOn (Function.uncurry fun σ (_ : ℝ) ↦ s ℓ σ) Bbox :=
        (hs_cont ℓ).continuousOn.comp continuousOn_fst fun _ h ↦ h.1
      refine hcont_ℓ.congr fun p _ ↦ ?_
      simp [s_upd, Function.update_of_ne hℓ]
  have hϑ_box : ContinuousOn (Function.uncurry fun σ (_ : ℝ) ↦ ϑ i σ) Bbox :=
    (hϑ_cont i).continuousOn.comp continuousOn_fst fun _ h ↦ h.1
  have hF_cont : ContinuousOn (Function.uncurry F) Bbox := by
    have hprod : ContinuousOn (Function.uncurry fun σ θ ↦
        ∏ ℓ : Fin N, (1 - monitoringFun r ℓ (ϑ i σ) (s_upd θ ℓ σ))) Bbox := by
      refine continuousOn_finset_prod_box Finset.univ _ fun ℓ _ ↦ ?_
      refine continuousOn_const.sub (ContinuousOn.sup continuousOn_const
        (continuousOn_const.sub ?_))
      exact (hϑ_box.sub (hs_upd_cont ℓ)).abs.div_const (r ℓ)
    have hfull : ContinuousOn (Function.uncurry fun σ θ ↦
        A i - B i * (1 - ∏ ℓ : Fin N, (1 - monitoringFun r ℓ (ϑ i σ) (s_upd θ ℓ σ)))) Bbox :=
      continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub hprod))
    refine hfull.congr fun p _ ↦ ?_
    simp [F, uncertaintyRate_def, jointMonitoring_def]
  have hsign_cont : ContinuousOn
      (Function.uncurry fun σ θ ↦ Real.sign (ϑ i σ - s_j θ σ)) Bbox :=
    continuousOn_sign_of_ne_zero (hϑ_box.sub hsj_cont) fun p hp ↦
      abs_pos.mp (hactive p.1 hp.1 p.2 hp.2).1
  have hP_cont : Continuous P_other := by
    refine continuous_finset_prod_aux (Finset.univ.erase j) _ fun ℓ _ ↦ ?_
    refine continuous_const.sub (Continuous.max continuous_const (continuous_const.sub ?_))
    exact ((hϑ_cont i).sub (hs_cont ℓ)).abs.div_const (r ℓ)
  have hFt_cont : ContinuousOn (Function.uncurry Ft) Bbox :=
    ((continuousOn_const.mul (hsign_cont.div_const (r j))).mul
      (hP_cont.continuousOn.comp continuousOn_fst fun _ h ↦ h.1)).mul hdsj_cont
  have hF_deriv : ∀ σ ∈ Icc t₀ t₁, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ F σ η) (Ft σ θ) θ := by
    intro σ hσ θ hθ
    have hact := hactive σ hσ θ hθ
    let s_base : Fin N → ℝ := Function.update (fun m ↦ s m σ) j (s_j θ σ)
    have hbase_j : s_base j = s_j θ σ := Function.update_self j (s_j θ σ) (fun m ↦ s m σ)
    have hd := ipa_uncertainty_rate_hasDerivAt A B hr i (ϑ i σ) s_base
      (s_traj := fun η ↦ s_j η σ) hbase_j.symm (by rw [hbase_j]; exact hact.1)
      (by rw [hbase_j]; exact hact.2) (hsj_deriv σ hσ θ hθ)
    have hprod_eq :
        (∏ ℓ ∈ Finset.univ.erase j, (1 - monitoringFun r ℓ (ϑ i σ) (s_base ℓ))) =
          P_other σ :=
      Finset.prod_congr rfl fun ℓ hℓ ↦ by
        dsimp [s_base]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
    have heq_fun :
        (fun η : ℝ ↦ F σ η) =
        (fun η : ℝ ↦ uncertaintyRate A B r (fun _ _ ↦ ϑ i σ)
          (fun ℓ _ ↦ Function.update s_base j (s_j η σ) ℓ) i 0) := by
      ext η
      simp only [F, uncertaintyRate_def, jointMonitoring_def]
      have hp : (∏ ℓ : Fin N, (1 - monitoringFun r ℓ (ϑ i σ) (s_upd η ℓ σ))) =
          ∏ ℓ : Fin N, (1 - monitoringFun r ℓ (ϑ i σ) (Function.update s_base j (s_j η σ) ℓ)) := by
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        by_cases hℓ : ℓ = j
        · subst hℓ; simp [s_upd, s_base]
        · simp [s_upd, s_base, Function.update_of_ne hℓ]
      rw [hp]
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall (congrFun heq_fun))).congr_deriv ?_
    dsimp [Ft]
    rw [hbase_j, hprod_eq]
  have hφ : ∀ τ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ ∫ σ in t₀..τ, F σ θ) (dR_i τ - dR₀) θ₀ := by
    intro τ hτ
    have hR_ev : (fun θ ↦ ∫ σ in t₀..τ, F σ θ) =ᶠ[𝓝 θ₀] (fun θ ↦ R_i θ τ - R_i θ t₀) := by
      filter_upwards [Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ hθ
      linarith [hR_eq θ hθ τ hτ]
    exact ((hR_deriv τ hτ).fun_sub hR₀).congr_of_eventuallyEq hR_ev
  have hmain := (hasDerivAt_integral_box_rhs hδ ht hF_cont hFt_cont hF_deriv hφ).const_add dR₀
  have hFt_val : Ft t θ₀ =
      -B i * (Real.sign (ϑ i t - s j t) / r j) *
        (∏ ℓ ∈ Finset.univ.erase j, (1 - monitoringFun r ℓ (ϑ i t) (s ℓ t))) *
        ds_j θ₀ t := by
    dsimp [Ft, P_other]
    rw [hs₀ t (Ioo_subset_Icc_self ht)]
  rw [hFt_val] at hmain
  simpa using hmain

/-- Continuity of uncertainty sensitivity when `R_i(τ_k) > 0` (first branch of Eq. (18)):
`dR_i(τ_k^+) = dR_i(τ_k^-)`. -/
theorem ipa_uncertainty_cont_of_pos {R_left R_right : ℝ → ℝ → ℝ} {τ : ℝ → ℝ}
    {θ₀ dτ dR_left f_R dR_right : ℝ}
    (hR_left_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ R_left θ t) (τ θ₀, θ₀))
    (hR_right_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ R_right θ t) (τ θ₀, θ₀))
    (hf_left : HasDerivAt (fun t ↦ R_left θ₀ t) f_R (τ θ₀))
    (hdR_left : HasDerivAt (fun θ ↦ R_left θ (τ θ₀)) dR_left θ₀)
    (hf_right : HasDerivAt (fun t ↦ R_right θ₀ t) f_R (τ θ₀))
    (hdR_right : HasDerivAt (fun θ ↦ R_right θ (τ θ₀)) dR_right θ₀)
    (hτ : HasDerivAt τ dτ θ₀)
    (hcont : ∀ᶠ θ in 𝓝 θ₀, R_left θ (τ θ) = R_right θ (τ θ)) :
    dR_right = dR_left := by
  have hj := ipa_state_boundary_jump hR_left_diff hR_right_diff hf_left hdR_left
    hf_right hdR_right hτ hcont
  linarith

/-- Uncertainty sensitivity reset at `R_i(τ_k) = 0` (second branch of Eq. (18)):
`dR_i(τ_k^+) = 0`. -/
theorem ipa_uncertainty_reset {R_right : ℝ → ℝ → ℝ} {τ : ℝ → ℝ}
    {θ₀ dτ dR_right : ℝ}
    (hR_right_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ R_right θ t) (τ θ₀, θ₀))
    (hf_right : HasDerivAt (fun t ↦ R_right θ₀ t) 0 (τ θ₀))
    (hdR_right : HasDerivAt (fun θ ↦ R_right θ (τ θ₀)) dR_right θ₀)
    (hτ : HasDerivAt τ dτ θ₀)
    (hreset : ∀ᶠ θ in 𝓝 θ₀, R_right θ (τ θ) = 0) :
    dR_right = 0 := by
  have hzero_diff : DifferentiableAt ℝ (Function.uncurry fun (_ _ : ℝ) ↦ (0 : ℝ)) (τ θ₀, θ₀) :=
    differentiableAt_const (0 : ℝ)
  have hj := ipa_state_boundary_jump hzero_diff hR_right_diff (hasDerivAt_const (τ θ₀) (0 : ℝ))
    (hasDerivAt_const θ₀ (0 : ℝ)) hf_right hdR_right hτ (hreset.mono fun _ h ↦ h.symm)
  linarith

end Papers.arxiv_2210_01294
