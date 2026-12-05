module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cheng, Jiahui Hong, "Local strict
   singular characteristics II: existence for stationary equation on $\mathbb{R}^2$",
   arXiv:2202.13629, https://arxiv.org/abs/2202.13629. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13629.Basic
public import Papers.arxiv_2202_13629.BiLipschitzGraph
public import Papers.arxiv_2202_13629.CurveRescaling
public import Papers.arxiv_2202_13629.RayAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Existence of Local Strict Singular Characteristics on $\mathbb{R}^2$

Formalization of Main Theorem 1.1 (`thm:existence`) of Wei Cheng and Jiahui Hong, *Local strict
singular characteristics II: existence for stationary equation on $\mathbb{R}^2$*
(`arXiv:2202.13629`), under standard Lean axioms:

- `exists_strict_singular_characteristic_uniformly_concave`: existence of a local Lipschitz strict
  singular characteristic $\gamma : [0, t_0] \to \Sigma(u) \cap U$ with right derivative
  $\dot{\gamma}^+(t) = v^\#(\gamma(t))$ and right-continuous velocity for a `(-1)`-semiconcave
  viscosity solution on a convex open set $U \subseteq \mathbb{R}^2$.
- `exists_strict_singular_characteristic`: local existence on any open domain
  $\Omega \subseteq \mathbb{R}^2$ via the $C^2$ quadratic shift reduction.
- `exists_strict_singular_characteristic_univ`: specialization to $\Omega = \mathbb{R}^2$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2202_13629

/-! ### Main Theorem 1.1 (`thm:existence`): Existence of Strict Singular Characteristics -/

section MainTheorem

private lemma continuousOn_of_isSemiConcaveOn_two_main {U : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) : ContinuousOn u U := by
  have hq : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 / 2 : ℝ) * ‖y‖ ^ 2 := by fun_prop
  exact (hq.continuousOn.sub ((hsemi.convexOn_half_mul_norm_sq_sub hUc).continuousOn hUo)).congr
    fun y _ ↦ by simp only [Pi.sub_apply]; ring

private lemma exists_smul_eq_of_inner_eq_zero_two
    {v d w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hd : d ≠ 0)
    (hdv : ⟪d, v⟫_ℝ = 0) (hwv : ⟪w, v⟫_ℝ = 0) :
    ∃ t : ℝ, w = t • d := by
  have hv_coords : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h]
  have hd_coords : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hd
    ext i
    fin_cases i <;> simp [h]
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hdv hwv
  simp only [RCLike.inner_apply, conj_trivial] at hdv hwv
  rcases hv_coords with hv0 | hv1
  · have hd1 : d 1 ≠ 0 := by
      intro hd1
      rcases hd_coords with hd0 | hd1'
      · exact hd0 ((mul_eq_zero.mp (by linear_combination hdv - hd1 * v 1)).resolve_right hv0)
      · exact hd1' hd1
    refine ⟨w 1 / d 1, ?_⟩
    ext i
    fin_cases i
    · change w 0 = (w 1 / d 1) * d 0
      have h0 : w 0 * v 0 = (w 1 / d 1 * d 0) * v 0 := by
        have hmul : d 1 * (w 0 * v 0) = d 1 * ((w 1 / d 1 * d 0) * v 0) := by
          calc d 1 * (w 0 * v 0) = -(w 1 * d 1 * v 1) := by linear_combination d 1 * hwv
            _ = w 1 * (d 0 * v 0) := by linear_combination -(w 1 * hdv)
            _ = d 1 * ((w 1 / d 1 * d 0) * v 0) := by field_simp [hd1]
        exact mul_left_cancel₀ hd1 hmul
      exact mul_right_cancel₀ hv0 h0
    · change w 1 = (w 1 / d 1) * d 1
      field_simp [hd1]
  · have hd0 : d 0 ≠ 0 := by
      intro hd0
      rcases hd_coords with hd0' | hd1
      · exact hd0' hd0
      · exact hd1 ((mul_eq_zero.mp (by linear_combination hdv - hd0 * v 0)).resolve_right hv1)
    refine ⟨w 0 / d 0, ?_⟩
    ext i
    fin_cases i
    · change w 0 = (w 0 / d 0) * d 0
      field_simp [hd0]
    · change w 1 = (w 0 / d 0) * d 1
      have h1 : w 1 * v 1 = (w 0 / d 0 * d 1) * v 1 := by
        have hmul : d 0 * (w 1 * v 1) = d 0 * ((w 0 / d 0 * d 1) * v 1) := by
          calc d 0 * (w 1 * v 1) = -(w 0 * d 0 * v 0) := by linear_combination d 0 * hwv
            _ = w 0 * (d 1 * v 1) := by linear_combination -(w 0 * hdv)
            _ = d 0 * ((w 0 / d 0 * d 1) * v 1) := by field_simp [hd0]
        exact mul_left_cancel₀ hd0 hmul
      exact mul_right_cancel₀ hv1 h1

private lemma uniform_bound_minimalCharVel_on_Icc
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {τ₀ : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 τ₀)) (hγ_U : ∀ t ∈ Set.Icc 0 τ₀, γ t ∈ U) :
    ∃ B > 0, ∀ t ∈ Set.Icc 0 τ₀, ‖minimalCharVel H U u (γ t)‖ ≤ B := by
  set K_x := γ '' Set.Icc 0 τ₀
  have hcomp_x : IsCompact K_x := isCompact_Icc.image_of_continuousOn hγ_cont
  have hK_U : K_x ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩; exact hγ_U t ht
  obtain ⟨r, hr, hthick_U⟩ := hcomp_x.exists_thickening_subset_open hUo hK_U
  set K_r := closure (Metric.thickening (3 * r / 4) K_x)
  have hKr_comp : IsCompact K_r := hcomp_x.isBounded.thickening.isCompact_closure
  have hKr_sub_U : K_r ⊆ U := by
    intro y hy
    obtain ⟨z, hz_thick, hyz⟩ := Metric.mem_closure_iff.1 hy (r / 4) (by positivity)
    obtain ⟨w, hwK, hzw⟩ := Metric.mem_thickening_iff.1 hz_thick
    exact hthick_U (Metric.mem_thickening_iff.2 ⟨w, hwK, by
      calc dist y w ≤ dist y z + dist z w := dist_triangle y z w
        _ < r / 4 + 3 * r / 4 := add_lt_add hyz hzw
        _ = r := by ring⟩)
  have hcont_U := continuousOn_of_isSemiConcaveOn_two_main hUo hUc hsemi
  obtain ⟨M₀, hM₀⟩ := hKr_comp.exists_bound_of_continuousOn (hcont_U.mono hKr_sub_U)
  set M_u := max M₀ 1
  have hMu_pos : 0 < M_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMu_bound : ∀ y ∈ K_r, |u y| ≤ M_u := fun y hy ↦
    (by simpa [Real.norm_eq_abs] using hM₀ y hy : |u y| ≤ M₀).trans (le_max_left _ _)
  set R_p := (2 * M_u + (r / 2) ^ 2 / 2) / (r / 2)
  have hRp_pos : 0 < R_p := by positivity
  have hbound_p : ∀ t ∈ Set.Icc 0 τ₀, ‖minimalSupergrad H U u (γ t)‖ ≤ R_p := by
    intro t ht
    set p := minimalSupergrad H U u (γ t)
    rcases eq_or_ne p 0 with hp0 | hpne
    · rw [hp0, norm_zero]; exact hRp_pos.le
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hpne
    have hp_sup : p ∈ superdifferentialSet U u (γ t) := minimalSupergrad_mem hHconv hu (hγ_U t ht)
    set w := -((r / 2) / ‖p‖) • p
    have hw_norm : ‖w‖ = r / 2 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hp_pos.ne']
    have hγt_mem : γ t ∈ K_x := ⟨t, ht, rfl⟩
    have hγt_Kr : γ t ∈ K_r := subset_closure
      (Metric.self_subset_thickening (by positivity) _ hγt_mem)
    have hγtw_Kr : γ t + w ∈ K_r := by
      apply subset_closure
      refine Metric.mem_thickening_iff.2 ⟨γ t, hγt_mem, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, hw_norm]
      linarith
    have hpar := (mem_superdifferentialSet_iff_paraboloid hUc hsemi (hγ_U t ht)).1
      hp_sup (γ t + w) (hKr_sub_U hγtw_Kr)
    rw [add_sub_cancel_left] at hpar
    have hip : ⟪p, w⟫_ℝ = -(r / 2) * ‖p‖ := by
      dsimp only [w]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hp_pos.ne']
    rw [hip, hw_norm] at hpar
    have hu1 := abs_le.1 (hMu_bound (γ t) hγt_Kr)
    have hu2 := abs_le.1 (hMu_bound (γ t + w) hγtw_Kr)
    have hmul : (r / 2) * ‖p‖ ≤ 2 * M_u + (r / 2) ^ 2 / 2 := by nlinarith
    exact (le_div_iff₀ (half_pos hr)).2 (by linarith)
  obtain ⟨R_x, _, hRx⟩ := hcomp_x.isBounded.exists_pos_norm_le
  set box := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_x ×ˢ
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_p ×ˢ Metric.closedBall (0 : ℝ) M_u)
  have hbox_comp : IsCompact box :=
    (isCompact_closedBall 0 R_x).prod
      ((isCompact_closedBall 0 R_p).prod (isCompact_closedBall 0 M_u))
  obtain ⟨B₀, hB₀⟩ := hbox_comp.exists_bound_of_continuousOn
    (continuous_partialGradP hH).continuousOn
  refine ⟨max B₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  have hγt_mem : γ t ∈ K_x := ⟨t, ht, rfl⟩
  have hmem_box : (γ t, minimalSupergrad H U u (γ t), u (γ t)) ∈ box := by
    refine ⟨Metric.mem_closedBall.2 ?_, Metric.mem_closedBall.2 ?_, Metric.mem_closedBall.2 ?_⟩
    · rw [dist_zero_right]
      exact hRx (γ t) hγt_mem
    · rw [dist_zero_right]
      exact hbound_p t ht
    · rw [dist_zero_right, Real.norm_eq_abs]
      exact hMu_bound (γ t) (subset_closure
        (Metric.self_subset_thickening (by positivity) _ hγt_mem))
  exact (hB₀ _ hmem_box).trans (le_max_left _ _)

private theorem exists_strict_singular_characteristic_uniformly_concave_nonzero
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) (hv : minimalCharVel H U u x₀ ≠ 0) :
    ∃ t₀ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ K : ℝ≥0,
      LipschitzOnWith K γ (Set.Icc 0 t₀) ∧
      γ 0 = x₀ ∧
      (∀ t ∈ Set.Ico 0 t₀,
        HasDerivWithinAt γ (minimalCharVel H U u (γ t)) (Set.Ici t) t) ∧
      (∀ t ∈ Set.Ico 0 t₀,
        Filter.Tendsto (fun s ↦ minimalCharVel H U u (γ s))
          (nhdsWithin t (Set.Ioi t)) (nhds (minimalCharVel H U u (γ t)))) ∧
      (∀ t ∈ Set.Icc 0 t₀, γ t ∈ singularSet U u) := by
  set v₀ := minimalCharVel H U u x₀
  set p₀ := minimalSupergrad H U u x₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv
  set θ₀ := (‖v₀‖)⁻¹ • v₀
  have hθ₀_norm : ‖θ₀‖ = 1 := by
    dsimp only [θ₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  have hnegθ₀_norm : ‖-θ₀‖ = 1 := by rw [norm_neg, hθ₀_norm]
  have hnegθ₀_v₀ : ⟪-θ₀, v₀⟫_ℝ = -‖v₀‖ := by
    dsimp only [θ₀]
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hv₀_pos.ne']
  have hnegθ₀_neg : ⟪-θ₀, v₀⟫_ℝ < 0 := by linarith
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne, hface, hp₀_open⟩ :=
    exists_exposedFace_minimalCharVel_eq_segment hH hHconv hu hUo hUc hsemi hx₀ hv
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p₀ + t • (-θ₀)
  -- Step 1: Construct γ₁ = x ∘ η on [0, t₃] inside Σ(u) ∩ U with ⟪-θ₀, v^#(γ₁(t))⟫ ≤ -|v₀|/2
  have hp₀_sup : p₀ ∈ superdifferentialSet U u x₀ := minimalSupergrad_mem hHconv hu hx₀.1
  have hx₀_inv : invSuperdiffProjX U u p₀ = x₀ :=
    invSuperdiffProjX_eq_of_mem hUc hsemi hx₀.1 hp₀_sup
  have hp₀_loc : p₀ ∈ singularSupergradLocus U u := by
    refine ⟨⟨(x₀, p₀), ⟨hx₀.1, hp₀_sup⟩, rfl⟩, ?_⟩
    rw [hx₀_inv]
    exact ⟨hp₀_sup, minimalSupergrad_notMem_reachableGradients hH hHconv hu hx₀⟩
  obtain ⟨r₁, hr₁, hr₁_loc⟩ := Metric.isOpen_iff.1
    (isOpen_singularSupergradLocus hH hHconv hu hUo hUc hsemi) p₀ hp₀_loc
  set t₁ := r₁ / 2
  have ht₁ : 0 < t₁ := half_pos hr₁
  have hη_loc : ∀ t ∈ Set.Icc 0 t₁, η t ∈ singularSupergradLocus U u := by
    intro t ht
    apply hr₁_loc
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [η, t₁] at ht ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, hnegθ₀_norm, mul_one]
    linarith [ht.2]
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ invSuperdiffProjX U u (η t)
  have hγ₁_zero : γ₁ 0 = x₀ := by
    dsimp only [γ₁, η]; simpa using hx₀_inv
  have hγ₁_sing : ∀ t ∈ Set.Icc 0 t₁, γ₁ t ∈ singularSet U u := by
    intro t ht
    rw [← image_invSuperdiffProjX_singularSupergradLocus hH hHconv hu hUo hUc hsemi]
    exact ⟨η t, hη_loc t ht, rfl⟩
  have hγ₁_sup : ∀ t ∈ Set.Icc 0 t₁, η t ∈ superdifferentialSet U u (γ₁ t) :=
    fun t ht ↦ (invSuperdiffProjX_mem_and_supergrad (hη_loc t ht).1).2
  have hγ₁_lip : LipschitzOnWith 1 γ₁ (Set.Icc 0 t₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    calc ‖γ₁ s - γ₁ t‖ ≤ ‖η s - η t‖ :=
          norm_invSuperdiffProjX_sub_le hUc hsemi (hη_loc t ht).1 (hη_loc s hs).1
      _ = ‖(s - t) • (-θ₀)‖ := by dsimp only [η]; congr 1; module
      _ = |s - t| := by rw [norm_smul, Real.norm_eq_abs, hnegθ₀_norm, mul_one]
  have hlim_v : Tendsto (fun t : ℝ ↦ minimalCharVel H U u (γ₁ t))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds v₀) :=
    tendsto_minimalCharVel_ray hH hHconv hu hUo hUc hsemi hx₀ hv
      hp₁ hp₂ hpne hface hp₀_open hnegθ₀_norm hnegθ₀_neg
  have hlim_in_v : Tendsto (fun t : ℝ ↦ ⟪-θ₀, minimalCharVel H U u (γ₁ t)⟫_ℝ)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-‖v₀‖)) := by
    have h1 : Tendsto (fun t : ℝ ↦ ⟪-θ₀, minimalCharVel H U u (γ₁ t)⟫_ℝ)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds ⟪-θ₀, v₀⟫_ℝ) :=
      tendsto_const_nhds.inner hlim_v
    rwa [hnegθ₀_v₀] at h1
  have hlim_unit : Tendsto (fun t : ℝ ↦ ⟪-θ₀, (‖minimalCharVel H U u (γ₁ t)‖)⁻¹ •
      minimalCharVel H U u (γ₁ t)⟫_ℝ) (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (-1)) := by
    have hnorm_lim : Tendsto (fun t : ℝ ↦ (‖minimalCharVel H U u (γ₁ t)‖)⁻¹)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (‖v₀‖)⁻¹) :=
      hlim_v.norm.inv₀ hv₀_pos.ne'
    have hunit : Tendsto (fun t : ℝ ↦ (‖minimalCharVel H U u (γ₁ t)‖)⁻¹ •
        minimalCharVel H U u (γ₁ t)) (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds θ₀) :=
      hnorm_lim.smul hlim_v
    have hinner1 : ⟪-θ₀, θ₀⟫_ℝ = -1 := by
      rw [inner_neg_left, real_inner_self_eq_norm_sq, hθ₀_norm]; norm_num
    have h2 : Tendsto (fun t : ℝ ↦ ⟪-θ₀, (‖minimalCharVel H U u (γ₁ t)‖)⁻¹ •
        minimalCharVel H U u (γ₁ t)⟫_ℝ) (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds ⟪-θ₀, θ₀⟫_ℝ) :=
      tendsto_const_nhds.inner hunit
    rwa [hinner1] at h2
  obtain ⟨δ_v1, hδ_v1, hδ_v1_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 hlim_in_v (‖v₀‖ / 2) (half_pos hv₀_pos)
  obtain ⟨δ_v2, hδ_v2, hδ_v2_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 hlim_unit (1 / 2) (by norm_num)
  set δ_v := min δ_v1 δ_v2
  have hδ_v : 0 < δ_v := lt_min hδ_v1 hδ_v2
  set t₃ := min (t₁ / 2) (δ_v / 2)
  have ht₃ : 0 < t₃ := lt_min (half_pos ht₁) (half_pos hδ_v)
  have ht₃_lt_t₁ : t₃ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht₁)
  have hv_angle : ∀ t ∈ Set.Icc 0 t₃,
      ⟪-θ₀, minimalCharVel H U u (γ₁ t)⟫_ℝ ≤ -(‖v₀‖ / 2) ∧
      ⟪-θ₀, (‖minimalCharVel H U u (γ₁ t)‖)⁻¹ • minimalCharVel H U u (γ₁ t)⟫_ℝ ≤ -(1 / 2) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hγ₁_zero]
      have h1 : ⟪-θ₀, θ₀⟫_ℝ = -1 := by
        rw [inner_neg_left, real_inner_self_eq_norm_sq, hθ₀_norm]; norm_num
      exact ⟨by linarith, by dsimp only [v₀, θ₀]; rw [h1]; norm_num⟩
    · have ht_lt_δv : t < δ_v := ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_v))
      have hd1 := hδ_v1_bound ht_pos (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht_lt_δv.trans_le (min_le_left _ _))
      have hd2 := hδ_v2_bound ht_pos (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht_lt_δv.trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_sub_lt_iff] at hd1 hd2
      exact ⟨by linarith [hd1.1], by linarith [hd2.1]⟩
  have hv_ne_t₃ : ∀ t ∈ Set.Icc 0 t₃, minimalCharVel H U u (γ₁ t) ≠ 0 := by
    intro t ht hv0
    have h1 := (hv_angle t ht).1
    rw [hv0, inner_zero_right] at h1
    linarith
  -- Step 2: Choose t₄ ∈ (0, t₃) so η(τ₂(t)) ∈ (p₁(t), p₂(t)) whenever τ₂(t) < t₄
  have hp₀_copy : p₀ ∈ openSegment ℝ p₁ p₂ := hp₀_open
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, hp₀_eq⟩ := hp₀_copy
  have hp₀_ne₁ : p₀ ≠ p₁ := by
    intro heq
    have : b₀ • (p₂ - p₁) = 0 := by
      calc b₀ • (p₂ - p₁) = (a₀ • p₁ + b₀ • p₂) - (a₀ + b₀) • p₁ := by module
        _ = p₀ - p₁ := by rw [hp₀_eq, hab₀, one_smul]
        _ = 0 := sub_eq_zero.2 heq
    rcases smul_eq_zero.1 this with hb | hd
    · linarith
    · exact hpne (sub_eq_zero.1 hd).symm
  have hp₀_ne₂ : p₀ ≠ p₂ := by
    intro heq
    have : a₀ • (p₁ - p₂) = 0 := by
      calc a₀ • (p₁ - p₂) = (a₀ • p₁ + b₀ • p₂) - (a₀ + b₀) • p₂ := by module
        _ = p₀ - p₂ := by rw [hp₀_eq, hab₀, one_smul]
        _ = 0 := sub_eq_zero.2 heq
    rcases smul_eq_zero.1 this with ha | hd
    · linarith
    · exact hpne (sub_eq_zero.1 hd)
  set δ₁ := min (dist p₁ p₀) (dist p₂ p₀)
  have hδ₁ : 0 < δ₁ := lt_min (dist_pos.2 hp₀_ne₁.symm) (dist_pos.2 hp₀_ne₂.symm)
  set δ₂ := a₀ * b₀ * ‖p₁ - p₂‖ ^ 2
  have hδ₂ : 0 < δ₂ :=
    mul_pos (mul_pos ha₀ hb₀) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hpne)))
  have hinner_p₁₂ : ⟪p₁ - p₀, p₂ - p₀⟫_ℝ = -δ₂ := by
    have h1 : p₁ - p₀ = b₀ • (p₁ - p₂) := by
      calc p₁ - p₀ = (a₀ + b₀) • p₁ - (a₀ • p₁ + b₀ • p₂) := by rw [hab₀, one_smul, hp₀_eq]
        _ = b₀ • (p₁ - p₂) := by module
    have h2 : p₂ - p₀ = (-a₀) • (p₁ - p₂) := by
      calc p₂ - p₀ = (a₀ + b₀) • p₂ - (a₀ • p₁ + b₀ • p₂) := by rw [hab₀, one_smul, hp₀_eq]
        _ = (-a₀) • (p₁ - p₂) := by module
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [show δ₂ = a₀ * b₀ * ‖p₁ - p₂‖ ^ 2 from rfl]
    ring
  have hcont_triple : Continuous
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ⟪q.2.1 - q.1, q.2.2 - q.1⟫_ℝ) :=
    (continuous_snd.fst.sub continuous_fst).inner (continuous_snd.snd.sub continuous_fst)
  obtain ⟨r_tr, hr_tr, hr_tr_bound⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((hcont_triple.continuousAt (x := (p₀, p₁, p₂))).eventually
      (Iio_mem_nhds (by rw [hinner_p₁₂]; linarith : ⟪p₁ - p₀, p₂ - p₀⟫_ℝ < -(δ₂ / 2))))
  set ε₁ := min (δ₁ / 4) (r_tr / 2)
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (half_pos hr_tr)
  have htriple_ball : ∀ q₀ q₁ q₂ : EuclideanSpace ℝ (Fin 2),
      q₀ ∈ Metric.ball p₀ ε₁ → q₁ ∈ Metric.ball p₁ ε₁ → q₂ ∈ Metric.ball p₂ ε₁ →
      ⟪q₁ - q₀, q₂ - q₀⟫_ℝ ≤ -(δ₂ / 2) := by
    intro q₀ q₁ q₂ hq₀ hq₁ hq₂
    have hmem : (q₀, q₁, q₂) ∈ Metric.ball (p₀, p₁, p₂) r_tr := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt
        ((Metric.mem_ball.1 hq₀).trans_le ((min_le_right _ _).trans (half_le_self hr_tr.le)))
        (max_lt
          ((Metric.mem_ball.1 hq₁).trans_le ((min_le_right _ _).trans (half_le_self hr_tr.le)))
          ((Metric.mem_ball.1 hq₂).trans_le ((min_le_right _ _).trans (half_le_self hr_tr.le))))
    exact (hr_tr_bound hmem).le
  set ε₂ := ε₁ / 2
  have hε₂ : 0 < ε₂ := half_pos hε₁
  have hp_lim := tendsto_minimalSupergrad_ray hH hHconv hu hUo hUc hsemi hx₀ hv
    hp₁ hp₂ hpne hface hp₀_open hnegθ₀_norm hnegθ₀_neg
  have hreach_near := eventually_reachableGradients_ray_near_endpoints hH hHconv hu hUo hUc hsemi
    hx₀ hv hp₁ hp₂ hpne hface hp₀_open hnegθ₀_norm hnegθ₀_neg ε₂ hε₂
  obtain ⟨δ₄_1, hδ₄_1, hδ₄_1_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 hp_lim (δ₁ / 3) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hreach_near
  obtain ⟨δ₄_2, hδ₄_2, hδ₄_2_bound⟩ := hreach_near
  set δ₄ := min δ₄_1 δ₄_2
  have hδ₄ : 0 < δ₄ := lt_min hδ₄_1 hδ₄_2
  set t₄ := min (t₃ / 2) (δ₄ / 2)
  have ht₄ : 0 < t₄ := lt_min (half_pos ht₃) (half_pos hδ₄)
  have ht₄_lt_t₃ : t₄ < t₃ := (min_le_left _ _).trans_lt (half_lt_self ht₃)
  have ht₄_lt_t₁ : t₄ < t₁ := ht₄_lt_t₃.trans ht₃_lt_t₁
  have hex_endpoints : ∀ t ∈ Set.Icc 0 t₄,
      ∃ q₁ ∈ reachableGradients U u (γ₁ t), ∃ q₂ ∈ reachableGradients U u (γ₁ t),
        q₁ ≠ q₂ ∧
        exposedFace (superdifferentialSet U u (γ₁ t)) (minimalCharVel H U u (γ₁ t)) =
          segment ℝ q₁ q₂ ∧
        minimalSupergrad H U u (γ₁ t) ∈ openSegment ℝ q₁ q₂ ∧
        q₁ ∈ Metric.ball p₁ ε₂ ∧ q₂ ∈ Metric.ball p₂ ε₂ := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hγ₁_zero]
      exact ⟨p₁, hp₁, p₂, hp₂, hpne, hface, hp₀_open,
        Metric.mem_ball_self hε₂, Metric.mem_ball_self hε₂⟩
    · have ht_lt_δ₄ : t < δ₄ := ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₄))
      have ht_t₃ : t ∈ Set.Icc 0 t₃ := ⟨ht.1, ht.2.trans ht₄_lt_t₃.le⟩
      obtain ⟨r₁', hr₁', r₂', hr₂', hrne', hface', hopen'⟩ :=
        exists_exposedFace_minimalCharVel_eq_segment hH hHconv hu hUo hUc hsemi
          (hγ₁_sing t ⟨ht.1, ht.2.trans ht₄_lt_t₁.le⟩) (hv_ne_t₃ t ht_t₃)
      have hps_ball : minimalSupergrad H U u (γ₁ t) ∈ Metric.ball p₀ (δ₁ / 3) :=
        Metric.mem_ball.2 (hδ₄_1_bound ht_pos (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact ht_lt_δ₄.trans_le (min_le_left _ _)))
      have hreach_sub : reachableGradients U u (γ₁ t) ⊆ Metric.ball p₁ ε₂ ∪ Metric.ball p₂ ε₂ :=
        (hδ₄_2_bound t (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact ht_lt_δ₄.trans_le (min_le_right _ _)) ht_pos).1
      have hε₂_le : ε₂ ≤ δ₁ / 4 := (half_le_self hε₁.le).trans (min_le_left _ _)
      have hnot_both₁ : ¬(r₁' ∈ Metric.ball p₁ ε₂ ∧ r₂' ∈ Metric.ball p₁ ε₂) := by
        rintro ⟨h1, h2⟩
        have hps_b1 : minimalSupergrad H U u (γ₁ t) ∈ Metric.ball p₁ ε₂ :=
          (convex_ball p₁ ε₂).segment_subset h1 h2 (openSegment_subset_segment ℝ r₁' r₂' hopen')
        have hd1 : dist (minimalSupergrad H U u (γ₁ t)) p₁ < δ₁ / 3 :=
          (Metric.mem_ball.1 hps_b1).trans_le (by linarith)
        have hd0 : dist (minimalSupergrad H U u (γ₁ t)) p₀ < δ₁ / 3 := Metric.mem_ball.1 hps_ball
        linarith [dist_triangle_left p₁ p₀ (minimalSupergrad H U u (γ₁ t)),
          min_le_left (dist p₁ p₀) (dist p₂ p₀)]
      have hnot_both₂ : ¬(r₁' ∈ Metric.ball p₂ ε₂ ∧ r₂' ∈ Metric.ball p₂ ε₂) := by
        rintro ⟨h1, h2⟩
        have hps_b2 : minimalSupergrad H U u (γ₁ t) ∈ Metric.ball p₂ ε₂ :=
          (convex_ball p₂ ε₂).segment_subset h1 h2 (openSegment_subset_segment ℝ r₁' r₂' hopen')
        have hd2 : dist (minimalSupergrad H U u (γ₁ t)) p₂ < δ₁ / 3 :=
          (Metric.mem_ball.1 hps_b2).trans_le (by linarith)
        have hd0 : dist (minimalSupergrad H U u (γ₁ t)) p₀ < δ₁ / 3 := Metric.mem_ball.1 hps_ball
        linarith [dist_triangle_left p₂ p₀ (minimalSupergrad H U u (γ₁ t)),
          min_le_right (dist p₁ p₀) (dist p₂ p₀)]
      rcases hreach_sub hr₁' with hr₁_1 | hr₁_2
      · rcases hreach_sub hr₂' with hr₂_1 | hr₂_2
        · exact False.elim (hnot_both₁ ⟨hr₁_1, hr₂_1⟩)
        · exact ⟨r₁', hr₁', r₂', hr₂', hrne', hface', hopen', hr₁_1, hr₂_2⟩
      · rcases hreach_sub hr₂' with hr₂_1 | hr₂_2
        · exact ⟨r₂', hr₂', r₁', hr₁', hrne'.symm, hface'.trans (segment_symm ℝ r₁' r₂'),
            openSegment_symm ℝ r₁' r₂' ▸ hopen', hr₂_1, hr₁_2⟩
        · exact False.elim (hnot_both₂ ⟨hr₁_2, hr₂_2⟩)
  choose q₁_of hq₁_reach q₂_of hq₂_reach hq_ne hq_face hq_open hq₁_ball hq₂_ball using hex_endpoints
  have hstep2 : ∀ t (ht : t ∈ Set.Icc 0 t₄), flatRightTime γ₁ t₄ t < t₄ →
      η (flatRightTime γ₁ t₄ t) ∈ openSegment ℝ (q₁_of t ht) (q₂_of t ht) := by
    intro t ht hτ₂_lt
    have ht_t₃ : t ∈ Set.Icc 0 t₃ := ⟨ht.1, ht.2.trans ht₄_lt_t₃.le⟩
    have ht_t₁ : t ∈ Set.Icc 0 t₁ := ⟨ht.1, ht.2.trans ht₄_lt_t₁.le⟩
    set q₁ := q₁_of t ht
    set q₂ := q₂_of t ht
    set v_t := minimalCharVel H U u (γ₁ t)
    have hv_t_ne : v_t ≠ 0 := hv_ne_t₃ t ht_t₃
    have hv_t_pos : 0 < ‖v_t‖ := norm_pos_iff.2 hv_t_ne
    set w_t := (‖v_t‖)⁻¹ • v_t
    have hw_t_norm : ‖w_t‖ = 1 := by
      dsimp only [w_t]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_t_pos.le), inv_mul_cancel₀ hv_t_pos.ne']
    have hangle_vt : ⟪-θ₀, v_t⟫_ℝ < 0 := by linarith [(hv_angle t ht_t₃).1]
    have hangle_wt : ⟪-θ₀, w_t⟫_ℝ ≤ -(1 / 2) := (hv_angle t ht_t₃).2
    have hangle_wt_ne : ⟪-θ₀, w_t⟫_ℝ ≠ 0 := by linarith
    set q_mid := a₀ • q₁ + b₀ • q₂
    have hq_mid_seg : q_mid ∈ segment ℝ q₁ q₂ := ⟨a₀, b₀, ha₀.le, hb₀.le, hab₀, rfl⟩
    have hq_mid_face : q_mid ∈ exposedFace (superdifferentialSet U u (γ₁ t)) v_t := by
      rw [hq_face t ht]; exact hq_mid_seg
    have hq₁_face : q₁ ∈ exposedFace (superdifferentialSet U u (γ₁ t)) v_t := by
      rw [hq_face t ht]; exact left_mem_segment ℝ q₁ q₂
    have hq₂_face : q₂ ∈ exposedFace (superdifferentialSet U u (γ₁ t)) v_t := by
      rw [hq_face t ht]; exact right_mem_segment ℝ q₁ q₂
    set t' := ⟪q_mid - p₀, w_t⟫_ℝ / ⟪-θ₀, w_t⟫_ℝ
    have hη_t'_wt : ⟪η t' - q_mid, w_t⟫_ℝ = 0 := by
      have hdiff : η t' - q_mid = (p₀ - q_mid) + t' • (-θ₀) := by dsimp only [η]; abel
      rw [hdiff, inner_add_left, real_inner_smul_left]
      have hdiv : t' * ⟪-θ₀, w_t⟫_ℝ = ⟪q_mid - p₀, w_t⟫_ℝ :=
        div_mul_cancel₀ _ hangle_wt_ne
      rw [hdiv, ← inner_add_left, sub_add_sub_cancel', sub_self, inner_zero_left]
    have hη_t'_vt : ⟪η t' - q_mid, v_t⟫_ℝ = 0 := by
      have h1 : ⟪η t' - q_mid, w_t⟫_ℝ = (‖v_t‖)⁻¹ * ⟪η t' - q_mid, v_t⟫_ℝ := by
        dsimp only [w_t]; rw [real_inner_smul_right]
      rw [h1] at hη_t'_wt
      exact (mul_eq_zero.1 hη_t'_wt).resolve_left (inv_ne_zero hv_t_pos.ne')
    have hq₁₂_vt : ⟪q₂ - q₁, v_t⟫_ℝ = 0 := by
      rw [inner_sub_left]; linarith [hq₁_face.2 q₂ hq₂_face.1, hq₂_face.2 q₁ hq₁_face.1]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_inner_eq_zero_two hv_t_ne
      (sub_ne_zero.2 (hq_ne t ht).symm) hq₁₂_vt hη_t'_vt
    have ht'_abs : |t'| < ε₁ := by
      have hqmid_p₀ : ‖q_mid - p₀‖ < ε₂ := by
        rw [← hp₀_eq]
        have hdiff : a₀ • q₁ + b₀ • q₂ - (a₀ • p₁ + b₀ • p₂) =
            a₀ • (q₁ - p₁) + b₀ • (q₂ - p₂) := by module
        rw [hdiff]
        calc ‖a₀ • (q₁ - p₁) + b₀ • (q₂ - p₂)‖
            ≤ ‖a₀ • (q₁ - p₁)‖ + ‖b₀ • (q₂ - p₂)‖ := norm_add_le _ _
          _ = a₀ * ‖q₁ - p₁‖ + b₀ * ‖q₂ - p₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₀.le, Real.norm_of_nonneg hb₀.le]
          _ < a₀ * ε₂ + b₀ * ε₂ := add_lt_add
              (mul_lt_mul_of_pos_left (Metric.mem_ball.1 (hq₁_ball t ht)) ha₀)
              (mul_lt_mul_of_pos_left (Metric.mem_ball.1 (hq₂_ball t ht)) hb₀)
          _ = ε₂ := by linear_combination hab₀ * ε₂
      have hnum : |⟪q_mid - p₀, w_t⟫_ℝ| ≤ ‖q_mid - p₀‖ := by
        simpa [hw_t_norm] using abs_real_inner_le_norm (q_mid - p₀) w_t
      have hden : (1 / 2 : ℝ) ≤ |⟪-θ₀, w_t⟫_ℝ| := by
        rw [abs_of_neg (by linarith)]; linarith
      dsimp only [t']
      rw [abs_div]
      calc |⟪q_mid - p₀, w_t⟫_ℝ| / |⟪-θ₀, w_t⟫_ℝ|
          ≤ ‖q_mid - p₀‖ / (1 / 2) := div_le_div₀ (norm_nonneg _) hnum (by norm_num) hden
        _ = 2 * ‖q_mid - p₀‖ := by ring
        _ < 2 * ε₂ := by linarith
        _ = ε₁ := by dsimp only [ε₂]; ring
    have hη_t'_ball : η t' ∈ Metric.ball p₀ ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [η]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnegθ₀_norm, mul_one]
      exact ht'_abs
    have hinner_t' : ⟪q₁ - η t', q₂ - η t'⟫_ℝ ≤ -(δ₂ / 2) :=
      htriple_ball (η t') q₁ q₂ hη_t'_ball
        (Metric.ball_subset_ball (half_le_self hε₁.le) (hq₁_ball t ht))
        (Metric.ball_subset_ball (half_le_self hε₁.le) (hq₂_ball t ht))
    have hη_t'_open : η t' ∈ openSegment ℝ q₁ q₂ := by
      have hη_eq : η t' = (1 - (b₀ + c)) • q₁ + (b₀ + c) • q₂ := by
        have h1 : η t' = q_mid + c • (q₂ - q₁) := (eq_add_of_sub_eq hc).trans (add_comm _ _)
        rw [h1]
        calc a₀ • q₁ + b₀ • q₂ + c • (q₂ - q₁)
            = (a₀ + b₀ - (b₀ + c)) • q₁ + (b₀ + c) • q₂ := by module
          _ = (1 - (b₀ + c)) • q₁ + (b₀ + c) • q₂ := by rw [hab₀]
      have hsub1 : q₁ - η t' = (-(b₀ + c)) • (q₂ - q₁) := by
        rw [hη_eq]; module
      have hsub2 : q₂ - η t' = (1 - (b₀ + c)) • (q₂ - q₁) := by
        rw [hη_eq]; module
      rw [hsub1, hsub2, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at hinner_t'
      have hd_sq_pos : 0 < ‖q₂ - q₁‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (hq_ne t ht).symm))
      have hprod_neg : (-(b₀ + c)) * (1 - (b₀ + c)) < 0 := by
        by_contra! hnonneg
        have : 0 ≤ (-(b₀ + c)) * (1 - (b₀ + c)) * ‖q₂ - q₁‖ ^ 2 :=
          mul_nonneg hnonneg hd_sq_pos.le
        linarith
      have hbc_bounds : 0 < b₀ + c ∧ b₀ + c < 1 := by
        by_cases hpos : 0 < b₀ + c
        · refine ⟨hpos, ?_⟩
          by_contra! hge1
          have : 0 ≤ (-(b₀ + c)) * (1 - (b₀ + c)) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          linarith
        · push Not at hpos
          have : 0 ≤ (-(b₀ + c)) * (1 - (b₀ + c)) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
      exact ⟨1 - (b₀ + c), b₀ + c, sub_pos.2 hbc_bounds.2, hbc_bounds.1,
        sub_add_cancel 1 (b₀ + c), hη_eq.symm⟩
    have hη_t'_face : η t' ∈ exposedFace (superdifferentialSet U u (γ₁ t)) v_t := by
      rw [hq_face t ht]; exact openSegment_subset_segment ℝ q₁ q₂ hη_t'_open
    have ht_le_t' : t ≤ t' := by
      have hle := hη_t'_face.2 (η t) (hγ₁_sup t ht_t₁)
      have hdiff : η t' - η t = (t' - t) • (-θ₀) := by dsimp only [η]; module
      have hsub_le : (t' - t) * ⟪-θ₀, v_t⟫_ℝ ≤ 0 := by
        have h1 : ⟪η t' - η t, v_t⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
        rwa [hdiff, real_inner_smul_left] at h1
      by_contra! hlt
      have : 0 < (t' - t) * ⟪-θ₀, v_t⟫_ℝ := mul_pos_of_neg_of_neg (sub_neg.2 hlt) hangle_vt
      linarith
    set τ₂ := flatRightTime γ₁ t₄ t
    have ht_le_τ₂ : t ≤ τ₂ := le_flatRightTime γ₁ ht.2
    have hτ₂_mem : τ₂ ∈ Set.Icc 0 t₄ :=
      ⟨ht.1.trans ht_le_τ₂, flatRightTime_le γ₁ ht.2⟩
    have hγ₁_τ₂ : γ₁ τ₂ = γ₁ t :=
      eq_of_mem_flatInterval (hγ₁_lip.mono (Set.Icc_subset_Icc le_rfl ht₄_lt_t₁.le)) ht
        ⟨(flatLeftTime_le γ₁ ht.1).trans ht_le_τ₂, le_rfl⟩
    have ht'_le_τ₂ : t' ≤ τ₂ := by
      by_contra! hlt_τ₂
      set r := min t' t₄
      have hτ₂_lt_r : τ₂ < r := lt_min hlt_τ₂ hτ₂_lt
      have hr_le_t₄ : r ≤ t₄ := min_le_right _ _
      have hr_mem : r ∈ Set.Icc t t₄ := ⟨ht_le_τ₂.trans hτ₂_lt_r.le, hr_le_t₄⟩
      have hγ₁_const_r : ∀ s ∈ Set.Icc t r, γ₁ s = γ₁ t := by
        intro s hs
        have hs_le_t' : s ≤ t' := hs.2.trans (min_le_left _ _)
        have hlen : 0 < t' - t :=
          sub_pos.2 (ht_le_τ₂.trans_lt hlt_τ₂)
        set α := (t' - s) / (t' - t)
        set β := (s - t) / (t' - t)
        have hη_s : η s = α • η t + β • η t' := by
          have h1 : α * t + β * t' = s := by
            dsimp only [α, β]; field_simp [hlen.ne']; ring
          calc η s = p₀ + (α * t + β * t') • (-θ₀) := by rw [h1]
            _ = (α + β) • p₀ + (α * t + β * t') • (-θ₀) := by
                  have hab' : α + β = 1 := by
                    dsimp only [α, β]; rw [← add_div, sub_add_sub_cancel, div_self hlen.ne']
                  rw [hab', one_smul]
            _ = α • η t + β • η t' := by dsimp only [η]; module
        have hη_s_sup : η s ∈ superdifferentialSet U u (γ₁ t) := by
          rw [hη_s]
          exact convex_superdifferentialSet hUc hsemi (hγ₁_sing t ht_t₁).1
            (hγ₁_sup t ht_t₁) hη_t'_face.1
            (div_nonneg (sub_nonneg.2 hs_le_t') hlen.le)
            (div_nonneg (sub_nonneg.2 hs.1) hlen.le)
            (by dsimp only [α, β]; rw [← add_div, sub_add_sub_cancel, div_self hlen.ne'])
        exact invSuperdiffProjX_eq_of_mem hUc hsemi (hγ₁_sing t ht_t₁).1 hη_s_sup
      have hr_le_τ₂ : r ≤ τ₂ := by
        dsimp only [τ₂]
        rw [flatRightTime_def]
        exact le_csSup ⟨t₄, fun _ h ↦ h.1.2⟩ ⟨hr_mem, hγ₁_const_r⟩
      linarith
    have hτ₂_le_t' : τ₂ ≤ t' := by
      by_contra! hlt_t'
      have hη_τ₂_sup : η τ₂ ∈ superdifferentialSet U u (γ₁ t) := by
        rw [← hγ₁_τ₂]
        exact hγ₁_sup τ₂ ⟨hτ₂_mem.1, hτ₂_mem.2.trans ht₄_lt_t₁.le⟩
      have hle := hη_t'_face.2 (η τ₂) hη_τ₂_sup
      have hdiff : η τ₂ - η t' = (τ₂ - t') • (-θ₀) := by dsimp only [η]; module
      have hsub_ge : 0 ≤ (τ₂ - t') * ⟪-θ₀, v_t⟫_ℝ := by
        have h1 : 0 ≤ ⟪η τ₂ - η t', v_t⟫_ℝ := by rw [inner_sub_left]; linarith
        rwa [hdiff, real_inner_smul_left] at h1
      have : (τ₂ - t') * ⟪-θ₀, v_t⟫_ℝ < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hlt_t') hangle_vt
      linarith
    have ht'_eq_τ₂ : t' = τ₂ := le_antisymm ht'_le_τ₂ hτ₂_le_t'
    rwa [← ht'_eq_τ₂]
  -- Step 3: Arc-length reparameterization γ₂ and right-derivative ODE for time change τ
  have hγ₁_lip₄ : LipschitzOnWith 1 γ₁ (Set.Icc 0 t₄) :=
    hγ₁_lip.mono (Set.Icc_subset_Icc le_rfl ht₄_lt_t₁.le)
  set L := curveLengthOn γ₁ 0 t₄
  have hL_pos : 0 < L := by
    by_contra! hle0
    have hL0 : L = 0 := le_antisymm hle0 (curveLengthOn_nonneg γ₁ 0 t₄)
    have hdist0 : ‖γ₁ t₄ - γ₁ 0‖ ≤ 0 := by
      have := norm_sub_le_curveLengthOn ht₄ hγ₁_lip₄ le_rfl ht₄.le le_rfl
      linarith
    have hγ₁_t₄_eq : γ₁ t₄ = x₀ := by
      rw [← hγ₁_zero]; exact sub_eq_zero.1 (norm_le_zero_iff.1 hdist0)
    have hη_t₄_sup : η t₄ ∈ superdifferentialSet U u x₀ := by
      rw [← hγ₁_t₄_eq]; exact hγ₁_sup t₄ ⟨ht₄.le, ht₄_lt_t₁.le⟩
    have hp₀_face : p₀ ∈ exposedFace (superdifferentialSet U u x₀) v₀ :=
      minimalSupergrad_mem_exposedFace hH hHconv hu hx₀.1
    have hle := hp₀_face.2 (η t₄) hη_t₄_sup
    dsimp only [η] at hle
    rw [inner_add_left, real_inner_smul_left] at hle
    have : t₄ * ⟪-θ₀, v₀⟫_ℝ < 0 := mul_neg_of_pos_of_neg ht₄ hnegθ₀_neg
    linarith
  set γ₂ := arcLengthReparam γ₁ t₄
  set f_dir : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (‖minimalCharVel H U u x‖)⁻¹ • minimalCharVel H U u x
  have hrc_vel_γ₁ : ∀ t ∈ Set.Icc 0 t₄, flatRightTime γ₁ t₄ t < t₄ →
      Tendsto (fun r : ℝ ↦ minimalCharVel H U u (γ₁ r))
        (nhdsWithin (flatRightTime γ₁ t₄ t) (Set.Ioi (flatRightTime γ₁ t₄ t)))
        (nhds (minimalCharVel H U u (γ₁ t))) := by
    intro t ht hτ₂_lt
    set τ₂ := flatRightTime γ₁ t₄ t
    have hγ₁_τ₂ : γ₁ τ₂ = γ₁ t := eq_of_mem_flatInterval hγ₁_lip₄ ht
      ⟨(flatLeftTime_le γ₁ ht.1).trans (le_flatRightTime γ₁ ht.2), le_rfl⟩
    have ht_t₃ : t ∈ Set.Icc 0 t₃ := ⟨ht.1, ht.2.trans ht₄_lt_t₃.le⟩
    have ht_t₁ : t ∈ Set.Icc 0 t₁ := ⟨ht.1, ht.2.trans ht₄_lt_t₁.le⟩
    have hray_t := tendsto_minimalCharVel_ray hH hHconv hu hUo hUc hsemi
      (hγ₁_sing t ht_t₁) (hv_ne_t₃ t ht_t₃) (hq₁_reach t ht) (hq₂_reach t ht) (hq_ne t ht)
      (hq_face t ht) (hstep2 t ht hτ₂_lt) hnegθ₀_norm (by linarith [(hv_angle t ht_t₃).1])
    have hshift : Tendsto (fun r : ℝ ↦ r - τ₂) (nhdsWithin τ₂ (Set.Ioi τ₂))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
      have hsub_tendsto : Tendsto (fun r : ℝ ↦ r - τ₂) (nhdsWithin τ₂ (Set.Ioi τ₂)) (nhds 0) := by
        have h0 : Tendsto (fun r : ℝ ↦ r - τ₂) (nhds τ₂) (nhds (τ₂ - τ₂)) :=
          (continuous_id.sub continuous_const).tendsto τ₂
        rw [sub_self] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tendsto
        (eventually_nhdsWithin_of_forall fun _ hr ↦ sub_pos.2 hr)
    refine (hray_t.comp hshift).congr fun r ↦ ?_
    dsimp only [Function.comp_apply, γ₁]
    rw [show η τ₂ + (r - τ₂) • (-θ₀) = η r by dsimp only [η]; module]
  have hrc_dir_γ₁ : ∀ t ∈ Set.Icc 0 t₄, flatRightTime γ₁ t₄ t < t₄ →
      Tendsto (fun r : ℝ ↦ f_dir (γ₁ r))
        (nhdsWithin (flatRightTime γ₁ t₄ t) (Set.Ioi (flatRightTime γ₁ t₄ t)))
        (nhds (f_dir (γ₁ t))) := by
    intro t ht hτ₂_lt
    have hv_ne := hv_ne_t₃ t ⟨ht.1, ht.2.trans ht₄_lt_t₃.le⟩
    have hrc := hrc_vel_γ₁ t ht hτ₂_lt
    exact (hrc.norm.inv₀ (norm_ne_zero_iff.2 hv_ne)).smul hrc
  have hdir_γ₁ : ∀ t ∈ Set.Icc 0 t₄, flatRightTime γ₁ t₄ t < t₄ →
      Tendsto (fun r : ℝ ↦ (‖γ₁ r - γ₁ t‖)⁻¹ • (γ₁ r - γ₁ t))
        (nhdsWithin (flatRightTime γ₁ t₄ t) (Set.Ioi (flatRightTime γ₁ t₄ t)))
        (nhds (f_dir (γ₁ t))) := by
    intro t ht hτ₂_lt
    set τ₂ := flatRightTime γ₁ t₄ t
    have ht_t₃ : t ∈ Set.Icc 0 t₃ := ⟨ht.1, ht.2.trans ht₄_lt_t₃.le⟩
    have ht_t₁ : t ∈ Set.Icc 0 t₁ := ⟨ht.1, ht.2.trans ht₄_lt_t₁.le⟩
    have hray_sec := tendsto_unit_secant_ray hH hHconv hu hUo hUc hsemi
      (hγ₁_sing t ht_t₁) (hv_ne_t₃ t ht_t₃) (hq₁_reach t ht) (hq₂_reach t ht) (hq_ne t ht)
      (hq_face t ht) (hstep2 t ht hτ₂_lt) hnegθ₀_norm (by linarith [(hv_angle t ht_t₃).1])
    have hshift : Tendsto (fun r : ℝ ↦ r - τ₂) (nhdsWithin τ₂ (Set.Ioi τ₂))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) := by
      have hsub_tendsto : Tendsto (fun r : ℝ ↦ r - τ₂) (nhdsWithin τ₂ (Set.Ioi τ₂)) (nhds 0) := by
        have h0 : Tendsto (fun r : ℝ ↦ r - τ₂) (nhds τ₂) (nhds (τ₂ - τ₂)) :=
          (continuous_id.sub continuous_const).tendsto τ₂
        rw [sub_self] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tendsto
        (eventually_nhdsWithin_of_forall fun _ hr ↦ sub_pos.2 hr)
    refine (hray_sec.comp hshift).congr fun r ↦ ?_
    dsimp only [Function.comp_apply, γ₁]
    rw [show η τ₂ + (r - τ₂) • (-θ₀) = η r by dsimp only [η]; module]
  have hγ₂_deriv : ∀ s ∈ Set.Ico 0 L,
      HasDerivWithinAt γ₂ (f_dir (γ₂ s)) (Set.Ici s) s :=
    hasDerivWithinAt_arcLengthReparam_Ici ht₄ hγ₁_lip₄ hrc_dir_γ₁ hdir_γ₁
  have hγ₂_rc_vel : ∀ s ∈ Set.Ico 0 L,
      Tendsto (fun r ↦ minimalCharVel H U u (γ₂ r))
        (nhdsWithin s (Set.Ioi s)) (nhds (minimalCharVel H U u (γ₂ s))) :=
    tendsto_comp_arcLengthReparam_nhdsGT ht₄ hγ₁_lip₄ hrc_vel_γ₁
  obtain ⟨B_vel, _, hB_vel⟩ := uniform_bound_minimalCharVel_on_Icc hH hHconv hu hUo hUc hsemi
    hγ₁_lip₄.continuousOn (fun t ht ↦ (hγ₁_sing t ⟨ht.1, ht.2.trans ht₄_lt_t₁.le⟩).1)
  set a := L / 2
  have ha : 0 < a := half_pos hL_pos
  have ha_lt_L : a < L := half_lt_self hL_pos
  set b₁ := ‖v₀‖ / 2
  have hb₁ : 0 < b₁ := half_pos hv₀_pos
  set b₂ := max B_vel b₁
  have hb₁₂ : b₁ ≤ b₂ := le_max_right _ _
  have hγ₂_to_γ₁ : ∀ s ∈ Set.Icc 0 L, ∃ t ∈ Set.Icc 0 t₄, γ₂ s = γ₁ t := by
    intro s hs
    have hs_im : s ∈ (fun t ↦ curveLengthOn γ₁ 0 t) '' Set.Icc 0 t₄ := by
      rw [surjOn_curveLengthOn ht₄ hγ₁_lip₄]; exact hs
    obtain ⟨t, ht, rfl⟩ := hs_im
    exact ⟨t, ht, arcLengthReparam_curveLengthOn ht₄ hγ₁_lip₄ ht⟩
  set g_speed : ℝ → ℝ := fun s ↦ ‖minimalCharVel H U u (γ₂ s)‖
  have hg_mem : ∀ s ∈ Set.Icc 0 a, g_speed s ∈ Set.Icc b₁ b₂ := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hγ₂_to_γ₁ s ⟨hs.1, hs.2.trans ha_lt_L.le⟩
    dsimp only [g_speed]
    rw [hst]
    refine ⟨?_, (hB_vel t ht).trans (le_max_left _ _)⟩
    have h1 := (hv_angle t ⟨ht.1, ht.2.trans ht₄_lt_t₃.le⟩).1
    have hcs : -⟪-θ₀, minimalCharVel H U u (γ₁ t)⟫_ℝ ≤
        ‖-θ₀‖ * ‖minimalCharVel H U u (γ₁ t)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    rw [hnegθ₀_norm, one_mul] at hcs
    linarith
  have hg_rc : ∀ s ∈ Set.Ico 0 a,
      Tendsto g_speed (nhdsWithin s (Set.Ioi s)) (nhds (g_speed s)) :=
    fun s hs ↦ (hγ₂_rc_vel s ⟨hs.1, hs.2.trans ha_lt_L⟩).norm
  obtain ⟨τ, hτ_lip, hτ_steep, hτ_maps, hτ_zero, hτ_deriv⟩ :=
    exists_lipschitz_rightDeriv_eq ha hb₁ hb₁₂ hg_mem hg_rc
  rw [isSteeplyIncreasingOn_def] at hτ_steep
  -- Step 4: Compose γ = γ₂ ∘ τ on [0, a / b₂]
  set t₀ := a / b₂
  have hb₂ : 0 < b₂ := hb₁.trans_le hb₁₂
  have ht₀ : 0 < t₀ := div_pos ha hb₂
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ₂ (τ t)
  refine ⟨t₀, ht₀, γ, b₂.toNNReal, ?_, ?_, ?_, ?_, ?_⟩
  · have hγ₂_lip_a : LipschitzOnWith 1 γ₂ (Set.Icc 0 a) :=
      (lipschitzWith_one_arcLengthReparam ht₄ hγ₁_lip₄).mono
        (Set.Icc_subset_Icc le_rfl ha_lt_L.le)
    have hcomp_lip : LipschitzOnWith (1 * b₂.toNNReal) (γ₂ ∘ τ) (Set.Icc 0 t₀) :=
      hγ₂_lip_a.comp hτ_lip hτ_maps
    simpa [γ, Function.comp_def, one_mul] using hcomp_lip
  · dsimp only [γ]
    rw [hτ_zero]
    have hlen0 : curveLengthOn γ₁ 0 0 = 0 :=
      le_antisymm (by simpa using curveLengthOn_le ht₄ hγ₁_lip₄ le_rfl le_rfl ht₄.le)
        (curveLengthOn_nonneg γ₁ 0 0)
    rw [← hlen0]
    exact (arcLengthReparam_curveLengthOn ht₄ hγ₁_lip₄ (Set.left_mem_Icc.2 ht₄.le)).trans hγ₁_zero
  · intro t ht
    have hτt_lt_a : τ t < a := by
      have hst := hτ_steep t ⟨ht.1, ht.2.le⟩ t₀ ⟨ht₀.le, le_rfl⟩ ht.2.le
      have hτt₀ := (hτ_maps ⟨ht₀.le, le_rfl⟩).2
      exact lt_of_lt_of_le (lt_add_of_pos_right (τ t) (mul_pos hb₁ (sub_pos.2 ht.2)))
        (hst.trans hτt₀)
    have hτt_mem : τ t ∈ Set.Ico 0 L := ⟨(hτ_maps ⟨ht.1, ht.2.le⟩).1, hτt_lt_a.trans ha_lt_L⟩
    have hmaps_ico : Set.MapsTo τ (Set.Ico t t₀) (Set.Ici (τ t)) := by
      intro s hs
      have hst := hτ_steep t ⟨ht.1, ht.2.le⟩ s ⟨ht.1.trans hs.1, hs.2.le⟩ hs.1
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hb₁.le (sub_nonneg.2 hs.1))) hst
    have hcomp := (hγ₂_deriv (τ t) hτt_mem).scomp t
      ((hτ_deriv t ht).mono Set.Ico_subset_Ici_self) hmaps_ico
    have hcomp' : HasDerivWithinAt γ (g_speed (τ t) • f_dir (γ₂ (τ t))) (Set.Ici t) t :=
      hcomp.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE ht.2)
    have hvel_eq : g_speed (τ t) • f_dir (γ₂ (τ t)) = minimalCharVel H U u (γ t) := by
      dsimp only [g_speed, f_dir, γ]
      have hpos : 0 < ‖minimalCharVel H U u (γ₂ (τ t))‖ :=
        hb₁.trans_le (hg_mem (τ t) ⟨hτt_mem.1, hτt_lt_a.le⟩).1
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rwa [hvel_eq] at hcomp'
  · intro t ht
    have hτt_lt_a : τ t < a := by
      have hst := hτ_steep t ⟨ht.1, ht.2.le⟩ t₀ ⟨ht₀.le, le_rfl⟩ ht.2.le
      have hτt₀ := (hτ_maps ⟨ht₀.le, le_rfl⟩).2
      exact lt_of_lt_of_le (lt_add_of_pos_right (τ t) (mul_pos hb₁ (sub_pos.2 ht.2)))
        (hst.trans hτt₀)
    have hτt_mem : τ t ∈ Set.Ico 0 L := ⟨(hτ_maps ⟨ht.1, ht.2.le⟩).1, hτt_lt_a.trans ha_lt_L⟩
    have hτ_tendsto : Tendsto τ (nhdsWithin t (Set.Ioi t))
        (nhdsWithin (τ t) (Set.Ioi (τ t))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont_t : ContinuousWithinAt τ (Set.Icc 0 t₀) t :=
          hτ_lip.continuousOn.continuousWithinAt ⟨ht.1, ht.2.le⟩
        have hmem_nhds : Set.Icc 0 t₀ ∈ nhdsWithin t (Set.Ioi t) := by
          filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht.2] with s (hs0 : t < s) hst₀
          exact ⟨ht.1.trans hs0.le, hst₀.2.le⟩
        exact hcont_t.tendsto.mono_left (nhdsWithin_le_iff.2 hmem_nhds)
      · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht.2] with s (hs0 : t < s) hst₀
        have hst := hτ_steep t ⟨ht.1, ht.2.le⟩ s ⟨ht.1.trans hs0.le, hst₀.2.le⟩ hs0.le
        exact lt_of_lt_of_le (lt_add_of_pos_right (τ t) (mul_pos hb₁ (sub_pos.2 hs0))) hst
    exact (hγ₂_rc_vel (τ t) hτt_mem).comp hτ_tendsto
  · intro t ht
    have hτt_L : τ t ∈ Set.Icc 0 L :=
      ⟨(hτ_maps ht).1, (hτ_maps ht).2.trans ha_lt_L.le⟩
    obtain ⟨r, hr, hγ₂_eq⟩ := hγ₂_to_γ₁ (τ t) hτt_L
    dsimp only [γ]
    rw [hγ₂_eq]
    exact hγ₁_sing r ⟨hr.1, hr.2.trans ht₄_lt_t₁.le⟩

/-- **Theorem 1.1 (`thm:existence`, uniformly concave case)**: for a `(-1)`-semiconcave viscosity
solution `u` on a convex open set $U \subseteq \mathbb{R}^2$, from every singular point
$x_0 \in \Sigma(u) \cap U$ there emanates a local Lipschitz strict singular characteristic
$\gamma : [0, t_0] \to \Sigma(u) \cap U$ with right derivative $v^\#(\gamma(t))$ and
right-continuous velocity $t \mapsto v^\#(\gamma(t))$. -/
theorem exists_strict_singular_characteristic_uniformly_concave
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) :
    ∃ t₀ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ K : ℝ≥0,
      LipschitzOnWith K γ (Set.Icc 0 t₀) ∧
      γ 0 = x₀ ∧
      (∀ t ∈ Set.Ico 0 t₀,
        HasDerivWithinAt γ (minimalCharVel H U u (γ t)) (Set.Ici t) t) ∧
      (∀ t ∈ Set.Ico 0 t₀,
        Filter.Tendsto (fun s ↦ minimalCharVel H U u (γ s))
          (nhdsWithin t (Set.Ioi t)) (nhds (minimalCharVel H U u (γ t)))) ∧
      (∀ t ∈ Set.Icc 0 t₀, γ t ∈ singularSet U u) := by
  by_cases hv : minimalCharVel H U u x₀ = 0
  · refine ⟨1, zero_lt_one, fun _ ↦ x₀, 0,
      LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp,
      rfl, fun t _ ↦ ?_, fun _ _ ↦ tendsto_const_nhds, fun _ _ ↦ hx₀⟩
    rw [hv]
    exact hasDerivWithinAt_const t (Set.Ici t) x₀
  · exact exists_strict_singular_characteristic_uniformly_concave_nonzero
      hH hHconv hu hUo hUc hsemi hx₀ hv

/-- **Theorem 1.1 (`thm:existence`, general open domain)**: for a locally semiconcave viscosity
solution `u` of $H(x, Du(x), u(x)) = 0$ on an open set $\Omega \subseteq \mathbb{R}^2$ with
$H \in C^1$ strictly convex in $p$, from every singular point $x_0 \in \Sigma(u)$ there exists
$t_0 > 0$ and a Lipschitz curve $\gamma : [0, t_0] \to \Sigma(u)$ with $\gamma(0) = x_0$,
$\dot{\gamma}^+(t) = v^\#(\gamma(t))$, and $\lim_{s \to t^+} v^\#(\gamma(s)) = v^\#(\gamma(t))$
for all $t \in [0, t_0)$. -/
theorem exists_strict_singular_characteristic
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Ω u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet Ω u) :
    ∃ t₀ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ K : ℝ≥0,
      LipschitzOnWith K γ (Set.Icc 0 t₀) ∧
      γ 0 = x₀ ∧
      (∀ t ∈ Set.Ico 0 t₀,
        HasDerivWithinAt γ (minimalCharVel H Ω u (γ t)) (Set.Ici t) t) ∧
      (∀ t ∈ Set.Ico 0 t₀,
        Filter.Tendsto (fun s ↦ minimalCharVel H Ω u (γ s))
          (nhdsWithin t (Set.Ioi t)) (nhds (minimalCharVel H Ω u (γ t)))) ∧
      (∀ t ∈ Set.Icc 0 t₀, γ t ∈ singularSet Ω u) := by
  obtain ⟨r, hr, C₀, _, hcb, hf2, hsemi, hw_sol⟩ :=
    exists_ball_uniformly_concave_viscosity_shift hu hx₀.1
  set B := Metric.ball x₀ r
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ((C₀ + 1) / 2) * ‖x‖ ^ 2
  set H_tilde := quadShiftHamiltonian H f
  set w := quadShiftSol u f
  have hB_sub_Ω : B ⊆ Ω := Metric.ball_subset_closedBall.trans hcb
  have hu_B : IsSemiconcaveViscositySol H B u :=
    isSemiconcaveViscositySol_of_subset hu Metric.isOpen_ball hB_sub_Ω
  have hsup_eq : ∀ x ∈ B, superdifferentialSet B u x = superdifferentialSet Ω u x :=
    fun x hx ↦ superdifferentialSet_eq_of_isOpen Metric.isOpen_ball hx hu.1 (hB_sub_Ω hx)
      EventuallyEq.rfl
  have hsing_B_eq : singularSet B u = singularSet Ω u ∩ B := by
    ext x
    simp only [mem_singularSet_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨hxB, hnot⟩ ↦ ⟨⟨hB_sub_Ω hxB, ?_⟩, hxB⟩,
      fun ⟨⟨_, hnot⟩, hxB⟩ ↦ ⟨hxB, ?_⟩⟩
    · rwa [← hsup_eq x hxB]
    · rwa [hsup_eq x hxB]
  have hx₀_B_w : x₀ ∈ singularSet B w := by
    rw [singularSet_quadShiftSol hf2, hsing_B_eq]
    exact ⟨hx₀, Metric.mem_ball_self hr⟩
  have hvel_eq : ∀ x ∈ B, minimalCharVel H_tilde B w x = minimalCharVel H Ω u x := by
    intro x hxB
    rw [minimalCharVel_quadShiftSol hH hHconv hu_B hf2 hxB,
      minimalCharVel_def, minimalCharVel_def]
    congr 1
    refine minimalSupergrad_eq_of_isMinOn hHconv hu_B hxB ?_ ?_
    · rw [hsup_eq x hxB]
      exact minimalSupergrad_mem hHconv hu (hB_sub_Ω hxB)
    · rw [hsup_eq x hxB]
      exact minimalSupergrad_isMinOn hHconv hu (hB_sub_Ω hxB)
  obtain ⟨t₀, ht₀, γ, K, hγ_lip, hγ_zero, hγ_deriv, hγ_rc, hγ_sing⟩ :=
    exists_strict_singular_characteristic_uniformly_concave
      (contDiff_one_quadShiftHamiltonian hH hf2)
      (isHamiltonianStrictConvexP_quadShiftHamiltonian hHconv)
      hw_sol Metric.isOpen_ball (convex_ball x₀ r) hsemi hx₀_B_w
  have hγ_B : ∀ t ∈ Set.Icc 0 t₀, γ t ∈ B := by
    intro t ht
    have h1 := hγ_sing t ht
    rw [singularSet_quadShiftSol hf2, hsing_B_eq] at h1
    exact h1.2
  refine ⟨t₀, ht₀, γ, K, hγ_lip, hγ_zero, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := hγ_deriv t ht
    rwa [hvel_eq (γ t) (hγ_B t ⟨ht.1, ht.2.le⟩)] at h1
  · intro t ht
    have h1 := hγ_rc t ht
    rw [hvel_eq (γ t) (hγ_B t ⟨ht.1, ht.2.le⟩)] at h1
    refine h1.congr' ?_
    have h_ico : ∀ᶠ s in nhdsWithin t (Set.Ioi t), s ∈ Set.Ioo t t₀ := Ioo_mem_nhdsGT ht.2
    filter_upwards [h_ico] with s hs
    exact hvel_eq (γ s) (hγ_B s ⟨ht.1.trans hs.1.le, hs.2.le⟩)
  · intro t ht
    have h1 := hγ_sing t ht
    rw [singularSet_quadShiftSol hf2, hsing_B_eq] at h1
    exact h1.1

/-- **Theorem 1.1 (`thm:existence`, global $\mathbb{R}^2$ domain)**: specialization of
`exists_strict_singular_characteristic` to $\Omega = \mathbb{R}^2$. -/
theorem exists_strict_singular_characteristic_univ
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H Set.univ u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet Set.univ u) :
    ∃ t₀ > 0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∃ K : ℝ≥0,
      LipschitzOnWith K γ (Set.Icc 0 t₀) ∧
      γ 0 = x₀ ∧
      (∀ t ∈ Set.Ico 0 t₀,
        HasDerivWithinAt γ (minimalCharVel H Set.univ u (γ t)) (Set.Ici t) t) ∧
      (∀ t ∈ Set.Ico 0 t₀,
        Filter.Tendsto (fun s ↦ minimalCharVel H Set.univ u (γ s))
          (nhdsWithin t (Set.Ioi t)) (nhds (minimalCharVel H Set.univ u (γ t)))) ∧
      (∀ t ∈ Set.Icc 0 t₀, γ t ∈ singularSet Set.univ u) :=
  exists_strict_singular_characteristic hH hHconv hu hx₀

end MainTheorem

end Papers.arxiv_2202_13629
