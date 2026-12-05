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

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Planar Exposed Faces and Asymptotics Along Inward Rays

Formalization of Section 3.2, Lemmas 3.6–3.7 (`lem:R2-1`, `lem:R2-2`) of Wei Cheng and Jiahui
Hong, *Local strict singular characteristics II: existence for stationary equation on
$\mathbb{R}^2$* (`arXiv:2202.13629`), under standard Lean axioms:

1. **Planar exposed-face segment structure (Lemma 3.6)**:
   `exists_exposedFace_minimalCharVel_eq_segment` shows that at a singular point
   $x_0 \in \Sigma(u) \cap U$ with $v^\#(x_0) \ne 0$ on $\mathbb{R}^2$,
   $\mathrm{epf}(D^+u(x_0), v^\#(x_0))$ is a non-degenerate closed segment $[p_1, p_2]$ with
   endpoints $p_1, p_2 \in D^*u(x_0)$ and $p^\#(x_0) \in (p_1, p_2)$.
2. **Asymptotics along inward rays from $(p_1, p_2)$ (Lemma 3.7)**:
   `tendsto_unit_secant_ray`, `eventually_reachableGradients_ray_near_endpoints`,
   `tendsto_minimalSupergrad_ray`, and `tendsto_minimalCharVel_ray` establish the secant
   direction limit, endpoint clustering of $D^*u(x(\eta(t)))$, and right-continuity of
   $p^\#(x(\eta(t)))$ and $v^\#(x(\eta(t)))$ as $t \to 0^+$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2202_13629

/-! ### Planar Geometry and Lemma 3.6 -/

section PlanarExposedFace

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

private lemma continuousOn_of_isSemiConcaveOn_two {U : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) : ContinuousOn u U := by
  have hq : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 / 2 : ℝ) * ‖y‖ ^ 2 := by fun_prop
  exact (hq.continuousOn.sub ((hsemi.convexOn_half_mul_norm_sq_sub hUc).continuousOn hUo)).congr
    fun y _ ↦ by simp only [Pi.sub_apply]; ring

/-- **Lemma 3.6 (`lem:R2-1`)**: on $\mathbb{R}^2$, if $x_0 \in \Sigma(u) \cap U$ and
$v^\#(x_0) \ne 0$, then there exist $p_1, p_2 \in D^*u(x_0)$ with $p_1 \ne p_2$ such that
$\mathrm{epf}(D^+u(x_0), v^\#(x_0)) = [p_1, p_2]$ and $p^\#(x_0) \in (p_1, p_2)$. -/
theorem exists_exposedFace_minimalCharVel_eq_segment
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) (hv : minimalCharVel H U u x₀ ≠ 0) :
    ∃ p₁ ∈ reachableGradients U u x₀, ∃ p₂ ∈ reachableGradients U u x₀,
      p₁ ≠ p₂ ∧
      exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) =
        segment ℝ p₁ p₂ ∧
      minimalSupergrad H U u x₀ ∈ openSegment ℝ p₁ p₂ := by
  set K := superdifferentialSet U u x₀
  set v := minimalCharVel H U u x₀
  set p₀ := minimalSupergrad H U u x₀
  set F := exposedFace K v
  have hKc : IsCompact K := isCompact_superdifferentialSet hUo hUc hsemi hx₀.1
  have hKconv : Convex ℝ K := convex_superdifferentialSet hUc hsemi hx₀.1
  have hFc : IsCompact F := isCompact_exposedFace hKc v
  have hFconv : Convex ℝ F := convex_exposedFace hKconv v
  have hp₀F : p₀ ∈ F := minimalSupergrad_mem_exposedFace hH hHconv hu hx₀.1
  have hp₀_not_reach : p₀ ∉ reachableGradients U u x₀ :=
    minimalSupergrad_notMem_reachableGradients hH hHconv hu hx₀
  have hF_not_sub : ¬F.Subsingleton := by
    intro hsub
    have hFeq : F = {p₀} := Set.ext fun q ↦ ⟨fun hq ↦ hsub hq hp₀F, fun hq ↦ hq ▸ hp₀F⟩
    have hp₀_ext : p₀ ∈ K.extremePoints ℝ :=
      mem_extremePoints_of_exposedFace_eq_singleton hKconv hFeq
    rw [(structure_of_superdifferential hH hHconv hu hx₀.1).1] at hp₀_ext
    exact hp₀_not_reach hp₀_ext
  obtain ⟨q₁, hq₁F, q₂, hq₂F, hqne⟩ := Set.not_subsingleton_iff.1 hF_not_sub
  set d := q₂ - q₁
  have hd_ne : d ≠ 0 := sub_ne_zero.2 hqne.symm
  have hinner_eq : ∀ q ∈ F, ⟪q - q₁, v⟫_ℝ = 0 := by
    intro q hqF
    rw [inner_sub_left]
    linarith [hqF.2 q₁ hq₁F.1, hq₁F.2 q hqF.1]
  have hdv : ⟪d, v⟫_ℝ = 0 := hinner_eq q₂ hq₂F
  let L : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ q₁ + t • d
  let S : Set ℝ := L ⁻¹' F
  have h0S : (0 : ℝ) ∈ S := by simp [S, L, hq₁F]
  have h1S : (1 : ℝ) ∈ S := by
    have : L 1 = q₂ := by simp [L, d]
    simp [S, this, hq₂F]
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hS_closed : IsClosed S := hFc.isClosed.preimage (by fun_prop)
  obtain ⟨R, hR⟩ := hFc.isBounded.subset_closedBall 0
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd_ne
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(R + ‖q₁‖) / ‖d‖, fun t ht ↦ ?_⟩
    have hL_norm : ‖q₁ + t • d‖ ≤ R := by
      simpa [dist_zero_right] using hR ht
    have ht_norm : |t| * ‖d‖ ≤ R + ‖q₁‖ := by
      calc |t| * ‖d‖ = ‖t • d‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖(q₁ + t • d) - q₁‖ := by congr 1; abel
        _ ≤ ‖q₁ + t • d‖ + ‖q₁‖ := norm_sub_le _ _
        _ ≤ R + ‖q₁‖ := by linarith
    rw [Real.norm_eq_abs]
    exact (le_div_iff₀ hd_pos).2 ht_norm
  have hSc : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hSconv : Convex ℝ S := by
    intro s₁ hs₁ s₂ hs₂ a b ha hb hab
    change L (a * s₁ + b * s₂) ∈ F
    have haff : L (a * s₁ + b * s₂) = a • L s₁ + b • L s₂ := by
      dsimp only [L]
      calc q₁ + (a * s₁ + b * s₂) • d
          = (1 : ℝ) • q₁ + (a * s₁ + b * s₂) • d := by rw [one_smul]
        _ = (a + b) • q₁ + (a * s₁ + b * s₂) • d := by rw [hab]
        _ = a • (q₁ + s₁ • d) + b • (q₁ + s₂ • d) := by module
    rw [haff]
    exact hFconv hs₁ hs₂ ha hb hab
  set t₁ := sInf S
  set t₂ := sSup S
  have ht₁S : t₁ ∈ S := hSc.sInf_mem hSne
  have ht₂S : t₂ ∈ S := hSc.sSup_mem hSne
  have ht₁_le_zero : t₁ ≤ 0 := csInf_le hSc.bddBelow h0S
  have hone_le_t₂ : 1 ≤ t₂ := le_csSup hSc.bddAbove h1S
  have ht₁_lt_t₂ : t₁ < t₂ := by linarith
  have hS_eq : S = Set.Icc t₁ t₂ :=
    Set.Subset.antisymm (fun t ht ↦ ⟨csInf_le hSc.bddBelow ht, le_csSup hSc.bddAbove ht⟩)
      (hSconv.ordConnected.out ht₁S ht₂S)
  set p₁ := L t₁
  set p₂ := L t₂
  have hp₁F : p₁ ∈ F := ht₁S
  have hp₂F : p₂ ∈ F := ht₂S
  have hp₁₂_ne : p₁ ≠ p₂ := by
    intro heq
    have hdiff0 : (t₂ - t₁) • d = 0 := by
      calc (t₂ - t₁) • d = L t₂ - L t₁ := by dsimp only [L]; module
        _ = p₂ - p₁ := rfl
        _ = 0 := sub_eq_zero.2 heq.symm
    rcases smul_eq_zero.1 hdiff0 with h0 | hd0
    · linarith
    · exact hd_ne hd0
  have hF_seg : F = segment ℝ p₁ p₂ := by
    refine Set.Subset.antisymm (fun q hqF ↦ ?_) (hFconv.segment_subset hp₁F hp₂F)
    obtain ⟨t, ht⟩ := exists_smul_eq_of_inner_eq_zero_two hv hd_ne hdv (hinner_eq q hqF)
    have htS : t ∈ S := by
      have hqt : L t = q := by dsimp only [L]; rw [← ht]; abel
      change L t ∈ F; rw [hqt]; exact hqF
    rw [hS_eq] at htS
    set a := (t₂ - t) / (t₂ - t₁)
    set b := (t - t₁) / (t₂ - t₁)
    have hden : 0 < t₂ - t₁ := sub_pos.2 ht₁_lt_t₂
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 htS.2) hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 htS.1) hden.le
    have hab : a + b = 1 := by
      dsimp only [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hcomb : a • p₁ + b • p₂ = q := by
      have hqt : L t = q := by dsimp only [L]; rw [← ht]; abel
      have h1 : a * t₁ + b * t₂ = t := by
        dsimp only [a, b]
        field_simp [hden.ne']
        ring
      calc a • p₁ + b • p₂
          = (a + b) • q₁ + (a * t₁ + b * t₂) • d := by dsimp only [p₁, p₂, L]; module
        _ = L t := by rw [hab, one_smul, h1]
        _ = q := hqt
    exact ⟨a, b, ha, hb, hab, hcomb⟩
  have hp_ext_of_seg : ∀ {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}, a₁ ≠ a₂ →
      F = segment ℝ a₁ a₂ → a₁ ∈ K.extremePoints ℝ := by
    intro a₁ a₂ hane hF_a
    rw [mem_extremePoints_iff_left]
    have ha₁F : a₁ ∈ F := by rw [hF_a]; exact left_mem_segment ℝ a₁ a₂
    refine ⟨ha₁F.1, fun r₁ hr₁ r₂ hr₂ hopen ↦ ?_⟩
    have hsub : segment ℝ r₁ r₂ ⊆ segment ℝ a₁ a₂ := by
      rw [← show exposedFace K v = segment ℝ a₁ a₂ from hF_a]
      exact segment_subset_exposedFace_of_mem_openSegment hKconv ha₁F hr₁ hr₂ hopen
    obtain ⟨c₁, d₁, hc₁, hd₁, hcd₁, hr₁_eq⟩ := hsub (left_mem_segment ℝ r₁ r₂)
    obtain ⟨c₂, d₂, hc₂, hd₂, hcd₂, hr₂_eq⟩ := hsub (right_mem_segment ℝ r₁ r₂)
    obtain ⟨a, b, ha, hb, hab, ha₁_eq⟩ := hopen
    have ha_diff : a₂ - a₁ ≠ 0 := sub_ne_zero.2 hane.symm
    have hcombo : (a * d₁ + b * d₂) • (a₂ - a₁) = 0 := by
      have h1 : a • r₁ + b • r₂ - a₁ = (a * d₁ + b * d₂) • (a₂ - a₁) := by
        rw [← hr₁_eq, ← hr₂_eq]
        have hc₁' : c₁ = 1 - d₁ := by linarith
        have hc₂' : c₂ = 1 - d₂ := by linarith
        have ha' : a = 1 - b := by linarith
        rw [hc₁', hc₂', ha']
        module
      rw [← h1, ha₁_eq, sub_self]
    have hcoeff0 : a * d₁ + b * d₂ = 0 := (smul_eq_zero.1 hcombo).resolve_right ha_diff
    have hd₁0 : d₁ = 0 := by
      have : a * d₁ = 0 := by nlinarith
      exact (mul_eq_zero.1 this).resolve_left ha.ne'
    have hc₁1 : c₁ = 1 := by linarith
    rw [hc₁1, hd₁0, one_smul, zero_smul, add_zero] at hr₁_eq
    exact hr₁_eq.symm
  have hstruct := (structure_of_superdifferential hH hHconv hu hx₀.1).1
  have hp₁_reach : p₁ ∈ reachableGradients U u x₀ :=
    hstruct ▸ hp_ext_of_seg hp₁₂_ne hF_seg
  have hp₂_reach : p₂ ∈ reachableGradients U u x₀ :=
    hstruct ▸ hp_ext_of_seg hp₁₂_ne.symm (hF_seg.trans (segment_symm ℝ p₁ p₂))
  have hp₀_open : p₀ ∈ openSegment ℝ p₁ p₂ := by
    obtain ⟨a, b, ha, hb, hab, hp₀_eq⟩ := (show p₀ ∈ segment ℝ p₁ p₂ from hF_seg ▸ hp₀F)
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [show b = 1 by linarith, zero_smul, one_smul, zero_add] at hp₀_eq
      exact False.elim (hp₀_not_reach (hp₀_eq ▸ hp₂_reach))
    · rcases hb.eq_or_lt with rfl | hb_pos
      · rw [show a = 1 by linarith, one_smul, zero_smul, add_zero] at hp₀_eq
        exact False.elim (hp₀_not_reach (hp₀_eq ▸ hp₁_reach))
      · exact ⟨a, b, ha_pos, hb_pos, hab, hp₀_eq⟩
  exact ⟨p₁, hp₁_reach, p₂, hp₂_reach, hp₁₂_ne, hF_seg, hp₀_open⟩

end PlanarExposedFace

/-! ### Lemma 3.7: Asymptotics Along Inward Rays -/

section RayAsymptotics

private lemma ray_in_image_eventually
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hsemi : TauCeti.IsSemiConcaveOn (-1) U u)
    {x₀ p₀ θ₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ U)
    (hp₀ : p₀ ∈ superdifferentialSet U u x₀) (hθ₀_norm : ‖θ₀‖ = 1) :
    ∃ δ₀ > 0, ∀ t ∈ Set.Ico (0 : ℝ) δ₀,
      p₀ + t • θ₀ ∈ superdiffProj '' superdiffGraph U u ∧
      invSuperdiffProjX U u (p₀ + t • θ₀) ∈ U ∧
      p₀ + t • θ₀ ∈ superdifferentialSet U u (invSuperdiffProjX U u (p₀ + t • θ₀)) ∧
      ‖invSuperdiffProjX U u (p₀ + t • θ₀) - x₀‖ ≤ t := by
  obtain ⟨δ₀, hδ₀, hball⟩ := superdifferentialSet_add_ball_subset_image hUo hUc hsemi hx₀
  have hp₀_im : p₀ ∈ superdiffProj '' superdiffGraph U u := ⟨(x₀, p₀), ⟨hx₀, hp₀⟩, rfl⟩
  have hx₀_eq : invSuperdiffProjX U u p₀ = x₀ := invSuperdiffProjX_eq_of_mem hUc hsemi hx₀ hp₀
  refine ⟨δ₀, hδ₀, fun t ht ↦ ?_⟩
  have ht_ball : p₀ + t • θ₀ ∈ Metric.ball p₀ δ₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1, hθ₀_norm, mul_one]
    exact ht.2
  have him := hball p₀ hp₀ ht_ball
  obtain ⟨hxU, hsup⟩ := invSuperdiffProjX_mem_and_supergrad him
  have hlip := norm_invSuperdiffProjX_sub_le hUc hsemi hp₀_im him
  rw [hx₀_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
    hθ₀_norm, mul_one] at hlip
  exact ⟨him, hxU, hsup, hlip⟩

private lemma ray_ne_x₀_of_mem_Ioo
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ v p₀ θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ exposedFace (superdifferentialSet U u x₀) v)
    (hθ₀_neg : ⟪θ₀, v⟫_ℝ < 0) {t : ℝ} (ht : 0 < t)
    (hsup : p₀ + t • θ₀ ∈ superdifferentialSet U u (invSuperdiffProjX U u (p₀ + t • θ₀))) :
    invSuperdiffProjX U u (p₀ + t • θ₀) ≠ x₀ := by
  intro hxeq
  rw [hxeq] at hsup
  have hle := hp₀.2 (p₀ + t • θ₀) hsup
  rw [inner_add_left, real_inner_smul_left] at hle
  nlinarith

private lemma tendsto_invSuperdiffProjX_ray
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hsemi : TauCeti.IsSemiConcaveOn (-1) U u)
    {x₀ p₀ θ₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ U)
    (hp₀ : p₀ ∈ superdifferentialSet U u x₀) (hθ₀_norm : ‖θ₀‖ = 1) :
    Filter.Tendsto (fun t : ℝ ↦ invSuperdiffProjX U u (p₀ + t • θ₀))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds x₀) := by
  obtain ⟨δ₀, hδ₀, hray⟩ := ray_in_image_eventually hUo hUc hsemi hx₀ hp₀ hθ₀_norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ((continuous_id (X := ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ₀] with t (ht0 : 0 < t) htδ
  exact (hray t ⟨ht0.le, htδ.2⟩).2.2.2

/-- **Lemma 3.7(1) (`lem:R2-2`)**: along $\eta(t) = p_0 + t \theta_0$ with $p_0 \in (p_1, p_2)$,
$|\theta_0| = 1$, and $\langle \theta_0, v^\#(x_0) \rangle < 0$, the unit secant direction
$(x(\eta(t)) - x_0) / |x(\eta(t)) - x_0|$ converges to $v^\#(x_0) / |v^\#(x_0)|$ as $t \to 0^+$. -/
theorem tendsto_unit_secant_ray
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) (hv : minimalCharVel H U u x₀ ≠ 0)
    {p₁ p₂ p₀ θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ reachableGradients U u x₀) (hp₂ : p₂ ∈ reachableGradients U u x₀)
    (hpne : p₁ ≠ p₂)
    (hface : exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) =
      segment ℝ p₁ p₂)
    (hp₀ : p₀ ∈ openSegment ℝ p₁ p₂) (hθ₀_norm : ‖θ₀‖ = 1)
    (hθ₀_neg : ⟪θ₀, minimalCharVel H U u x₀⟫_ℝ < 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ (‖invSuperdiffProjX U u (p₀ + t • θ₀) - x₀‖)⁻¹ •
        (invSuperdiffProjX U u (p₀ + t • θ₀) - x₀))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds ((‖minimalCharVel H U u x₀‖)⁻¹ • minimalCharVel H U u x₀)) := by
  have _ := hH; have _ := hHconv; have _ := hu; have _ := hp₁; have _ := hp₂
  set v := minimalCharVel H U u x₀
  set w₀ := (‖v‖)⁻¹ • v
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (‖invSuperdiffProjX U u (p₀ + t • θ₀) - x₀‖)⁻¹ •
      (invSuperdiffProjX U u (p₀ + t • θ₀) - x₀)
  have hp₀_face : p₀ ∈ exposedFace (superdifferentialSet U u x₀) v := by
    rw [hface]; exact openSegment_subset_segment ℝ p₁ p₂ hp₀
  have hp₁_face : p₁ ∈ exposedFace (superdifferentialSet U u x₀) v := by
    rw [hface]; exact left_mem_segment ℝ p₁ p₂
  have hp₂_face : p₂ ∈ exposedFace (superdifferentialSet U u x₀) v := by
    rw [hface]; exact right_mem_segment ℝ p₁ p₂
  have hp₁₂_v : ⟪p₂ - p₁, v⟫_ℝ = 0 := by
    rw [inner_sub_left]; linarith [hp₁_face.2 p₂ hp₂_face.1, hp₂_face.2 p₁ hp₁_face.1]
  obtain ⟨δ₀, hδ₀, hray⟩ := ray_in_image_eventually hUo hUc hsemi hx₀.1 hp₀_face.1 hθ₀_norm
  refine Filter.tendsto_iff_seq_tendsto.mpr fun ti hti ↦ ?_
  have hsubseq_unique : ∀ {φ : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin 2)},
      StrictMono φ → Tendsto (fun k ↦ g (ti (φ k))) atTop (nhds θ) → θ = w₀ := by
    intro φ θ hφ hθ_lim
    have hs_nhds : Tendsto (fun k ↦ ti (φ k)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      hti.comp hφ.tendsto_atTop
    obtain ⟨hs_lim0, hs_pos_ev⟩ := tendsto_nhdsWithin_iff.mp hs_nhds
    have hs_lt_ev := (tendsto_order.mp hs_lim0).2 δ₀ hδ₀
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hs_pos_ev.and hs_lt_ev)
    let s : ℕ → ℝ := fun k ↦ ti (φ (k + N))
    have hs_mem : ∀ k, s k ∈ Set.Ioo 0 δ₀ := fun k ↦ hN (k + N) (Nat.le_add_left N k)
    have hθ_shift : Tendsto (fun k ↦ g (s k)) atTop (nhds θ) :=
      hθ_lim.comp (tendsto_add_atTop_nat N)
    let xi : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ invSuperdiffProjX U u (p₀ + s k • θ₀)
    let pi : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ p₀ + s k • θ₀
    have hxi_prop : ∀ k, xi k ∈ U ∧ xi k ≠ x₀ ∧ pi k ∈ superdifferentialSet U u (xi k) := by
      intro k
      obtain ⟨_, hxU, hsup, _⟩ := hray (s k) ⟨(hs_mem k).1.le, (hs_mem k).2⟩
      exact ⟨hxU, ray_ne_x₀_of_mem_Ioo hp₀_face hθ₀_neg (hs_mem k).1 hsup, hsup⟩
    have hxi_lim : Tendsto xi atTop (nhds x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hray (s k) ⟨(hs_mem k).1.le, (hs_mem k).2⟩).2.2.2) ?_
      exact hs_lim0.comp (tendsto_add_atTop_nat N)
    have hpi_lim : Tendsto pi atTop (nhds p₀) := by
      have hs0 : Tendsto s atTop (nhds 0) :=
        hs_lim0.comp (tendsto_add_atTop_nat N)
      simpa [pi] using
        (tendsto_const_nhds (x := p₀)).add (hs0.smul (tendsto_const_nhds (x := θ₀)))
    have hp₀_θ : p₀ ∈ exposedFace (superdifferentialSet U u x₀) θ :=
      mem_exposedFace_of_tendsto_unit_secant hUo hUc hsemi hx₀.1 hxi_prop hxi_lim hθ_shift hpi_lim
    have hseg_θ := segment_subset_exposedFace_of_mem_openSegment
      (convex_superdifferentialSet hUc hsemi hx₀.1) hp₀_θ hp₁_face.1 hp₂_face.1 hp₀
    have hp₁_θ := hseg_θ (left_mem_segment ℝ p₁ p₂)
    have hp₂_θ := hseg_θ (right_mem_segment ℝ p₁ p₂)
    have hp₁₂_θ : ⟪p₂ - p₁, θ⟫_ℝ = 0 := by
      rw [inner_sub_left]; linarith [hp₁_θ.2 p₂ hp₂_θ.1, hp₂_θ.2 p₁ hp₁_θ.1]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_inner_eq_zero_two (sub_ne_zero.2 hpne.symm) hv
      ((real_inner_comm (p₂ - p₁) v).trans hp₁₂_v)
      ((real_inner_comm (p₂ - p₁) θ).trans hp₁₂_θ)
    have hg_norm : ∀ k, ‖g (s k)‖ = 1 := by
      intro k
      have hne : xi k - x₀ ≠ 0 := sub_ne_zero.2 (hxi_prop k).2.1
      have hpos : 0 < ‖xi k - x₀‖ := norm_pos_iff.2 hne
      dsimp only [g, xi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hθ_norm : ‖θ‖ = 1 :=
      tendsto_nhds_unique hθ_shift.norm (tendsto_const_nhds.congr fun k ↦ (hg_norm k).symm)
    have hc_abs : |c| * ‖v‖ = 1 := by
      rw [hc, norm_smul, Real.norm_eq_abs] at hθ_norm
      exact hθ_norm
    have hinner_nonpos : ⟪θ₀, θ⟫_ℝ ≤ 0 := by
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.inner hθ_shift) tendsto_const_nhds
        (Eventually.of_forall fun k ↦ ?_)
      have hmono := inner_supergrad_sub_le_neg_norm_sq hUc hsemi hx₀.1 (hxi_prop k).1
        hp₀_face.1 (hxi_prop k).2.2
      have hpi_sub : pi k - p₀ = s k • θ₀ := add_sub_cancel_left p₀ _
      dsimp only [g, xi]
      rw [hpi_sub, real_inner_smul_left] at hmono
      rw [real_inner_smul_right]
      have hpos_s : 0 < s k := (hs_mem k).1
      have hpos_n : 0 < ‖invSuperdiffProjX U u (p₀ + s k • θ₀) - x₀‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (hxi_prop k).2.1)
      have hle0 : ⟪θ₀, invSuperdiffProjX U u (p₀ + s k • θ₀) - x₀⟫_ℝ ≤ 0 := by
        nlinarith [sq_nonneg ‖invSuperdiffProjX U u (p₀ + s k • θ₀) - x₀‖]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos_n.le) hle0
    have hc_pos : 0 < c := by
      by_contra! hle
      have hc_eq : c = -((‖v‖)⁻¹) := by
        rw [abs_of_nonpos hle] at hc_abs
        have : (-c) * ‖v‖ = 1 := hc_abs
        linarith [show (-c) = (‖v‖)⁻¹ from eq_inv_of_mul_eq_one_left this]
      rw [hc, hc_eq, real_inner_smul_right] at hinner_nonpos
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      nlinarith [inv_pos.2 hv_pos]
    have hc_eq : c = (‖v‖)⁻¹ := by
      rw [abs_of_pos hc_pos] at hc_abs
      exact eq_inv_of_mul_eq_one_left hc_abs
    rw [hc, hc_eq]
  rw [Metric.tendsto_atTop]
  by_contra hnot_lim
  push Not at hnot_lim
  obtain ⟨ε, hε, hinf⟩ := hnot_lim
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
    (fun _ prev ↦ Classical.choose (hinf (prev + 1)))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hinf (ψ k + 1))).1
  have hψ_dist : ∀ k, ε ≤ dist (g (ti (ψ k))) w₀ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hinf 0)).2
    | succ k => exact (Classical.choose_spec (hinf (ψ k + 1))).2
  have hg_bdd : ∀ k, g (ti (ψ k)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [g]
    rcases eq_or_ne (invSuperdiffProjX U u (p₀ + ti (ψ k) • θ₀) - x₀) 0 with h0 | hne
    · simp [h0]
    · have hpos : 0 < ‖invSuperdiffProjX U u (p₀ + ti (ψ k) • θ₀) - x₀‖ := norm_pos_iff.2 hne
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  obtain ⟨θ, _, η_sub, hη_sub, hθ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).tendsto_subseq hg_bdd
  have hge : ε ≤ dist θ w₀ :=
    ge_of_tendsto' (hθ_lim.dist tendsto_const_nhds) fun k ↦ hψ_dist (η_sub k)
  rw [hsubseq_unique (hψ_mono.comp hη_sub) hθ_lim, dist_self] at hge
  linarith

private lemma eventually_superdifferentialSet_ray_subset_thickening_segment
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) (hv : minimalCharVel H U u x₀ ≠ 0)
    {p₁ p₂ p₀ θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ reachableGradients U u x₀) (hp₂ : p₂ ∈ reachableGradients U u x₀)
    (hpne : p₁ ≠ p₂)
    (hface : exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) =
      segment ℝ p₁ p₂)
    (hp₀ : p₀ ∈ openSegment ℝ p₁ p₂) (hθ₀_norm : ‖θ₀‖ = 1)
    (hθ₀_neg : ⟪θ₀, minimalCharVel H U u x₀⟫_ℝ < 0) :
    ∀ δ > 0, ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      superdifferentialSet U u (invSuperdiffProjX U u (p₀ + t • θ₀)) ⊆
        Metric.thickening δ (segment ℝ p₁ p₂) := by
  intro δ hδ
  set K := superdifferentialSet U u x₀
  set v := minimalCharVel H U u x₀
  set w₀ := (‖v‖)⁻¹ • v
  have hKc : IsCompact K := isCompact_superdifferentialSet hUo hUc hsemi hx₀.1
  have hp₁_face : p₁ ∈ exposedFace K v := by rw [hface]; exact left_mem_segment ℝ p₁ p₂
  have hp₀_face : p₀ ∈ exposedFace K v := by
    rw [hface]; exact openSegment_subset_segment ℝ p₁ p₂ hp₀
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set C_δ := K \ Metric.thickening (δ / 2) (segment ℝ p₁ p₂)
  have hC_compact : IsCompact C_δ := hKc.diff Metric.isOpen_thickening
  have hα_ex : ∃ α > 0, ∀ q ∈ C_δ, α ≤ ⟪q - p₁, w₀⟫_ℝ := by
    rcases C_δ.eq_empty_or_nonempty with hC_emp | hC_ne
    · exact ⟨1, zero_lt_one, fun q hq ↦ by simp [hC_emp] at hq⟩
    · have hlin_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) ↦ ⟪q - p₁, w₀⟫_ℝ) C_δ :=
        by fun_prop
      obtain ⟨q_min, hq_min_mem, hq_min⟩ := hC_compact.exists_isMinOn hC_ne hlin_cont
      have hpos_min : 0 < ⟪q_min - p₁, w₀⟫_ℝ := by
        have hge0 : 0 ≤ ⟪q_min - p₁, v⟫_ℝ := by
          rw [inner_sub_left]; linarith [hp₁_face.2 q_min hq_min_mem.1]
        have hne0 : ⟪q_min - p₁, v⟫_ℝ ≠ 0 := by
          intro heq0
          rw [inner_sub_left] at heq0
          have hq_face : q_min ∈ exposedFace K v :=
            ⟨hq_min_mem.1, fun y hy ↦ by linarith [hp₁_face.2 y hy]⟩
          rw [hface] at hq_face
          exact hq_min_mem.2 (Metric.self_subset_thickening (half_pos hδ) _ hq_face)
        dsimp only [w₀]
        rw [real_inner_smul_right]
        exact mul_pos (inv_pos.2 hv_pos) (lt_of_le_of_ne hge0 (Ne.symm hne0))
      exact ⟨⟪q_min - p₁, w₀⟫_ℝ, hpos_min, fun q hq ↦ hq_min hq⟩
  obtain ⟨α, hα, hα_bound⟩ := hα_ex
  set α' := min α (δ / 2)
  have hα' : 0 < α' := lt_min hα (half_pos hδ)
  obtain ⟨M, hM_pos, hM⟩ :=
    (hKc.image (continuous_id.sub continuous_const)).isBounded.exists_pos_norm_le
  obtain ⟨δ₀, hδ₀, hray⟩ := ray_in_image_eventually hUo hUc hsemi hx₀.1 hp₀_face.1 hθ₀_norm
  have hlim_x := tendsto_invSuperdiffProjX_ray hUo hUc hsemi hx₀.1 hp₀_face.1 hθ₀_norm
  have husc := hlim_x.eventually
    (upperSemicontinuous_superdifferentialSet hUo hUc hsemi hx₀.1 (half_pos hα'))
  have hsec := tendsto_unit_secant_ray hH hHconv hu hUo hUc hsemi hx₀ hv hp₁ hp₂ hpne
    hface hp₀ hθ₀_norm hθ₀_neg
  have hsec_ball := Metric.tendsto_nhds.1 hsec (α' / (4 * (M + α' + 1))) (by positivity)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ₀, husc, hsec_ball]
    with t (ht0 : 0 < t) htδ ht_usc ht_sec p hp_sup
  obtain ⟨q, hqK, hpq⟩ := Metric.mem_thickening_iff.1 (ht_usc hp_sup)
  have hpq_norm : ‖q - p‖ < α' / 2 := by rwa [← dist_eq_norm, dist_comm]
  have hq_norm : ‖q - p₁‖ ≤ M := hM (q - p₁) ⟨q, hqK, rfl⟩
  have hp_norm : ‖p - p₁‖ ≤ M + α' + 1 := by
    calc ‖p - p₁‖ = ‖(q - p₁) - (q - p)‖ := by congr 1; abel
      _ ≤ ‖q - p₁‖ + ‖q - p‖ := norm_sub_le _ _
      _ ≤ M + α' / 2 := add_le_add hq_norm hpq_norm.le
      _ ≤ M + α' + 1 := by linarith
  obtain ⟨_, hxU, _, _⟩ := hray t ⟨ht0.le, htδ.2⟩
  have hmono := inner_supergrad_sub_le_neg_norm_sq hUc hsemi hx₀.1 hxU hp₁_face.1 hp_sup
  set g_t := (‖invSuperdiffProjX U u (p₀ + t • θ₀) - x₀‖)⁻¹ •
    (invSuperdiffProjX U u (p₀ + t • θ₀) - x₀)
  have hinner_gt : ⟪p - p₁, g_t⟫_ℝ ≤ 0 := by
    dsimp only [g_t]
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _))
      (by linarith [sq_nonneg ‖invSuperdiffProjX U u (p₀ + t • θ₀) - x₀‖])
  have hw₀_norm : ‖w₀‖ = 1 := by
    dsimp only [w₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hgt_w₀ : ‖g_t - w₀‖ < α' / (4 * (M + α' + 1)) := by rwa [← dist_eq_norm]
  have hinner_q : ⟪q - p₁, w₀⟫_ℝ < α' := by
    have hsplit : ⟪q - p₁, w₀⟫_ℝ =
        ⟪q - p, w₀⟫_ℝ + ⟪p - p₁, w₀ - g_t⟫_ℝ + ⟪p - p₁, g_t⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left, inner_sub_left, inner_sub_left]
      ring
    have h1 : ⟪q - p, w₀⟫_ℝ ≤ ‖q - p‖ * ‖w₀‖ := real_inner_le_norm _ _
    have h2 : ⟪p - p₁, w₀ - g_t⟫_ℝ ≤ ‖p - p₁‖ * ‖w₀ - g_t‖ := real_inner_le_norm _ _
    have hgt_w₀' : ‖w₀ - g_t‖ ≤ α' / (4 * (M + α' + 1)) := by
      rw [norm_sub_rev]; exact hgt_w₀.le
    have h2' : ‖p - p₁‖ * ‖w₀ - g_t‖ ≤ (M + α' + 1) * (α' / (4 * (M + α' + 1))) :=
      mul_le_mul hp_norm hgt_w₀' (norm_nonneg _) (by positivity)
    have h2'' : (M + α' + 1) * (α' / (4 * (M + α' + 1))) = α' / 4 := by
      field_simp [show M + α' + 1 ≠ 0 by positivity]
    rw [hw₀_norm, mul_one] at h1
    linarith
  have hq_thick : q ∈ Metric.thickening (δ / 2) (segment ℝ p₁ p₂) := by
    by_contra hq_not
    have hq_C : q ∈ C_δ := ⟨hqK, hq_not⟩
    linarith [hα_bound q hq_C, min_le_left α (δ / 2)]
  obtain ⟨z, hz_seg, hqz⟩ := Metric.mem_thickening_iff.1 hq_thick
  refine Metric.mem_thickening_iff.2 ⟨z, hz_seg, ?_⟩
  calc dist p z ≤ dist p q + dist q z := dist_triangle p q z
    _ < α' / 2 + δ / 2 := add_lt_add hpq hqz
    _ ≤ (δ / 2) / 2 + δ / 2 := by linarith [min_le_right α (δ / 2)]
    _ < δ := by linarith

/-- **Lemma 3.7(2) (`lem:R2-2`)**: for every $\varepsilon > 0$, for all sufficiently small
$t > 0$, $D^*u(x(\eta(t))) \subseteq B_\varepsilon(p_1) \cup B_\varepsilon(p_2)$ and
$D^*u(x(\eta(t)))$ meets both $B_\varepsilon(p_1)$ and $B_\varepsilon(p_2)$. -/
theorem eventually_reachableGradients_ray_near_endpoints
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) (hv : minimalCharVel H U u x₀ ≠ 0)
    {p₁ p₂ p₀ θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ reachableGradients U u x₀) (hp₂ : p₂ ∈ reachableGradients U u x₀)
    (hpne : p₁ ≠ p₂)
    (hface : exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) =
      segment ℝ p₁ p₂)
    (hp₀ : p₀ ∈ openSegment ℝ p₁ p₂) (hθ₀_norm : ‖θ₀‖ = 1)
    (hθ₀_neg : ⟪θ₀, minimalCharVel H U u x₀⟫_ℝ < 0) :
    ∀ ε > 0, ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      reachableGradients U u (invSuperdiffProjX U u (p₀ + t • θ₀)) ⊆
        Metric.ball p₁ ε ∪ Metric.ball p₂ ε ∧
      (reachableGradients U u
        (invSuperdiffProjX U u (p₀ + t • θ₀)) ∩ Metric.ball p₁ ε).Nonempty ∧
      (reachableGradients U u
        (invSuperdiffProjX U u (p₀ + t • θ₀)) ∩ Metric.ball p₂ ε).Nonempty := by
  intro ε hε
  have hp₀_copy : p₀ ∈ openSegment ℝ p₁ p₂ := hp₀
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
  set ε' := min ε (min (‖p₂ - p₁‖ / 2) (min (dist p₀ p₁ / 3) (dist p₀ p₂ / 3)))
  have hε' : 0 < ε' := lt_min hε (lt_min (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hpne.symm)))
    (lt_min (div_pos (dist_pos.2 hp₀_ne₁) (by norm_num))
      (div_pos (dist_pos.2 hp₀_ne₂) (by norm_num))))
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_len : ε' ≤ ‖p₂ - p₁‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_d₁ : ε' ≤ dist p₀ p₁ / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε'_d₂ : ε' ≤ dist p₀ p₂ / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set d := p₂ - p₁
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hpne.symm)
  set q₀ := (‖d‖)⁻¹ • d
  set J := segment ℝ (p₁ + (ε' / 2) • q₀) (p₂ - (ε' / 2) • q₀)
  have hJ_sub : J ⊆ singularSupergradLocus U u := by
    intro z hz
    obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂, rfl⟩ := hz
    set ρ := ε' / (2 * ‖d‖)
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt_half : ρ < 1 / 2 := by
      dsimp only [ρ]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    set s := c₁ * ρ + c₂ * (1 - ρ)
    have hs_pos : 0 < s := by
      have : ρ ≤ s := by nlinarith
      linarith
    have hs_lt_one : s < 1 := by
      have : s ≤ 1 - ρ := by nlinarith
      linarith
    have hz_eq : c₁ • (p₁ + (ε' / 2) • q₀) + c₂ • (p₂ - (ε' / 2) • q₀) =
        (1 - s) • p₁ + s • p₂ := by
      have hρd : (ε' / 2) • q₀ = ρ • d := by
        dsimp only [q₀, ρ]; rw [smul_smul]; congr 1; field_simp [hd_pos.ne']
      rw [hρd]
      calc c₁ • (p₁ + ρ • d) + c₂ • (p₂ - ρ • d)
          = (c₁ + c₂) • p₁ + (c₁ * ρ + c₂ * (1 - ρ)) • d := by dsimp only [d]; module
        _ = (1 - s) • p₁ + s • p₂ := by rw [hc₁₂]; dsimp only [s, d]; module
    rw [hz_eq]
    have hz_open : (1 - s) • p₁ + s • p₂ ∈ openSegment ℝ p₁ p₂ :=
      ⟨1 - s, s, sub_pos.2 hs_lt_one, hs_pos, sub_add_cancel 1 s, rfl⟩
    have hz_sup : (1 - s) • p₁ + s • p₂ ∈ superdifferentialSet U u x₀ := by
      have hmem_face : (1 - s) • p₁ + s • p₂ ∈
          exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) := by
        rw [hface]; exact openSegment_subset_segment ℝ p₁ p₂ hz_open
      exact hmem_face.1
    have hxz : invSuperdiffProjX U u ((1 - s) • p₁ + s • p₂) = x₀ :=
      invSuperdiffProjX_eq_of_mem hUc hsemi hx₀.1 hz_sup
    refine ⟨⟨(x₀, (1 - s) • p₁ + s • p₂), ⟨hx₀.1, hz_sup⟩, rfl⟩, ?_⟩
    rw [hxz]
    refine ⟨hz_sup, fun hz_reach ↦ ?_⟩
    rw [← (structure_of_superdifferential hH hHconv hu hx₀.1).1, mem_extremePoints_iff_left]
      at hz_reach
    have hp₁_eq := hz_reach.2 p₁
      (reachableGradients_subset_superdifferentialSet hUo hUc hsemi hx₀.1 hp₁) p₂
      (reachableGradients_subset_superdifferentialSet hUo hUc hsemi hx₀.1 hp₂) hz_open
    have hs_d0 : s • d = 0 := by
      calc s • d = (1 - s) • p₁ + s • p₂ - (1 - s + s) • p₁ := by dsimp only [d]; module
        _ = (1 - s) • p₁ + s • p₂ - p₁ := by rw [sub_add_cancel 1 s, one_smul]
        _ = 0 := sub_eq_zero.2 hp₁_eq.symm
    rcases smul_eq_zero.1 hs_d0 with hs0 | hd0
    · linarith
    · exact hpne (sub_eq_zero.1 hd0).symm
  have hJc : IsCompact J := by
    dsimp only [J]
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ₁, hδ₁, hJ_thick⟩ := hJc.exists_thickening_subset_open
    (isOpen_singularSupergradLocus hH hHconv hu hUo hUc hsemi) hJ_sub
  set δ := min δ₁ (ε' / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hε')
  have hp₀_face : p₀ ∈ exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) := by
    rw [hface]; exact openSegment_subset_segment ℝ p₁ p₂ hp₀
  obtain ⟨δ₀, hδ₀, hray⟩ := ray_in_image_eventually hUo hUc hsemi hx₀.1 hp₀_face.1 hθ₀_norm
  have hstep1 := eventually_superdifferentialSet_ray_subset_thickening_segment
    hH hHconv hu hUo hUc hsemi hx₀ hv hp₁ hp₂ hpne hface hp₀ hθ₀_norm hθ₀_neg δ hδ
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min hδ₀ hε'), hstep1]
    with t (ht0 : 0 < t) ht_small hsup_sub
  have ht_δ₀ : t < δ₀ := lt_of_lt_of_le ht_small.2 (min_le_left _ _)
  have ht_ε' : t < ε' := lt_of_lt_of_le ht_small.2 (min_le_right _ _)
  obtain ⟨_, hxU, _, _⟩ := hray t ⟨ht0.le, ht_δ₀⟩
  set xt := invSuperdiffProjX U u (p₀ + t • θ₀)
  have hreach_sub : reachableGradients U u xt ⊆ Metric.ball p₁ ε' ∪ Metric.ball p₂ ε' := by
    intro q hq_reach
    have hq_sup : q ∈ superdifferentialSet U u xt :=
      reachableGradients_subset_superdifferentialSet hUo hUc hsemi hxU hq_reach
    have hq_not_locus : q ∉ singularSupergradLocus U u := by
      intro hq_loc
      have hxq : invSuperdiffProjX U u q = xt := invSuperdiffProjX_eq_of_mem hUc hsemi hxU hq_sup
      exact (hxq ▸ hq_loc.2.2) hq_reach
    obtain ⟨z, hz_seg, hqz⟩ := Metric.mem_thickening_iff.1 (hsup_sub hq_sup)
    have hz_not_J : z ∉ J := fun hzJ ↦
      hq_not_locus (hJ_thick (Metric.mem_thickening_iff.2 ⟨z, hzJ, hqz.trans_le (min_le_left _ _)⟩))
    obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂, rfl⟩ := hz_seg
    set ρ := ε' / (2 * ‖d‖)
    have hρd : (ε' / 2) • q₀ = ρ • d := by
      dsimp only [q₀, ρ]; rw [smul_smul]; congr 1; field_simp [hd_pos.ne']
    have hc₂_cases : c₂ < ρ ∨ 1 - ρ < c₂ := by
      by_contra hmid
      push Not at hmid
      apply hz_not_J
      set u₁ := (1 - ρ - c₂) / (1 - 2 * ρ)
      set u₂ := (c₂ - ρ) / (1 - 2 * ρ)
      have hρ_lt : ρ < 1 / 2 := by
        dsimp only [ρ]; rw [div_lt_iff₀ (by positivity)]; linarith
      have hden : 0 < 1 - 2 * ρ := by linarith
      have hu_sum : u₁ + u₂ = 1 := by
        dsimp only [u₁, u₂]
        rw [← add_div, show 1 - ρ - c₂ + (c₂ - ρ) = 1 - 2 * ρ by ring, div_self hden.ne']
      have hu_val : u₁ * ρ + u₂ * (1 - ρ) = c₂ := by
        dsimp only [u₁, u₂]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show (1 - ρ - c₂) * ρ + (c₂ - ρ) * (1 - ρ) = c₂ * (1 - 2 * ρ) by ring,
          mul_div_cancel_right₀ _ hden.ne']
      refine ⟨u₁, u₂, div_nonneg (by linarith) hden.le, div_nonneg (by linarith) hden.le,
        hu_sum, ?_⟩
      rw [hρd]
      calc u₁ • (p₁ + ρ • d) + u₂ • (p₂ - ρ • d)
          = (u₁ + u₂) • p₁ + (u₁ * ρ + u₂ * (1 - ρ)) • d := by dsimp only [d]; module
        _ = (c₁ + c₂) • p₁ + c₂ • d := by rw [hu_sum, hu_val, hc₁₂]
        _ = c₁ • p₁ + c₂ • p₂ := by dsimp only [d]; module
    rcases hc₂_cases with hlt₁ | hgt₂
    · left
      rw [Metric.mem_ball]
      have hz_p₁ : dist (c₁ • p₁ + c₂ • p₂) p₁ < ε' / 2 := by
        rw [dist_eq_norm]
        have heq : c₁ • p₁ + c₂ • p₂ - p₁ = c₂ • d := by
          calc c₁ • p₁ + c₂ • p₂ - p₁ = c₁ • p₁ + c₂ • p₂ - (c₁ + c₂) • p₁ := by rw [hc₁₂, one_smul]
            _ = c₂ • d := by dsimp only [d]; module
        rw [heq, norm_smul, Real.norm_of_nonneg hc₂]
        calc c₂ * ‖d‖ < ρ * ‖d‖ := mul_lt_mul_of_pos_right hlt₁ hd_pos
          _ = ε' / 2 := by dsimp only [ρ]; field_simp [hd_pos.ne']
      calc dist q p₁
          ≤ dist q (c₁ • p₁ + c₂ • p₂) + dist (c₁ • p₁ + c₂ • p₂) p₁ := dist_triangle _ _ _
        _ < δ + ε' / 2 := add_lt_add hqz hz_p₁
        _ ≤ ε' / 2 + ε' / 2 := by linarith [min_le_right δ₁ (ε' / 2)]
        _ = ε' := add_halves ε'
    · right
      rw [Metric.mem_ball]
      have hz_p₂ : dist (c₁ • p₁ + c₂ • p₂) p₂ < ε' / 2 := by
        rw [dist_eq_norm]
        have heq : c₁ • p₁ + c₂ • p₂ - p₂ = -(c₁ • d) := by
          calc c₁ • p₁ + c₂ • p₂ - p₂ = c₁ • p₁ + c₂ • p₂ - (c₁ + c₂) • p₂ := by rw [hc₁₂, one_smul]
            _ = -(c₁ • d) := by dsimp only [d]; module
        rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hc₁]
        have hc₁_lt : c₁ < ρ := by linarith
        calc c₁ * ‖d‖ < ρ * ‖d‖ := mul_lt_mul_of_pos_right hc₁_lt hd_pos
          _ = ε' / 2 := by dsimp only [ρ]; field_simp [hd_pos.ne']
      calc dist q p₂
          ≤ dist q (c₁ • p₁ + c₂ • p₂) + dist (c₁ • p₁ + c₂ • p₂) p₂ := dist_triangle _ _ _
        _ < δ + ε' / 2 := add_lt_add hqz hz_p₂
        _ ≤ ε' / 2 + ε' / 2 := by linarith [min_le_right δ₁ (ε' / 2)]
        _ = ε' := add_halves ε'
  have hη_dist : dist (p₀ + t • θ₀) p₀ < ε' := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le,
      hθ₀_norm, mul_one]
    exact ht_ε'
  have hne₁ : (reachableGradients U u xt ∩ Metric.ball p₁ ε').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub₂ : reachableGradients U u xt ⊆ Metric.ball p₂ ε' := by
      intro q hq
      rcases hreach_sub hq with h1 | h2
      · exact False.elim (Set.eq_empty_iff_forall_notMem.1 hemp q ⟨hq, h1⟩)
      · exact h2
    have hsup_sub₂ : superdifferentialSet U u xt ⊆ Metric.ball p₂ ε' := by
      rw [superdifferentialSet_eq_convexHull_reachableGradients hUo hUc hsemi hxU]
      exact convexHull_min hsub₂ (convex_ball p₂ ε')
    have hη_mem : p₀ + t • θ₀ ∈ superdifferentialSet U u xt :=
      (hray t ⟨ht0.le, ht_δ₀⟩).2.2.1
    have hdist₂ : dist (p₀ + t • θ₀) p₂ < ε' := Metric.mem_ball.1 (hsup_sub₂ hη_mem)
    linarith [dist_triangle_left p₀ p₂ (p₀ + t • θ₀)]
  have hne₂ : (reachableGradients U u xt ∩ Metric.ball p₂ ε').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub₁ : reachableGradients U u xt ⊆ Metric.ball p₁ ε' := by
      intro q hq
      rcases hreach_sub hq with h1 | h2
      · exact h1
      · exact False.elim (Set.eq_empty_iff_forall_notMem.1 hemp q ⟨hq, h2⟩)
    have hsup_sub₁ : superdifferentialSet U u xt ⊆ Metric.ball p₁ ε' := by
      rw [superdifferentialSet_eq_convexHull_reachableGradients hUo hUc hsemi hxU]
      exact convexHull_min hsub₁ (convex_ball p₁ ε')
    have hη_mem : p₀ + t • θ₀ ∈ superdifferentialSet U u xt :=
      (hray t ⟨ht0.le, ht_δ₀⟩).2.2.1
    have hdist₁ : dist (p₀ + t • θ₀) p₁ < ε' := Metric.mem_ball.1 (hsup_sub₁ hη_mem)
    linarith [dist_triangle_left p₀ p₁ (p₀ + t • θ₀)]
  refine ⟨hreach_sub.trans (Set.union_subset_union (Metric.ball_subset_ball hε'_le_ε)
    (Metric.ball_subset_ball hε'_le_ε)), ?_, ?_⟩
  · obtain ⟨q, hqR, hqB⟩ := hne₁
    exact ⟨q, hqR, Metric.ball_subset_ball hε'_le_ε hqB⟩
  · obtain ⟨q, hqR, hqB⟩ := hne₂
    exact ⟨q, hqR, Metric.ball_subset_ball hε'_le_ε hqB⟩

/-- **Lemma 3.7(3) (`lem:R2-2`, minimal supergradient limit)**:
$p^\#(x(\eta(t))) \to p^\#(x_0)$ as $t \to 0^+$. -/
theorem tendsto_minimalSupergrad_ray
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) (hv : minimalCharVel H U u x₀ ≠ 0)
    {p₁ p₂ p₀ θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ reachableGradients U u x₀) (hp₂ : p₂ ∈ reachableGradients U u x₀)
    (hpne : p₁ ≠ p₂)
    (hface : exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) =
      segment ℝ p₁ p₂)
    (hp₀ : p₀ ∈ openSegment ℝ p₁ p₂) (hθ₀_norm : ‖θ₀‖ = 1)
    (hθ₀_neg : ⟪θ₀, minimalCharVel H U u x₀⟫_ℝ < 0) :
    Filter.Tendsto (fun t : ℝ ↦ minimalSupergrad H U u (invSuperdiffProjX U u (p₀ + t • θ₀)))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (minimalSupergrad H U u x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := superdifferentialSet U u x₀
  set p_star := minimalSupergrad H U u x₀
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ H (x₀, p, u x₀)
  have hKc : IsCompact K := isCompact_superdifferentialSet hUo hUc hsemi hx₀.1
  have hf_cont : Continuous f :=
    hH.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  set C := K \ Metric.ball p_star (ε / 2)
  have hCc : IsCompact C := hKc.diff Metric.isOpen_ball
  have hδ_ex : ∃ δ > 0, ∀ p ∈ C, f p_star + δ ≤ f p := by
    rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
    · exact ⟨1, zero_lt_one, fun p hp ↦ by simp [hC_emp] at hp⟩
    · obtain ⟨p_min, hp_min_C, hp_min⟩ := hCc.exists_isMinOn hC_ne hf_cont.continuousOn
      have hne_star : p_min ≠ p_star := by
        intro heq
        exact hp_min_C.2 (heq ▸ Metric.mem_ball_self (half_pos hε))
      have hgt : f p_star < f p_min := by
        have hle : f p_star ≤ f p_min := minimalSupergrad_isMinOn hHconv hu hx₀.1 hp_min_C.1
        refine lt_of_le_of_ne hle fun heq ↦ hne_star ?_
        have hmin_all : IsMinOn f K p_min := by
          intro y hy
          have hy_le : f p_star ≤ f y := minimalSupergrad_isMinOn hHconv hu hx₀.1 hy
          exact heq ▸ hy_le
        exact ((hHconv x₀ (u x₀)).subset (Set.subset_univ K)
          (convex_superdifferentialSet hUc hsemi hx₀.1)).eq_of_isMinOn
          hmin_all (minimalSupergrad_isMinOn hHconv hu hx₀.1) hp_min_C.1
          (minimalSupergrad_mem hHconv hu hx₀.1)
      exact ⟨f p_min - f p_star, sub_pos.2 hgt, fun p hp ↦ by
        have hp_le : f p_min ≤ f p := hp_min hp
        linarith⟩
  obtain ⟨δ, hδ, hδ_bound⟩ := hδ_ex
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((hf_cont.continuousAt (x := p_star)).eventually
      (Iio_mem_nhds (by linarith : f p_star < f p_star + δ / 3)))
  have hopen_C : IsOpen {p | f p_star + 2 * δ / 3 < f p} :=
    isOpen_lt continuous_const hf_cont
  have hC_sub_open : C ⊆ {p | f p_star + 2 * δ / 3 < f p} := fun p hp ↦ by
    have := hδ_bound p hp
    change f p_star + 2 * δ / 3 < f p
    linarith
  obtain ⟨r₂, hr₂, hr₂_thick⟩ := hCc.exists_thickening_subset_open hopen_C hC_sub_open
  set ε₁ := min (ε / 2) (min r₁ r₂)
  have hε₁ : 0 < ε₁ := lt_min (half_pos hε) (lt_min hr₁ hr₂)
  have hp_star_open : p_star ∈ openSegment ℝ p₁ p₂ := by
    have hseg_eq : segment ℝ p₁ p₂ =
        exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) := hface.symm
    have hp_star_face : p_star ∈
        exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) :=
      minimalSupergrad_mem_exposedFace hH hHconv hu hx₀.1
    obtain ⟨a_s, b_s, ha_s, hb_s, hab_s, hp_star_eq⟩ :=
      (show p_star ∈ segment ℝ p₁ p₂ from hseg_eq ▸ hp_star_face)
    dsimp only [p_star] at hp_star_eq
    rcases ha_s.eq_or_lt with rfl | ha_pos
    · have hb1 : b_s = 1 := by linarith
      rw [hb1, zero_smul, one_smul, zero_add] at hp_star_eq
      exact False.elim (minimalSupergrad_notMem_reachableGradients hH hHconv hu hx₀
        (hp_star_eq ▸ hp₂))
    · rcases hb_s.eq_or_lt with rfl | hb_pos
      · have ha1 : a_s = 1 := by linarith
        rw [ha1, one_smul, zero_smul, add_zero] at hp_star_eq
        exact False.elim (minimalSupergrad_notMem_reachableGradients hH hHconv hu hx₀
          (hp_star_eq ▸ hp₁))
      · exact ⟨a_s, b_s, ha_pos, hb_pos, hab_s, hp_star_eq⟩
  obtain ⟨a_s, b_s, ha_s, hb_s, hab_s, hp_star_eq⟩ := hp_star_open
  have hp₀_face : p₀ ∈ exposedFace K (minimalCharVel H U u x₀) := by
    rw [hface]; exact openSegment_subset_segment ℝ p₁ p₂ hp₀
  obtain ⟨δ₀, hδ₀, hray⟩ := ray_in_image_eventually hUo hUc hsemi hx₀.1 hp₀_face.1 hθ₀_norm
  have hstep1 := eventually_superdifferentialSet_ray_subset_thickening_segment
    hH hHconv hu hUo hUc hsemi hx₀ hv hp₁ hp₂ hpne hface hp₀ hθ₀_norm hθ₀_neg ε₁ hε₁
  have hstep2 := eventually_reachableGradients_ray_near_endpoints
    hH hHconv hu hUo hUc hsemi hx₀ hv hp₁ hp₂ hpne hface hp₀ hθ₀_norm hθ₀_neg ε₁ hε₁
  set box := Metric.closedBall x₀ 1 ×ˢ
    (closure (Metric.thickening ε₁ K) ×ˢ Metric.closedBall (u x₀) 1)
  have hbox_compact : IsCompact box :=
    (isCompact_closedBall x₀ 1).prod
      ((hKc.isBounded.thickening.isCompact_closure).prod (isCompact_closedBall (u x₀) 1))
  have hunif := hbox_compact.uniformContinuousOn_of_continuous hH.continuous.continuousOn
  obtain ⟨η_u, hη_u, hunif_bound⟩ := Metric.uniformContinuousOn_iff.1 hunif (δ / 6) (by positivity)
  have hlim_x := tendsto_invSuperdiffProjX_ray hUo hUc hsemi hx₀.1 hp₀_face.1 hθ₀_norm
  have hcont_U := continuousOn_of_isSemiConcaveOn_two hUo hUc hsemi
  have hlim_u : Tendsto (fun t : ℝ ↦ u (invSuperdiffProjX U u (p₀ + t • θ₀)))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (u x₀)) :=
    (hcont_U.continuousAt (hUo.mem_nhds hx₀.1)).tendsto.comp hlim_x
  have hx_ev := Metric.tendsto_nhds.1 hlim_x (min 1 η_u) (lt_min zero_lt_one hη_u)
  have hu_ev := Metric.tendsto_nhds.1 hlim_u (min 1 η_u) (lt_min zero_lt_one hη_u)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ₀, hstep1, hstep2, hx_ev, hu_ev]
    with t (ht0 : 0 < t) htδ ht_sup_sub ht_reach ht_x ht_u
  obtain ⟨_, hxU, _, _⟩ := hray t ⟨ht0.le, htδ.2⟩
  set xt := invSuperdiffProjX U u (p₀ + t • θ₀)
  obtain ⟨_, ⟨q₁, hq₁R, hq₁B⟩, ⟨q₂, hq₂R, hq₂B⟩⟩ := ht_reach
  set q_mid := a_s • q₁ + b_s • q₂
  have hq_mid_sup : q_mid ∈ superdifferentialSet U u xt :=
    convex_superdifferentialSet hUc hsemi hxU
      (reachableGradients_subset_superdifferentialSet hUo hUc hsemi hxU hq₁R)
      (reachableGradients_subset_superdifferentialSet hUo hUc hsemi hxU hq₂R)
      ha_s.le hb_s.le hab_s
  have hq_mid_ball : q_mid ∈ Metric.ball p_star ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm, ← hp_star_eq]
    have hdiff : a_s • q₁ + b_s • q₂ - (a_s • p₁ + b_s • p₂) =
        a_s • (q₁ - p₁) + b_s • (q₂ - p₂) := by module
    rw [hdiff]
    have h1 : ‖q₁ - p₁‖ < ε₁ := Metric.mem_ball.1 hq₁B
    have h2 : ‖q₂ - p₂‖ < ε₁ := Metric.mem_ball.1 hq₂B
    calc ‖a_s • (q₁ - p₁) + b_s • (q₂ - p₂)‖
        ≤ ‖a_s • (q₁ - p₁)‖ + ‖b_s • (q₂ - p₂)‖ := norm_add_le _ _
      _ = a_s * ‖q₁ - p₁‖ + b_s * ‖q₂ - p₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_s.le, Real.norm_of_nonneg hb_s.le]
      _ < a_s * ε₁ + b_s * ε₁ := add_lt_add (mul_lt_mul_of_pos_left h1 ha_s)
          (mul_lt_mul_of_pos_left h2 hb_s)
      _ = ε₁ := by linear_combination hab_s * ε₁
  have hseg_sub_K : segment ℝ p₁ p₂ ⊆ K := by
    rw [← hface]; exact fun _ h ↦ h.1
  have hq_mid_box : (xt, q_mid, u xt) ∈ box := by
    refine ⟨Metric.mem_closedBall.2 (ht_x.le.trans (min_le_left _ _)),
      subset_closure (Metric.thickening_subset_of_subset ε₁ hseg_sub_K (ht_sup_sub hq_mid_sup)),
      Metric.mem_closedBall.2 (ht_u.le.trans (min_le_left _ _))⟩
  have hq_mid_box₀ : (x₀, q_mid, u x₀) ∈ box := by
    refine ⟨Metric.mem_closedBall_self zero_le_one,
      subset_closure (Metric.thickening_subset_of_subset ε₁ hseg_sub_K (ht_sup_sub hq_mid_sup)),
      Metric.mem_closedBall_self zero_le_one⟩
  have hdist_qmid : dist (xt, q_mid, u xt) (x₀, q_mid, u x₀) < η_u := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_lt (ht_x.trans_le (min_le_right _ _)) (max_lt hη_u (ht_u.trans_le (min_le_right _ _)))
  have hH_qmid : |H (xt, q_mid, u xt) - f q_mid| < δ / 6 := by
    simpa [Real.dist_eq, f] using hunif_bound (xt, q_mid, u xt) hq_mid_box
      (x₀, q_mid, u x₀) hq_mid_box₀ hdist_qmid
  set p_t := minimalSupergrad H U u xt
  have hp_t_sup : p_t ∈ superdifferentialSet U u xt := minimalSupergrad_mem hHconv hu hxU
  have hp_t_box : (xt, p_t, u xt) ∈ box := by
    refine ⟨Metric.mem_closedBall.2 (ht_x.le.trans (min_le_left _ _)),
      subset_closure (Metric.thickening_subset_of_subset ε₁ hseg_sub_K (ht_sup_sub hp_t_sup)),
      Metric.mem_closedBall.2 (ht_u.le.trans (min_le_left _ _))⟩
  have hp_t_box₀ : (x₀, p_t, u x₀) ∈ box := by
    refine ⟨Metric.mem_closedBall_self zero_le_one,
      subset_closure (Metric.thickening_subset_of_subset ε₁ hseg_sub_K (ht_sup_sub hp_t_sup)),
      Metric.mem_closedBall_self zero_le_one⟩
  have hdist_pt : dist (xt, p_t, u xt) (x₀, p_t, u x₀) < η_u := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_lt (ht_x.trans_le (min_le_right _ _)) (max_lt hη_u (ht_u.trans_le (min_le_right _ _)))
  have hH_pt : |H (xt, p_t, u xt) - f p_t| < δ / 6 := by
    simpa [Real.dist_eq, f] using hunif_bound (xt, p_t, u xt) hp_t_box
      (x₀, p_t, u x₀) hp_t_box₀ hdist_pt
  have hq_mid_in_r₁ : q_mid ∈ Metric.ball p_star r₁ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq_mid_ball
  have hf_qmid : f q_mid < f p_star + δ / 3 := hr₁_ball hq_mid_in_r₁
  have hH_min : H (xt, p_t, u xt) ≤ H (xt, q_mid, u xt) :=
    minimalSupergrad_isMinOn hHconv hu hxU hq_mid_sup
  have hf_pt_lt : f p_t < f p_star + 2 * δ / 3 := by
    have h1 := (abs_lt.1 hH_qmid).2
    have h2 := (abs_lt.1 hH_pt).1
    dsimp only [f] at hf_qmid h1 h2 ⊢
    linarith
  have hp_t_not_thick : p_t ∉ Metric.thickening r₂ C := fun hmem ↦ by
    have hgt : f p_star + 2 * δ / 3 < f p_t := hr₂_thick hmem
    linarith
  obtain ⟨w, hw_seg, hpt_w⟩ := Metric.mem_thickening_iff.1 (ht_sup_sub hp_t_sup)
  have hwK : w ∈ K := hseg_sub_K hw_seg
  have hw_not_C : w ∉ C := fun hwC ↦
    hp_t_not_thick (Metric.mem_thickening_iff.2
      ⟨w, hwC, hpt_w.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
  have hw_ball : w ∈ Metric.ball p_star (ε / 2) := by
    by_contra hw_not_ball
    exact hw_not_C ⟨hwK, hw_not_ball⟩
  calc dist p_t p_star ≤ dist p_t w + dist w p_star := dist_triangle p_t w p_star
    _ < ε₁ + ε / 2 := add_lt_add hpt_w (Metric.mem_ball.1 hw_ball)
    _ ≤ ε / 2 + ε / 2 := by linarith [min_le_left (ε / 2) (min r₁ r₂)]
    _ = ε := add_halves ε

/-- **Lemma 3.7(3) (`lem:R2-2`, minimal characteristic velocity limit)**:
$v^\#(x(\eta(t))) \to v^\#(x_0)$ as $t \to 0^+$. -/
theorem tendsto_minimalCharVel_ray
    {H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ 1 H) (hHconv : IsHamiltonianStrictConvexP H)
    (hu : IsSemiconcaveViscositySol H U u) (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hsemi : TauCeti.IsSemiConcaveOn (-1) U u) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ singularSet U u) (hv : minimalCharVel H U u x₀ ≠ 0)
    {p₁ p₂ p₀ θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ reachableGradients U u x₀) (hp₂ : p₂ ∈ reachableGradients U u x₀)
    (hpne : p₁ ≠ p₂)
    (hface : exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) =
      segment ℝ p₁ p₂)
    (hp₀ : p₀ ∈ openSegment ℝ p₁ p₂) (hθ₀_norm : ‖θ₀‖ = 1)
    (hθ₀_neg : ⟪θ₀, minimalCharVel H U u x₀⟫_ℝ < 0) :
    Filter.Tendsto (fun t : ℝ ↦ minimalCharVel H U u (invSuperdiffProjX U u (p₀ + t • θ₀)))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (minimalCharVel H U u x₀)) := by
  have hp_lim := tendsto_minimalSupergrad_ray hH hHconv hu hUo hUc hsemi hx₀ hv
    hp₁ hp₂ hpne hface hp₀ hθ₀_norm hθ₀_neg
  have hp₀_face : p₀ ∈ exposedFace (superdifferentialSet U u x₀) (minimalCharVel H U u x₀) := by
    rw [hface]; exact openSegment_subset_segment ℝ p₁ p₂ hp₀
  have hx_lim := tendsto_invSuperdiffProjX_ray hUo hUc hsemi hx₀.1 hp₀_face.1 hθ₀_norm
  have hu_lim : Tendsto (fun t : ℝ ↦ u (invSuperdiffProjX U u (p₀ + t • θ₀)))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (u x₀)) :=
    ((continuousOn_of_isSemiConcaveOn_two hUo hUc hsemi).continuousAt
      (hUo.mem_nhds hx₀.1)).tendsto.comp hx_lim
  exact (continuous_partialGradP hH).continuousAt.tendsto.comp
    (hx_lim.prodMk_nhds (hp_lim.prodMk_nhds hu_lim))

end RayAsymptotics

end Papers.arxiv_2202_13629
