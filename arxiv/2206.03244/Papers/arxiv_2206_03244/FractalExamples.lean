module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.CommutingFractals
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Radial Minkowski Gauges and Compactly Supported `OnePoint` / `S²` Transfers

This module provides the geometric and topological transfer machinery used in Section 5 of
Magdalena Nowak, *Pointwise attractors which are not strict* (`arXiv:2206.03244v3`):

1. **Radial Minkowski gauges (`gaugeRadialRetraction`, `gaugeHomeomorphClosedBall`)**:
   For any center `c₀ : ℂ` and continuous positively homogeneous gauge `μ : ℂ → ℝ` vanishing only
   at `0`, the radial retraction `z ↦ c₀ + (max 1 (μ (z - c₀)))⁻¹ • (z - c₀)` onto
   `{z | μ (z - c₀) ≤ 1}` maps the complement of `{z | μ (z - c₀) < 1}` onto the boundary
   `{z | μ (z - c₀) = 1}`, and `{z | μ (z - c₀) ≤ 1}` is homeomorphic to
   `Metric.closedBall (0 : ℂ) 1`.
2. **Compactly supported `OnePoint` extensions and radial damping**:
   `onePointExtendOfConstOutsideCompact`, `complexRadDamp`, `onePointComplexHomeoUnitSphere`, and
   `exists_ifs_complex_onePoint_sphere2_hole`, which turns any hyperbolic IFS `W` on `ℂ` with
   attractor `A ⊆ Metric.closedBall 0 2` and central hole `I₀` into pointwise, non-strict
   attractors with global basin on `ℂ`, `OnePoint ℂ`, and `S²`.

## Main declarations

- `Papers.arxiv_2206_03244.gaugeRadialRetraction`,
  `Papers.arxiv_2206_03244.isContinuousRetractionOnto_gaugeRadialRetraction`,
  `Papers.arxiv_2206_03244.gaugeRadialRetraction_eq_one_of_one_le`,
  `Papers.arxiv_2206_03244.gaugeHomeomorphClosedBall`
- `Papers.arxiv_2206_03244.onePointExtendOfConstOutsideCompact`,
  `Papers.arxiv_2206_03244.complexRadDamp`,
  `Papers.arxiv_2206_03244.onePointComplexHomeoUnitSphere`,
  `Papers.arxiv_2206_03244.exists_ifs_complex_onePoint_sphere2_hole`

## Source correspondence

- `arXiv:2206.03244v3`, Section 5 (Example 5.3 & Remark 5.4 transfer):
  `gaugeRadialRetraction`, `gaugeHomeomorphClosedBall`, `onePointExtendOfConstOutsideCompact`,
  `exists_ifs_complex_onePoint_sphere2_hole`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal OnePoint Topology

namespace Papers.arxiv_2206_03244

/-! ### Part 1: Radial Minkowski Gauges and Compactly Supported `OnePoint` Extensions -/

section GaugeAndOnePoint

/-- Radial retraction `z ↦ c₀ + (max 1 (μ (z - c₀)))⁻¹ • (z - c₀)` onto the unit sublevel set
`{z : ℂ | μ (z - c₀) ≤ 1}` of a continuous nonnegative gauge `μ`. -/
noncomputable def gaugeRadialRetraction (c₀ : ℂ) (μ : ℂ → ℝ) (hμ_cont : Continuous μ) :
    C(ℂ, ℂ) where
  toFun z := c₀ + ((max 1 (μ (z - c₀)))⁻¹ : ℝ) • (z - c₀)
  continuous_toFun := by
    have hden : ∀ z : ℂ, max 1 (μ (z - c₀)) ≠ 0 := fun z ↦
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'
    fun_prop (disch := assumption)

@[simp] lemma gaugeRadialRetraction_apply (c₀ : ℂ) (μ : ℂ → ℝ) (hμ_cont : Continuous μ) (z : ℂ) :
    gaugeRadialRetraction c₀ μ hμ_cont z = c₀ + ((max 1 (μ (z - c₀)))⁻¹ : ℝ) • (z - c₀) := rfl

lemma isContinuousRetractionOnto_gaugeRadialRetraction (c₀ : ℂ) (μ : ℂ → ℝ)
    (hμ_cont : Continuous μ) (hμ_hom : ∀ {t : ℝ}, 0 ≤ t → ∀ w : ℂ, μ (t • w) = t * μ w) :
    IsContinuousRetractionOnto (gaugeRadialRetraction c₀ μ hμ_cont) {z : ℂ | μ (z - c₀) ≤ 1} := by
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [mem_ofPred_eq, gaugeRadialRetraction_apply, add_sub_cancel_left]
    have hmax_pos : 0 < max 1 (μ (z - c₀)) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    rw [hμ_hom (inv_nonneg.mpr hmax_pos.le)]
    exact (inv_mul_le_one₀ hmax_pos).mpr (le_max_right 1 _)
  · simp only [gaugeRadialRetraction_apply, max_eq_left (mem_ofPred_eq.mp hz), inv_one, one_smul,
      add_sub_cancel]

lemma gaugeRadialRetraction_eq_one_of_one_le (c₀ : ℂ) (μ : ℂ → ℝ)
    (hμ_cont : Continuous μ) (hμ_hom : ∀ {t : ℝ}, 0 ≤ t → ∀ w : ℂ, μ (t • w) = t * μ w)
    {z : ℂ} (hz : 1 ≤ μ (z - c₀)) :
    μ (gaugeRadialRetraction c₀ μ hμ_cont z - c₀) = 1 := by
  simp only [gaugeRadialRetraction_apply, add_sub_cancel_left, max_eq_right hz]
  have hpos : 0 < μ (z - c₀) := lt_of_lt_of_le zero_lt_one hz
  rw [hμ_hom (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Radial homeomorphism `{z : ℂ | μ (z - c₀) ≤ 1} ≃ₜ Metric.closedBall (0 : ℂ) 1` for a
continuous positively homogeneous gauge `μ` vanishing only at `0`. -/
noncomputable def gaugeHomeomorphClosedBall (c₀ : ℂ) (μ : ℂ → ℝ)
    (hμ_cont : Continuous μ) (hμ_nn : ∀ w, 0 ≤ μ w) (hμ_pos : ∀ w, w ≠ 0 → 0 < μ w)
    (hμ_hom : ∀ {t : ℝ}, 0 ≤ t → ∀ w : ℂ, μ (t • w) = t * μ w) :
    ↥{z : ℂ | μ (z - c₀) ≤ 1} ≃ₜ Metric.closedBall (0 : ℂ) 1 := by
  classical
  have hμ0 : μ 0 = 0 := by simpa using hμ_hom le_rfl (0 : ℂ)
  have hsp_ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hex_min := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hsp_ne hμ_cont.continuousOn
  let u_min : ℂ := Classical.choose hex_min
  have hu_sp : u_min ∈ Metric.sphere (0 : ℂ) 1 := (Classical.choose_spec hex_min).1
  have hu_min : IsMinOn μ (Metric.sphere (0 : ℂ) 1) u_min := (Classical.choose_spec hex_min).2
  have hm_pos : 0 < μ u_min := hμ_pos u_min (by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu_sp; norm_num at hu_sp)
  have hμ_lower : ∀ u : ℂ, μ u_min * ‖u‖ ≤ μ u := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0; simp [hμ0]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have h1 : μ u = ‖u‖ * μ (‖u‖⁻¹ • u) := by
        calc μ u = μ (‖u‖ • (‖u‖⁻¹ • u)) := by
              rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
          _ = ‖u‖ * μ (‖u‖⁻¹ • u) := hμ_hom hnorm_pos.le _
      rw [h1, mul_comm (μ u_min) ‖u‖]
      exact mul_le_mul_of_nonneg_left (hu_min hunit) hnorm_pos.le
  let fwd : ℂ → ℂ := fun z ↦
    if z = c₀ then 0 else (μ (z - c₀) / ‖z - c₀‖) • (z - c₀)
  let bwd : ℂ → ℂ := fun u ↦
    if u = 0 then c₀ else c₀ + (‖u‖ / μ u) • u
  have hfwd_norm : ∀ z : ℂ, ‖fwd z‖ = μ (z - c₀) := fun z ↦ by
    dsimp only [fwd]
    split_ifs with hz
    · subst hz; simp [hμ0]
    · have hne : ‖z - c₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hμ_nn _) (norm_nonneg _)),
        div_mul_cancel₀ _ hne]
  have hbwd_norm : ∀ u : ℂ, ‖bwd u - c₀‖ ≤ (1 / μ u_min) * ‖u‖ := fun u ↦ by
    dsimp only [bwd]
    split_ifs with hu
    · subst hu; simp
    · rw [add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hμ_nn u))]
      have hμu_pos : 0 < μ u := hμ_pos u hu
      rw [div_mul_eq_mul_div, div_le_iff₀ hμu_pos]
      have hmul : (1 / μ u_min) * ‖u‖ * μ u = ‖u‖ * (μ u / μ u_min) := by ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
      rw [le_div_iff₀ hm_pos, mul_comm]
      exact hμ_lower u
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = c₀
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hμ_at : ContinuousAt (fun x : ℂ ↦ μ (x - z)) z :=
        (hμ_cont.comp (continuous_id.sub continuous_const)).continuousAt
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp hμ_at ε hε
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      have h0 : fwd z = 0 := ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
      rw [h0, dist_zero_right, hfwd_norm]
      have hμ0' : μ (z - z) = 0 := by simpa using hμ0
      have hdist := hδ_spec hx
      rw [hμ0', Real.dist_eq, sub_zero, abs_of_nonneg (hμ_nn _)] at hdist
      exact hdist
    · have h_open : IsOpen {x : ℂ | x ≠ c₀} := isOpen_ne
      have h_on : ContinuousOn (fun x : ℂ ↦ (μ (x - c₀) / ‖x - c₀‖) • (x - c₀))
          {x : ℂ | x ≠ c₀} := by
        have hne : ∀ x ∈ {x : ℂ | x ≠ c₀}, ‖x - c₀‖ ≠ 0 := fun x hx ↦
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
        fun_prop (disch := assumption)
      exact (h_on.continuousAt (h_open.mem_nhds hz)).congr
        (Filter.eventually_of_mem (h_open.mem_nhds hz) fun x hx ↦
          (ite_eq_right_iff.mpr fun heq ↦ absurd heq hx).symm)
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε * μ u_min, mul_pos hε hm_pos, fun x hx ↦ ?_⟩
      have h0 : bwd 0 = c₀ := ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
      rw [h0, dist_eq_norm]
      rw [dist_zero_right] at hx
      calc ‖bwd x - c₀‖ ≤ (1 / μ u_min) * ‖x‖ := hbwd_norm x
        _ < (1 / μ u_min) * (ε * μ u_min) :=
            mul_lt_mul_of_pos_left hx (one_div_pos.mpr hm_pos)
        _ = ε := by field_simp [hm_pos.ne']
    · have h_open : IsOpen {x : ℂ | x ≠ 0} := isOpen_ne
      have h_on : ContinuousOn (fun x : ℂ ↦ c₀ + (‖x‖ / μ x) • x) {x : ℂ | x ≠ 0} := by
        have hne : ∀ x ∈ {x : ℂ | x ≠ 0}, μ x ≠ 0 := fun x hx ↦ (hμ_pos x hx).ne'
        fun_prop (disch := assumption)
      exact (h_on.continuousAt (h_open.mem_nhds hu)).congr
        (Filter.eventually_of_mem (h_open.mem_nhds hu) fun x hx ↦
          (ite_eq_right_iff.mpr fun heq ↦ absurd heq hx).symm)
  refine
    { toFun := fun z ↦ ⟨fwd z.1, by
        rw [mem_closedBall_zero_iff, hfwd_norm]; exact z.2⟩
      invFun := fun u ↦ ⟨bwd u.1, by
        simp only [mem_ofPred_eq]
        dsimp only [bwd]
        split_ifs with hu
        · simp [hμ0]
        · rw [add_sub_cancel_left, hμ_hom (div_nonneg (norm_nonneg _) (hμ_nn u.1)),
            div_mul_cancel₀ _ (hμ_pos u.1 hu).ne']
          have hu2 := u.2
          rw [mem_closedBall_zero_iff] at hu2
          exact hu2⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        dsimp only [fwd, bwd]
        by_cases hz : z.1 = c₀
        · simp [hz]
        · have hsub : z.1 - c₀ ≠ 0 := sub_ne_zero.mpr hz
          have hμz : μ (z.1 - c₀) ≠ 0 := (hμ_pos _ hsub).ne'
          have hnz : ‖z.1 - c₀‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
          have hsmul_ne : (μ (z.1 - c₀) / ‖z.1 - c₀‖) • (z.1 - c₀) ≠ 0 :=
            smul_ne_zero (div_ne_zero hμz hnz) hsub
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsmul_ne)]
          have hr_nn : 0 ≤ μ (z.1 - c₀) / ‖z.1 - c₀‖ :=
            div_nonneg (hμ_nn _) (norm_nonneg _)
          rw [norm_smul, Real.norm_of_nonneg hr_nn, div_mul_cancel₀ _ hnz,
            hμ_hom hr_nn, smul_smul]
          have hcoeff : μ (z.1 - c₀) / (μ (z.1 - c₀) / ‖z.1 - c₀‖ * μ (z.1 - c₀)) *
              (μ (z.1 - c₀) / ‖z.1 - c₀‖) = 1 := by field_simp [hμz, hnz]
          rw [hcoeff, one_smul, add_sub_cancel]
      right_inv := fun u ↦ by
        apply Subtype.ext
        dsimp only [fwd, bwd]
        by_cases hu : u.1 = 0
        · simp [hu]
        · have hμu : μ u.1 ≠ 0 := (hμ_pos u.1 hu).ne'
          have hnu : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr hu
          have hsmul_ne : c₀ + (‖u.1‖ / μ u.1) • u.1 ≠ c₀ := by
            intro heq
            have h0 : (‖u.1‖ / μ u.1) • u.1 = 0 := add_eq_left.mp heq
            exact smul_ne_zero (div_ne_zero hnu hμu) hu h0
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsmul_ne), add_sub_cancel_left]
          have hr_nn : 0 ≤ ‖u.1‖ / μ u.1 := div_nonneg (norm_nonneg _) (hμ_nn u.1)
          rw [hμ_hom hr_nn, div_mul_cancel₀ _ hμu, norm_smul, Real.norm_of_nonneg hr_nn,
            smul_smul]
          have hcoeff : ‖u.1‖ / (‖u.1‖ / μ u.1 * ‖u.1‖) * (‖u.1‖ / μ u.1) = 1 := by
            field_simp [hμu, hnu]
          rw [hcoeff, one_smul]
      continuous_toFun := (hfwd_cont.comp continuous_subtype_val).subtype_mk fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [mem_closedBall_zero_iff, hfwd_norm]; exact z.2
      continuous_invFun := (hbwd_cont.comp continuous_subtype_val).subtype_mk fun u ↦ by
        simp only [mem_ofPred_eq, Function.comp_apply]
        dsimp only [bwd]
        split_ifs with hu
        · simp [hμ0]
        · rw [add_sub_cancel_left, hμ_hom (div_nonneg (norm_nonneg _) (hμ_nn u.1)),
            div_mul_cancel₀ _ (hμ_pos u.1 hu).ne']
          have hu2 := u.2
          rw [mem_closedBall_zero_iff] at hu2
          exact hu2 }

@[simp] lemma gaugeHomeomorphClosedBall_apply (c₀ : ℂ) (μ : ℂ → ℝ)
    (hμ_cont : Continuous μ) (hμ_nn : ∀ w, 0 ≤ μ w) (hμ_pos : ∀ w, w ≠ 0 → 0 < μ w)
    (hμ_hom : ∀ {t : ℝ}, 0 ≤ t → ∀ w : ℂ, μ (t • w) = t * μ w)
    (z : ↥{z : ℂ | μ (z - c₀) ≤ 1}) :
    ((gaugeHomeomorphClosedBall c₀ μ hμ_cont hμ_nn hμ_pos hμ_hom z :
        Metric.closedBall (0 : ℂ) 1) : ℂ) =
      if z.1 = c₀ then 0 else (μ (z.1 - c₀) / ‖z.1 - c₀‖) • (z.1 - c₀) := rfl

/-- Continuous extension of a continuous self-map `f : C(Y, Y)` on a T2 space `Y`
that is constant equal to `c` outside a compact set `K ⊆ Y` to `OnePoint Y`. -/
noncomputable def onePointExtendOfConstOutsideCompact {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (f : C(Y, Y)) {K : Set Y} (hK : IsCompact K)
    (c : Y) (hf_out : ∀ y ∉ K, f y = c) : C(OnePoint Y, OnePoint Y) where
  toFun := OnePoint.rec (c : OnePoint Y) (fun y ↦ (f y : OnePoint Y))
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    let g : OnePoint Y → OnePoint Y := OnePoint.rec (c : OnePoint Y) (fun y ↦ (f y : OnePoint Y))
    change IsClosed (g ⁻¹' s)
    have hpre_coe : ((↑) : Y → OnePoint Y) ⁻¹' (g ⁻¹' s) =
        f ⁻¹' (((↑) : Y → OnePoint Y) ⁻¹' s) := rfl
    have hs_coe : IsClosed (((↑) : Y → OnePoint Y) ⁻¹' s) :=
      hs.preimage OnePoint.continuous_coe
    by_cases hinf : (∞ : OnePoint Y) ∈ g ⁻¹' s
    · rw [OnePoint.isClosed_iff_of_mem hinf, hpre_coe]
      exact hs_coe.preimage f.continuous
    · rw [OnePoint.isClosed_iff_of_notMem hinf, hpre_coe]
      have heq : f ⁻¹' (((↑) : Y → OnePoint Y) ⁻¹' s) =
          (f ⁻¹' (((↑) : Y → OnePoint Y) ⁻¹' s)) ∩ K := by
        ext y
        simp only [mem_preimage, mem_inter_iff, iff_self_and]
        intro hy
        by_contra hyK
        have hc : (c : OnePoint Y) ∉ s := hinf
        rw [hf_out y hyK] at hy
        exact hc hy
      rw [heq]
      have hcomp := hK.inter_left (hs_coe.preimage f.continuous)
      exact ⟨hcomp.isClosed, hcomp⟩

@[simp] lemma onePointExtendOfConstOutsideCompact_infty {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (f : C(Y, Y)) {K : Set Y} (hK : IsCompact K)
    (c : Y) (hf_out : ∀ y ∉ K, f y = c) :
    onePointExtendOfConstOutsideCompact f hK c hf_out (∞ : OnePoint Y) = (c : OnePoint Y) := rfl

@[simp] lemma onePointExtendOfConstOutsideCompact_coe {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (f : C(Y, Y)) {K : Set Y} (hK : IsCompact K)
    (c : Y) (hf_out : ∀ y ∉ K, f y = c) (y : Y) :
    onePointExtendOfConstOutsideCompact f hK c hf_out (y : OnePoint Y) = (f y : OnePoint Y) := rfl

/-- Radial cutoff damping `z ↦ g ((max 0 (min 1 (3 - ‖z‖))) • z)` on `ℂ`: agrees with `g` on
`Metric.closedBall 0 2`, maps all of `ℂ` into `g '' Metric.closedBall 0 2`, and is constant equal
to `g 0` outside `Metric.closedBall 0 3`. -/
noncomputable def complexRadDamp (g : C(ℂ, ℂ)) : C(ℂ, ℂ) where
  toFun z := g ((max 0 (min 1 (3 - ‖z‖))) • z)
  continuous_toFun := by fun_prop

lemma complexRadDamp_eq_of_norm_le_two (g : C(ℂ, ℂ)) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    complexRadDamp g z = g z := by
  dsimp only [complexRadDamp, ContinuousMap.coe_mk]
  have h1 : 1 ≤ 3 - ‖z‖ := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one, one_smul]

lemma complexRadDamp_eq_of_norm_ge_three (g : C(ℂ, ℂ)) {z : ℂ} (hz : 3 ≤ ‖z‖) :
    complexRadDamp g z = g 0 := by
  dsimp only [complexRadDamp, ContinuousMap.coe_mk]
  have h0 : 3 - ‖z‖ ≤ 0 := by linarith
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0, zero_smul]

lemma complexRadDamp_mem_image_closedBall_two (g : C(ℂ, ℂ)) (z : ℂ) :
    complexRadDamp g z ∈ g '' Metric.closedBall (0 : ℂ) 2 := by
  refine ⟨(max 0 (min 1 (3 - ‖z‖))) • z, ?_, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (le_max_left 0 _)]
  by_cases h2 : ‖z‖ ≤ 2
  · have h1 : 1 ≤ 3 - ‖z‖ := by linarith
    rw [min_eq_left h1, max_eq_right zero_le_one, one_mul]
    exact h2
  · push Not at h2
    by_cases h3 : 3 ≤ ‖z‖
    · have h0 : 3 - ‖z‖ ≤ 0 := by linarith
      rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0, zero_mul]
      norm_num
    · push Not at h3
      have hpos : 0 ≤ 3 - ‖z‖ := by linarith
      have hle1 : 3 - ‖z‖ ≤ 1 := by linarith
      rw [min_eq_right hle1, max_eq_right hpos]
      nlinarith [sq_nonneg (‖z‖ - 2)]

/-- Stereographic homeomorphism `OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
noncomputable def onePointComplexHomeoUnitSphere :
    OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by
    rw [Complex.equivRealProdLm.finrank_eq]
    simp)

/-- General transfer theorem for Example 5.3: if `W` is a finite nonempty IFS of strict
contractions on `ℂ` with attractor `A ⊆ Metric.closedBall 0 2` such that `W` maps
`Metric.closedBall 0 2` into itself and outside a central hole `I₀`, and `φ₀` is an ALR-map on
`closure I₀` fixing `frontier I₀`, then damped/extended versions of `{φ, w₁, ..., wₖ}` admit
`A` (and its images in `OnePoint ℂ` and `S²`) as a pointwise, non-strict attractor with global
basin. -/
theorem exists_ifs_complex_onePoint_sphere2_hole {W : Finset C(ℂ, ℂ)} (hW : W.Nonempty)
    {A : NonemptyCompacts ℂ}
    (hW_strict : ∀ S : NonemptyCompacts ℂ, Tendsto (fun n ↦ (ifsOp hW)^[n] S) atTop (𝓝 A))
    (hWA : ifsSetOp W (A : Set ℂ) = (A : Set ℂ))
    (hA_ball : (A : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) 2)
    (hW_ball : ∀ w ∈ W, ∀ z ∈ Metric.closedBall (0 : ℂ) 2, w z ∈ Metric.closedBall (0 : ℂ) 2)
    {I₀ : Set ℂ} (hI₀_open : IsOpen I₀) (hI₀_ne : I₀.Nonempty)
    (hI₀_cl_ball : closure I₀ ⊆ Metric.closedBall (0 : ℂ) 2)
    (hI₀_disj : Disjoint I₀ (A : Set ℂ)) (hfr_sub : frontier I₀ ⊆ (A : Set ℂ))
    {r₀ : C(ℂ, ℂ)} (hr₀ : IsContinuousRetractionOnto r₀ (closure I₀))
    (hr₀_compl : ∀ z ∉ I₀, r₀ z ∈ frontier I₀)
    {φ₀ : C(↥(closure I₀), ↥(closure I₀))} (halr₀ : IsALRMap (⇑φ₀))
    (hfix₀ : fixedPoints (⇑φ₀) = {z : ↥(closure I₀) | (z : ℂ) ∈ frontier I₀})
    (hW_miss : ∀ w ∈ W, ∀ z ∈ Metric.closedBall (0 : ℂ) 2, w z ∉ I₀) :
    (∃ F : Finset C(ℂ, ℂ),
      pointwiseBasin F A = univ ∧ IsPointwiseAttractor F A ∧ ¬ IsStrictAttractor F A) ∧
    (let A_hat := A.map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
     ∃ F_hat : Finset C(OnePoint ℂ, OnePoint ℂ),
      pointwiseBasin F_hat A_hat = univ ∧ IsPointwiseAttractor F_hat A_hat ∧
        ¬ IsStrictAttractor F_hat A_hat) ∧
    (let A_sp := A.map (onePointComplexHomeoUnitSphere ∘ ((↑) : ℂ → OnePoint ℂ))
        (onePointComplexHomeoUnitSphere.continuous.comp OnePoint.continuous_coe)
     ∃ F_sp : Finset C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      pointwiseBasin F_sp A_sp = univ ∧ IsPointwiseAttractor F_sp A_sp ∧
        ¬ IsStrictAttractor F_sp A_sp) := by
  classical
  let dampW : Finset C(ℂ, ℂ) := W.image complexRadDamp
  have hdampW_ne : dampW.Nonempty := hW.image complexRadDamp
  have hdampW_ball : ∀ u ∈ dampW, ∀ z : ℂ, u z ∈ Metric.closedBall (0 : ℂ) 2 := by
    intro u hu z
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨y, hy, heq⟩ := complexRadDamp_mem_image_closedBall_two w z
    rw [← heq]
    exact hW_ball w hw y hy
  have hdampW_eq_on_ball : ∀ w ∈ W, ∀ z ∈ Metric.closedBall (0 : ℂ) 2,
      complexRadDamp w z = w z := fun w _ z hz ↦
    complexRadDamp_eq_of_norm_le_two w (mem_closedBall_zero_iff.mp hz)
  have hdampW_A : ifsSetOp dampW (A : Set ℂ) = (A : Set ℂ) := by
    have heq : ifsSetOp dampW (A : Set ℂ) = ifsSetOp W (A : Set ℂ) := by
      ext x
      simp only [dampW, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, a, ha, rfl⟩
        exact ⟨w, hw, a, ha, (hdampW_eq_on_ball w hw a (hA_ball ha)).symm⟩
      · rintro ⟨w, hw, a, ha, rfl⟩
        exact ⟨complexRadDamp w, ⟨w, hw, rfl⟩, a, ha, hdampW_eq_on_ball w hw a (hA_ball ha)⟩
    exact heq.trans hWA
  have hdampW_strict : ∀ S : NonemptyCompacts ℂ,
      Tendsto (fun n ↦ (ifsOp hdampW_ne)^[n] S) atTop (𝓝 A) := by
    intro S
    rw [← tendsto_add_atTop_iff_nat 1]
    have hstep : ∀ n : ℕ, (ifsOp hdampW_ne)^[n + 1] S =
        (ifsOp hW)^[n] (ifsOp hdampW_ne S) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', ih, iterate_succ_apply']
        clear ih
        apply NonemptyCompacts.ext
        rw [coe_ifsOp, coe_ifsOp]
        have hsub_ball : ((ifsOp hW)^[n] (ifsOp hdampW_ne S) : Set ℂ) ⊆
            Metric.closedBall (0 : ℂ) 2 := by
          induction n with
          | zero =>
            intro z hz
            rw [iterate_zero, id_eq, coe_ifsOp, mem_ifsSetOp_iff] at hz
            obtain ⟨u, hu, y, _, rfl⟩ := hz
            exact hdampW_ball u hu y
          | succ m ihm =>
            intro z hz
            rw [coe_ifsOp_iterate, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hz
            obtain ⟨w, hw, y, hy, rfl⟩ := hz
            exact hW_ball w hw y (ihm (by rwa [coe_ifsOp_iterate]))
        ext x
        simp only [dampW, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, y, hy, rfl⟩
          exact ⟨w, hw, y, hy, (hdampW_eq_on_ball w hw y (hsub_ball hy)).symm⟩
        · rintro ⟨w, hw, y, hy, rfl⟩
          exact ⟨complexRadDamp w, ⟨w, hw, rfl⟩, y, hy, hdampW_eq_on_ball w hw y (hsub_ball hy)⟩
    simp_rw [hstep]
    exact hW_strict (ifsOp hdampW_ne S)
  have hdampW_miss : ∀ u ∈ dampW, ∀ z : ℂ, u z ∉ I₀ := by
    intro u hu z
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨y, hy, heq⟩ := complexRadDamp_mem_image_closedBall_two w z
    rw [← heq]
    exact hW_miss w hw y hy
  have hI₀_cl_comp : IsCompact (closure I₀) :=
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset isClosed_closure hI₀_cl_ball
  obtain ⟨hbasin_C, hpt_C, hnonstrict_C⟩ := retracted_hole_alr_attractor hdampW_ne
    hdampW_strict hdampW_A hI₀_open hI₀_ne hI₀_cl_comp hI₀_disj hfr_sub hr₀ hr₀_compl
    halr₀ hfix₀ hdampW_miss
  let φ_raw := retractedHoleMap r₀ hr₀.1 φ₀
  let F_C : Finset C(ℂ, ℂ) := insert φ_raw dampW
  have hF_C_ne : F_C.Nonempty := Finset.insert_nonempty _ _
  have hF_C_ball : ∀ f ∈ F_C, ∀ z : ℂ, f z ∈ Metric.closedBall (0 : ℂ) 2 := by
    intro f hf z
    rcases Finset.mem_insert.mp hf with rfl | hu
    · exact hI₀_cl_ball (φ₀ _).2
    · exact hdampW_ball f hu z
  let liftDamp : C(ℂ, ℂ) → C(OnePoint ℂ, OnePoint ℂ) := fun g ↦
    onePointExtendOfConstOutsideCompact (complexRadDamp g) (isCompact_closedBall (0 : ℂ) 3) (g 0)
      fun z hz ↦ complexRadDamp_eq_of_norm_ge_three g (by
        rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le)
  let F_hat : Finset C(OnePoint ℂ, OnePoint ℂ) := (insert φ_raw W).image liftDamp
  have hF_hat_ne : F_hat.Nonempty := (Finset.insert_nonempty _ _).image liftDamp
  have hF_damp_ball : ∀ g ∈ insert φ_raw W, ∀ z : ℂ,
      complexRadDamp g z ∈ Metric.closedBall (0 : ℂ) 2 := by
    intro g hg z
    obtain ⟨y, hy, heq⟩ := complexRadDamp_mem_image_closedBall_two g z
    rw [← heq]
    rcases Finset.mem_insert.mp hg with rfl | hw
    · exact hI₀_cl_ball (φ₀ _).2
    · exact hW_ball g hw y hy
  have hF_damp_eq_C : ∀ g ∈ insert φ_raw W, ∃ f ∈ F_C,
      ∀ z ∈ Metric.closedBall (0 : ℂ) 2, complexRadDamp g z = f z := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hw
    · exact ⟨φ_raw, Finset.mem_insert_self _ _, fun z hz ↦
        complexRadDamp_eq_of_norm_le_two φ_raw (mem_closedBall_zero_iff.mp hz)⟩
    · exact ⟨complexRadDamp g, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw),
        fun _ _ ↦ rfl⟩
  have horb_coe : ∀ (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 2) (n : ℕ),
      (ifsPointOrbit hF_hat_ne (z : OnePoint ℂ) n : Set (OnePoint ℂ)) ⊆
        ((↑) : ℂ → OnePoint ℂ) '' (ifsPointOrbit hF_C_ne z n : Set ℂ) := by
    intro z hz n
    induction n with
    | zero =>
      intro p hp
      simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hp ⊢
      exact ⟨z, rfl, hp.symm⟩
    | succ n ih =>
      intro p hp
      rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hp
      obtain ⟨fh, hfh, q, hq, rfl⟩ := hp
      rw [Finset.mem_image] at hfh
      obtain ⟨g, hg, rfl⟩ := hfh
      obtain ⟨w, hw, rfl⟩ := ih (by simpa [coe_ifsPointOrbit] using hq)
      have hw_ball : w ∈ Metric.closedBall (0 : ℂ) 2 := by
        rcases n with _ | n
        · simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hw
          rwa [hw]
        · rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hw
          obtain ⟨f, hf, y, _, rfl⟩ := hw
          exact hF_C_ball f hf y
      obtain ⟨f, hf, hfg⟩ := hF_damp_eq_C g hg
      refine ⟨f w, ?_, ?_⟩
      · rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
        exact ⟨f, hf, w, by simpa [coe_ifsPointOrbit] using hw, rfl⟩
      · rw [onePointExtendOfConstOutsideCompact_coe, hfg w hw_ball]
  let A_hat : NonemptyCompacts (OnePoint ℂ) :=
    A.map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
  have hbasin_hat : pointwiseBasin F_hat A_hat = univ := by
    ext p
    simp only [mem_univ, iff_true, mem_pointwiseBasin_iff_of_nonempty hF_hat_ne]
    rw [← tendsto_add_atTop_iff_nat 1]
    have hfin1 : (ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℂ)).Finite :=
      finite_coe_ifsPointOrbit hF_hat_ne p 1
    have hstep1_sub : ∀ q ∈ (ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℂ)),
        ∃ z ∈ Metric.closedBall (0 : ℂ) 2, q = (z : OnePoint ℂ) := by
      intro q hq
      rw [coe_ifsPointOrbit, iterate_one, mem_ifsSetOp_iff] at hq
      obtain ⟨fh, hfh, p₀, hp₀, rfl⟩ := hq
      rw [mem_singleton_iff] at hp₀
      subst hp₀
      rw [Finset.mem_image] at hfh
      obtain ⟨g, hg, rfl⟩ := hfh
      induction p₀ using OnePoint.rec with
      | infty =>
        exact ⟨g 0, by simpa [complexRadDamp] using hF_damp_ball g hg 0, rfl⟩
      | coe x =>
        exact ⟨complexRadDamp g x, hF_damp_ball g hg x, rfl⟩
    have h_ex : ∀ q : ↥(ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℂ)),
        ∃ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) 2 ∧ (q : OnePoint ℂ) = (z : OnePoint ℂ) :=
      fun q ↦ hstep1_sub q.1 q.2
    choose z_of hz_ball hz_eq using h_ex
    let t : Finset (OnePoint ℂ) := hfin1.toFinset
    have ht : t.Nonempty := hfin1.toFinset_nonempty.mpr (ifsPointOrbit hF_hat_ne p 1).nonempty
    have horb1 : ifsPointOrbit hF_hat_ne p 1 = t.sup' ht (fun q ↦ ({q} : NonemptyCompacts _)) := by
      apply NonemptyCompacts.ext; rw [coe_finset_sup']; ext q; simp [t, eq_comm]
    have hsplit : ∀ n : ℕ, ifsPointOrbit hF_hat_ne p (n + 1) =
        t.sup' ht (fun q ↦ ifsPointOrbit hF_hat_ne q n) := fun n ↦ by
      rw [ifsPointOrbit_def, Function.iterate_add_apply, ← ifsPointOrbit_def hF_hat_ne p 1,
        horb1, ifsOp_iterate_finset_sup']
      simp only [ifsPointOrbit_def]
    simp_rw [hsplit]
    let f_orb : OnePoint ℂ → ℕ → NonemptyCompacts (OnePoint ℂ) :=
      fun q n ↦ ifsPointOrbit hF_hat_ne q n
    have hsup_tend := tendsto_finset_sup' (F_seq := f_orb) (A := fun _ ↦ A_hat) ht fun q hq ↦ by
      · dsimp only [f_orb]
        have hq1 : q ∈ (ifsPointOrbit hF_hat_ne p 1 : Set (OnePoint ℂ)) := hfin1.mem_toFinset.mp hq
        let z0 := z_of ⟨q, hq1⟩
        have hq_eq : q = (z0 : OnePoint ℂ) := hz_eq ⟨q, hq1⟩
        have hz0_tend := tendsto_nonemptyCompacts_iff.mp
          ((mem_pointwiseBasin_iff_of_nonempty hF_C_ne).mp (hbasin_C ▸ mem_univ z0))
        rw [tendsto_nonemptyCompacts_iff]
        · refine ⟨fun V hV hAV ↦ ?_, fun U hU hAU ↦ ?_⟩
          · have hV_pre : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' V) :=
              hV.preimage OnePoint.continuous_coe
            have hAV_pre : (A : Set ℂ) ⊆ ((↑) : ℂ → OnePoint ℂ) ⁻¹' V :=
              fun a ha ↦ hAV ⟨a, ha, rfl⟩
            obtain ⟨N, hN⟩ := eventually_atTop.mp (hz0_tend.1 _ hV_pre hAV_pre)
            refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            rw [hq_eq]
            exact (horb_coe z0 (hz_ball ⟨q, hq1⟩) n).trans (image_subset_iff.mpr (hN n hn))
          · have hU_pre : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' U) :=
              hU.preimage OnePoint.continuous_coe
            obtain ⟨_, ⟨a, haA, rfl⟩, haU⟩ := hAU
            obtain ⟨N, hN⟩ := eventually_atTop.mp (hz0_tend.2 _ hU_pre ⟨a, haA, haU⟩)
            refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            obtain ⟨w, hw_orb, hwU⟩ := hN n hn
            have hlift_sub : ∀ (m : ℕ) (u : ℂ), u ∈ (ifsPointOrbit hF_C_ne z0 m : Set ℂ) →
                (u : OnePoint ℂ) ∈
                  (ifsPointOrbit hF_hat_ne (z0 : OnePoint ℂ) m : Set (OnePoint ℂ)) := by
              intro m
              induction m with
              | zero =>
                intro u hu
                simp only [coe_ifsPointOrbit, ifsSetOp_iterate_zero, mem_singleton_iff] at hu ⊢
                rw [hu]
              | succ m ihm =>
                intro u hu
                rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hu
                obtain ⟨f, hf, v, hv, rfl⟩ := hu
                rw [coe_ifsPointOrbit, ifsSetOp_iterate_succ, mem_ifsSetOp_iff]
                have hv_ball : v ∈ Metric.closedBall (0 : ℂ) 2 := by
                  rcases m with _ | m
                  · simp only [ifsSetOp_iterate_zero, mem_singleton_iff] at hv
                    rw [hv]; exact hz_ball ⟨q, hq1⟩
                  · rw [ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hv
                    obtain ⟨f', hf', y', _, rfl⟩ := hv
                    exact hF_C_ball f' hf' y'
                have hv_orb : v ∈ (ifsPointOrbit hF_C_ne z0 m : Set ℂ) := by
                  rw [coe_ifsPointOrbit]; exact hv
                rcases Finset.mem_insert.mp hf with rfl | hu_damp
                · refine ⟨liftDamp φ_raw,
                    Finset.mem_image_of_mem liftDamp (Finset.mem_insert_self _ _),
                    (v : OnePoint ℂ), by rw [← coe_ifsPointOrbit]; exact ihm v hv_orb, ?_⟩
                  rw [onePointExtendOfConstOutsideCompact_coe,
                    complexRadDamp_eq_of_norm_le_two φ_raw (mem_closedBall_zero_iff.mp hv_ball)]
                · rw [Finset.mem_image] at hu_damp
                  obtain ⟨w_orig, hw_orig, rfl⟩ := hu_damp
                  refine ⟨liftDamp w_orig,
                    Finset.mem_image_of_mem liftDamp (Finset.mem_insert_of_mem hw_orig),
                    (v : OnePoint ℂ), by rw [← coe_ifsPointOrbit]; exact ihm v hv_orb, rfl⟩
            rw [hq_eq]
            exact ⟨(w : OnePoint ℂ), hlift_sub n w hw_orb, hwU⟩
    simpa only [Finset.sup'_const ht A_hat] using hsup_tend
  have hnonstrict_hat : ¬ IsStrictAttractor F_hat A_hat := by
    obtain ⟨a₀, u₀, hu₀⟩ := halr₀.hasLocalRepellor
    have ha₀_fr : (a₀ : ℂ) ∈ frontier I₀ := by
      have : a₀ ∈ fixedPoints (⇑φ₀) := hu₀.1
      rwa [hfix₀] at this
    have hu₀_not_fr : (u₀ 0 : ℂ) ∉ frontier I₀ := by
      intro hmem; exact hu₀.2.2.1 (hfix₀.symm ▸ hmem)
    have hu₀_I₀ : (u₀ 0 : ℂ) ∈ I₀ := by
      have hmem : (u₀ 0 : ℂ) ∈ closure I₀ \ frontier I₀ := ⟨(u₀ 0).2, hu₀_not_fr⟩
      rw [frontier, Set.sdiff_sdiff_cancel_left (interior_subset.trans subset_closure),
        hI₀_open.interior_eq] at hmem
      exact hmem
    have hφ_hat_step : ∀ z : ↥(closure I₀),
        liftDamp φ_raw (z : OnePoint ℂ) = ((φ₀ z : ℂ) : OnePoint ℂ) := fun z ↦ by
      rw [onePointExtendOfConstOutsideCompact_coe,
        complexRadDamp_eq_of_norm_le_two φ_raw (mem_closedBall_zero_iff.mp (hI₀_cl_ball z.2))]
      dsimp only [φ_raw, retractedHoleMap_apply]
      have hr_eq : (⟨r₀ (z : ℂ), hr₀.1 (z : ℂ)⟩ : ↥(closure I₀)) = z :=
        Subtype.ext (hr₀.2 (z : ℂ) z.2)
      rw [hr_eq]
    have hfix₀_mem : ∀ z : ↥(closure I₀), (z : ℂ) ∈ frontier I₀ → φ₀ z = z := fun z hz ↦ by
      have hmem : z ∈ fixedPoints (⇑φ₀) := hfix₀.symm ▸ hz
      exact hmem.eq
    have hwit_hat : IsWitnessingSeq (⇑(liftDamp φ_raw)) ((a₀ : ℂ) : OnePoint ℂ)
        (fun n ↦ ((u₀ n : ℂ) : OnePoint ℂ)) := by
      refine ⟨?_, (OnePoint.continuous_coe.tendsto (a₀ : ℂ)).comp
        ((continuous_subtype_val.tendsto a₀).comp hu₀.2.1), ?_, fun n ↦ ?_⟩
      · change liftDamp φ_raw ((a₀ : ℂ) : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ)
        rw [hφ_hat_step a₀, hfix₀_mem a₀ ha₀_fr]
      · intro hfix_u
        have h1 : liftDamp φ_raw ((u₀ 0 : ℂ) : OnePoint ℂ) = ((u₀ 0 : ℂ) : OnePoint ℂ) :=
          hfix_u.eq
        rw [hφ_hat_step (u₀ 0)] at h1
        exact hu₀.2.2.1 (Subtype.ext (OnePoint.coe_injective h1))
      · dsimp only
        rw [hφ_hat_step (u₀ (n + 1)), hu₀.2.2.2 n]
    have ha₀_hat : ((a₀ : ℂ) : OnePoint ℂ) ∈ (A_hat : Set (OnePoint ℂ)) :=
      ⟨(a₀ : ℂ), hfr_sub ha₀_fr, rfl⟩
    have hu₀_not_hat : ((u₀ 0 : ℂ) : OnePoint ℂ) ∉ (A_hat : Set (OnePoint ℂ)) := by
      rintro ⟨x, hxA, hx_eq⟩
      rw [OnePoint.coe_injective hx_eq] at hxA
      exact hI₀_disj.notMem_of_mem_left hu₀_I₀ hxA
    exact not_isStrictAttractor_of_isLocalRepellor
      (Finset.mem_image_of_mem liftDamp (Finset.mem_insert_self _ _))
      ha₀_hat hwit_hat hu₀_not_hat
  refine ⟨⟨F_C, hbasin_C, hpt_C, hnonstrict_C⟩,
    ⟨F_hat, hbasin_hat, isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin_hat,
      hnonstrict_hat⟩, ?_⟩
  intro A_sp
  let e := onePointComplexHomeoUnitSphere
  have hA_sp_eq : A_sp = A_hat.map e e.continuous := by
    apply NonemptyCompacts.ext
    ext s
    simp [A_sp, A_hat, NonemptyCompacts.coe_map, image_image, e]
  refine ⟨ifsConj e F_hat, ?_, ?_, ?_⟩
  · rw [hA_sp_eq, pointwiseBasin_ifsConj, hbasin_hat, image_univ]
    exact e.surjective.range_eq
  · rw [hA_sp_eq]
    exact (isPointwiseAttractor_ifsConj_iff e).mpr
      (isPointwiseAttractor_of_pointwiseBasin_eq_univ hbasin_hat)
  · rw [hA_sp_eq, isStrictAttractor_ifsConj_iff]
    exact hnonstrict_hat

end GaugeAndOnePoint

end Papers.arxiv_2206_03244
