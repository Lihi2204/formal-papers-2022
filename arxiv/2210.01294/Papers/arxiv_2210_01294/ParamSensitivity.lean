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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2210_01294.SensitivityIPA
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mode-Specific IPA Sensitivities for Optimal and Practical Parameterizations

Formalizes the mode-specific Infinitesimal Perturbation Analysis (IPA) state sensitivity equations
and event-time derivatives from Section V (`\label{sec:ipa}`) of `arXiv:2210.01294v1` for both the
optimal velocity-tracking parameterization and the practical saturated PI parameterization.

## Main declarations
- `Papers.«arxiv-2210.01294».ipa_optimal_switching_mode_deriv`: constant state sensitivity in the
  optimal switching mode.
- `Papers.«arxiv-2210.01294».ipa_optimal_tracking_mode_deriv`: tracking-mode sensitivity ODE
  `∂_t ds(t) = ∑_m dα_m dϑ_m(t)`.
- `Papers.«arxiv-2210.01294».ipa_optimal_tracking_mode_deriv_single`: single-target coordinate
  specialization `∂_t (∂_{α_{ℓ,i}} s)(t) = dϑ_i(t)`.
- `Papers.«arxiv-2210.01294».ipa_optimal_endogenous_event_deriv`: switching-point event sensitivity
  `τ'_k = sign(ψ_ℓ - s₀_ℓ) (dψ_ℓ - ds_left)`.
- `Papers.«arxiv-2210.01294».ipa_optimal_induced_event_deriv`: tracking-duration induced event
  sensitivity `∂_{φ_ℓ} τ_k = 1`.
- `Papers.«arxiv-2210.01294».ipa_practical_saturated_mode_deriv`: constant sensitivity in saturated
  `±1` modes.
- `Papers.«arxiv-2210.01294».ipa_practical_proportional_rhs_hasDerivAt`,
  `Papers.«arxiv-2210.01294».ipa_practical_proportional_mode_deriv`: proportional-mode IPA ODE.
- `Papers.«arxiv-2210.01294».ipa_practical_pi_rhs_hasDerivAt`,
  `Papers.«arxiv-2210.01294».ipa_practical_pi_mode_deriv`: Volterra integro-differential PI-mode
  state sensitivity equation.
- `Papers.«arxiv-2210.01294».pi_ipa_volterra_counterexample`: closed-loop counterexample showing
  that the pointwise-`s` PI sensitivity formula omits the Volterra memory integral.
- `Papers.«arxiv-2210.01294».ipa_practical_internal_switch_no_jump`,
  `Papers.«arxiv-2210.01294».ipa_practical_induced_event_deriv`: practical mode-switch continuity
  and induced event-time derivatives.

## Source correspondence
- `sec:ipa`, mode-specific IPA equations (`sections/optimization.tex:38-62`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set Filter Topology

private lemma continuousOn_finset_sum_aux {X : Type*} [TopologicalSpace X] {ι : Type*}
    (S : Finset ι) (f : ι → X → ℝ) {s : Set X} (hf : ∀ j ∈ S, ContinuousOn (f j) s) :
    ContinuousOn (fun x ↦ ∑ j ∈ S, f j x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    have hadd : ContinuousOn (fun x ↦ f a x + ∑ j ∈ S, f j x) s :=
      (hf a (Finset.mem_insert_self a S)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    exact hadd.congr fun x _ ↦ Finset.sum_insert ha

private lemma continuous_finset_sum_aux {X : Type*} [TopologicalSpace X] {ι : Type*}
    (S : Finset ι) (f : ι → X → ℝ) (hf : ∀ j ∈ S, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ S, f j x) := by
  rw [← continuousOn_univ]
  exact continuousOn_finset_sum_aux S f fun j hj ↦ (hf j hj).continuousOn

private lemma continuousOn_affine_comb {M : ℕ} (θ₀ : ℝ) (α dα : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ)
    (hϑ : ∀ i, Continuous (ϑ i)) (s t : Set ℝ) :
    ContinuousOn (Function.uncurry fun u θ ↦ ∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i u)
      (s ×ˢ t) := by
  refine continuousOn_finset_sum_aux Finset.univ _ fun i _ ↦ ContinuousOn.mul ?_
    ((hϑ i).continuousOn.comp continuousOn_fst fun _ h ↦ h.1)
  exact continuousOn_const.add ((continuousOn_snd.sub continuousOn_const).mul continuousOn_const)

private lemma continuousOn_linear_comb {M : ℕ} (dα : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ)
    (hϑ : ∀ i, Continuous (ϑ i)) (s t : Set ℝ) :
    ContinuousOn (Function.uncurry fun u (_ : ℝ) ↦ ∑ i : Fin M, dα i * ϑ i u) (s ×ˢ t) := by
  refine continuousOn_finset_sum_aux Finset.univ _ fun i _ ↦ ?_
  exact continuousOn_const.mul ((hϑ i).continuousOn.comp continuousOn_fst fun _ h ↦ h.1)

private lemma hasDerivAt_affine_comb {M : ℕ} (θ₀ θ u : ℝ) (α dα : Fin M → ℝ)
    (ϑ : Fin M → ℝ → ℝ) :
    HasDerivAt (fun η ↦ ∑ i : Fin M, (α i + (η - θ₀) * dα i) * ϑ i u)
      (∑ i : Fin M, dα i * ϑ i u) θ :=
  HasDerivAt.fun_sum fun i _ ↦
    (((hasDerivAt_const θ (α i)).fun_add
      (((hasDerivAt_id θ).sub_const θ₀).mul_const (dα i))).congr_deriv
      (by ring)).mul_const (ϑ i u)

private lemma continuousOn_box_integral_upper {F : ℝ → ℝ → ℝ} {A B t₀ t₁ c d a : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc c d))
    (ha : a ∈ Icc A B) (ht : Icc t₀ t₁ ⊆ Icc A B) :
    ContinuousOn (Function.uncurry fun u θ ↦ ∫ v in a..u, F v θ) (Icc t₀ t₁ ×ˢ Icc c d) := by
  rcases (Icc t₀ t₁ ×ˢ Icc c d).eq_empty_or_nonempty with hemp | ⟨⟨u_init, θ_init⟩, hu_i, hθ_i⟩
  · rw [hemp]; exact continuousOn_empty _
  · have hK_comp : IsCompact (Icc A B ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨p₀, _, hp₀_max⟩ :=
      hK_comp.exists_isMaxOn ⟨(a, θ_init), ha, hθ_i⟩ (continuous_norm.comp_continuousOn hF)
    set M : ℝ := ‖Function.uncurry F p₀‖
    have hF_le : ∀ v ∈ Icc A B, ∀ θ ∈ Icc c d, ‖F v θ‖ ≤ M :=
      fun v hv θ hθ ↦ isMaxOn_iff.mp hp₀_max (v, θ) ⟨hv, hθ⟩
    rw [Metric.continuousOn_iff]
    rintro ⟨u₀, θ₀⟩ ⟨hu₀, hθ₀⟩ ε hε
    have hg_cont : ContinuousOn (fun θ ↦ ∫ v in a..u₀, F v θ) (Icc c d) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hF ha continuousOn_const
        fun _ _ ↦ ht hu₀
    obtain ⟨δ₁, hδ₁, hg_within⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont θ₀ hθ₀) (ε / 2) (half_pos hε)
    have hM1 : 0 < M + 1 := by positivity
    set δ₂ : ℝ := ε / (2 * (M + 1))
    have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨u, θ⟩ ⟨hu, hθ⟩ hdist
    have hdu : dist u u₀ < δ₂ := by
      rw [Prod.dist_eq] at hdist
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    have hdθ : dist θ θ₀ < δ₁ := by
      rw [Prod.dist_eq] at hdist
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
    have hsplit : (∫ v in a..u, F v θ) - ∫ v in a..u₀, F v θ₀ =
        ((∫ v in a..u₀, F v θ) - ∫ v in a..u₀, F v θ₀) + ∫ v in u₀..u, F v θ := by
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegral.intervalIntegrable_slice_left hF ha (ht hu₀) hθ)
        (intervalIntegral.intervalIntegrable_slice_left hF (ht hu₀) (ht hu) hθ)).symm
      rw [hadj]
      ring
    have hb1 : ‖(∫ v in a..u₀, F v θ) - ∫ v in a..u₀, F v θ₀‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hg_within hθ hdθ
    have hb2 : ‖∫ v in u₀..u, F v θ‖ < ε / 2 := by
      have hnorm : ‖∫ v in u₀..u, F v θ‖ ≤ M * |u - u₀| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦
          hF_le v (uIcc_subset_Icc (ht hu₀) (ht hu) (uIoc_subset_uIcc hv)) θ hθ
      have habs : |u - u₀| < δ₂ := by simpa [Real.dist_eq] using hdu
      calc ‖∫ v in u₀..u, F v θ‖ ≤ M * |u - u₀| := hnorm
        _ ≤ (M + 1) * |u - u₀| := by nlinarith [abs_nonneg (u - u₀)]
        _ < (M + 1) * δ₂ := mul_lt_mul_of_pos_left habs hM1
        _ = ε / 2 := by dsimp [δ₂]; field_simp [hM1.ne']
    rw [dist_eq_norm, Function.uncurry_apply_pair, Function.uncurry_apply_pair, hsplit]
    linarith [norm_add_le ((∫ v in a..u₀, F v θ) - ∫ v in a..u₀, F v θ₀)
      (∫ v in u₀..u, F v θ)]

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

/-! ### 1. Mode-Specific IPA Sensitivities for the Optimal Parameterization -/

private lemma constant_velocity_mode_ds_eq {s : ℝ → ℝ → ℝ} {ds : ℝ → ℝ}
    {t₀ t₁ δ θ₀ ds₀ c : ℝ} (hδ : 0 < δ)
    (hs₀ : HasDerivAt (fun θ ↦ s θ t₀) ds₀ θ₀)
    (hs_deriv : ∀ σ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ s θ σ) (ds σ) θ₀)
    (hs_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ σ ∈ Icc t₀ t₁,
      s θ σ = s θ t₀ + c * (σ - t₀)) :
    ∀ σ ∈ Icc t₀ t₁, ds σ = ds₀ := by
  intro σ hσ
  have hev : (fun θ ↦ s θ σ) =ᶠ[𝓝 θ₀] (fun θ ↦ s θ t₀ + c * (σ - t₀)) := by
    filter_upwards [Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ hθ
    exact hs_eq θ hθ σ hσ
  have hadd : HasDerivAt (fun θ ↦ s θ t₀ + c * (σ - t₀)) ds₀ θ₀ :=
    hs₀.add_const (c * (σ - t₀))
  exact (hs_deriv σ hσ).unique (hadd.congr_of_eventuallyEq hev)

/-- Optimal parameterization, switching mode (`f_ℓ^s` constant): from the constant-velocity
trajectory equation `s(θ, σ) = s(θ, t₀) + c (σ - t₀)`, the state sensitivity `ds(σ)` is
constant (`ds(σ) = ds₀`) and has time derivative `0` on `(t₀, t₁)`. -/
theorem ipa_optimal_switching_mode_deriv {s : ℝ → ℝ → ℝ} {ds : ℝ → ℝ}
    {t₀ t₁ δ θ₀ ds₀ c t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioo t₀ t₁)
    (hs₀ : HasDerivAt (fun θ ↦ s θ t₀) ds₀ θ₀)
    (hs_deriv : ∀ σ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ s θ σ) (ds σ) θ₀)
    (hs_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ σ ∈ Icc t₀ t₁,
      s θ σ = s θ t₀ + c * (σ - t₀)) :
    HasDerivAt ds 0 t := by
  have heq := constant_velocity_mode_ds_eq hδ hs₀ hs_deriv hs_eq
  refine (hasDerivAt_const t ds₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with σ hσ
  exact heq σ (Ioo_subset_Icc_self hσ)

/-- Optimal parameterization, tracking mode (`f_ℓ^t = ∑ i, α_{ℓ,i} dϑ_i(t)`): differentiating the
Eq. (12) tracking integral equation `s(θ, σ) = s(θ, t₀) + ∫_{t₀}^σ ∑_m (α_m + (θ - θ₀) dα_m) dϑ_m`
with respect to `θ` and `t` yields `∂_t ds(t) = ∑_m dα_m dϑ_m(t)`. -/
theorem ipa_optimal_tracking_mode_deriv {M : ℕ} {dϑ : Fin M → ℝ → ℝ}
    (hdϑ : ∀ m, Continuous (dϑ m)) (α dα : Fin M → ℝ) (s : ℝ → ℝ → ℝ) (ds : ℝ → ℝ)
    {t₀ t₁ δ θ₀ ds₀ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioo t₀ t₁)
    (hs₀ : HasDerivAt (fun θ ↦ s θ t₀) ds₀ θ₀)
    (hs_deriv : ∀ σ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ s θ σ) (ds σ) θ₀)
    (hs_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ σ ∈ Icc t₀ t₁,
      s θ σ = s θ t₀ + ∫ u in t₀..σ, ∑ m : Fin M, (α m + (θ - θ₀) * dα m) * dϑ m u) :
    HasDerivAt ds (∑ m : Fin M, dα m * dϑ m t) t := by
  have hcomb0_cont : Continuous (fun u ↦ ∑ m : Fin M, α m * dϑ m u) :=
    continuous_finset_sum_aux Finset.univ _ fun m _ ↦ continuous_const.mul (hdϑ m)
  have hdcomb_cont : Continuous (fun u ↦ ∑ m : Fin M, dα m * dϑ m u) :=
    continuous_finset_sum_aux Finset.univ _ fun m _ ↦ continuous_const.mul (hdϑ m)
  have hds_eq : ∀ σ ∈ Icc t₀ t₁, ds σ = ds₀ + ∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u := by
    intro σ hσ
    have hint_lin : ∀ θ : ℝ,
        (∫ u in t₀..σ, ∑ m : Fin M, (α m + (θ - θ₀) * dα m) * dϑ m u) =
          (∫ u in t₀..σ, ∑ m : Fin M, α m * dϑ m u) +
            (θ - θ₀) * ∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u := by
      intro θ
      have hpt : (fun u ↦ ∑ m : Fin M, (α m + (θ - θ₀) * dα m) * dϑ m u) =
          (fun u ↦ (∑ m : Fin M, α m * dϑ m u) +
            (θ - θ₀) * ∑ m : Fin M, dα m * dϑ m u) := by
        ext u
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hpt, intervalIntegral.integral_add (hcomb0_cont.intervalIntegrable t₀ σ)
        ((hdcomb_cont.intervalIntegrable t₀ σ).const_mul (θ - θ₀)),
        intervalIntegral.integral_const_mul]
    have hd_rhs : HasDerivAt
        (fun θ ↦ s θ t₀ + ((∫ u in t₀..σ, ∑ m : Fin M, α m * dϑ m u) +
          (θ - θ₀) * ∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u))
        (ds₀ + ∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u) θ₀ := by
      have hlin_θ : HasDerivAt
          (fun θ ↦ (∫ u in t₀..σ, ∑ m : Fin M, α m * dϑ m u) +
            (θ - θ₀) * ∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u)
          (∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u) θ₀ := by
        simpa using (((hasDerivAt_id θ₀).sub_const θ₀).mul_const
          (∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u)).const_add
          (∫ u in t₀..σ, ∑ m : Fin M, α m * dϑ m u)
      exact hs₀.fun_add hlin_θ
    have hev : (fun θ ↦ s θ σ) =ᶠ[𝓝 θ₀]
        (fun θ ↦ s θ t₀ + ((∫ u in t₀..σ, ∑ m : Fin M, α m * dϑ m u) +
          (θ - θ₀) * ∫ u in t₀..σ, ∑ m : Fin M, dα m * dϑ m u)) := by
      filter_upwards [Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ hθ
      rw [hs_eq θ hθ σ hσ, hint_lin θ]
    exact (hs_deriv σ hσ).unique (hd_rhs.congr_of_eventuallyEq hev)
  have hftc := (intervalIntegral.integral_hasDerivAt_right (hdcomb_cont.intervalIntegrable t₀ t)
    hdcomb_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    hdcomb_cont.continuousAt).const_add ds₀
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with σ hσ
  exact hds_eq σ (Ioo_subset_Icc_self hσ)

/-- Optimal parameterization, single-target coordinate specialization (`dα = Pi.single i 1`):
`∂_t (∂_{α_{ℓ,i}} s)(t) = dϑ_i(t)`. -/
theorem ipa_optimal_tracking_mode_deriv_single {M : ℕ} {dϑ : Fin M → ℝ → ℝ}
    (hdϑ : ∀ m, Continuous (dϑ m)) (α : Fin M → ℝ) (i : Fin M)
    (s : ℝ → ℝ → ℝ) (ds : ℝ → ℝ) {t₀ t₁ δ θ₀ ds₀ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioo t₀ t₁)
    (hs₀ : HasDerivAt (fun θ ↦ s θ t₀) ds₀ θ₀)
    (hs_deriv : ∀ σ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ s θ σ) (ds σ) θ₀)
    (hs_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ σ ∈ Icc t₀ t₁,
      s θ σ = s θ t₀ +
        ∫ u in t₀..σ, ∑ m : Fin M, (α m + (θ - θ₀) * (Pi.single i (1 : ℝ) : Fin M → ℝ) m) *
          dϑ m u) :
    HasDerivAt ds (dϑ i t) t := by
  have h := ipa_optimal_tracking_mode_deriv hdϑ α (Pi.single i (1 : ℝ)) s ds hδ ht hs₀
    hs_deriv hs_eq
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Optimal parameterization, endogenous switching-point event
`g_ℓ(s(θ, t), θ) = ψ_ℓ - s(θ, t) = 0`: when `ψ_ℓ ≠ s₀_ℓ`,
`τ'_k = sign(ψ_ℓ - s₀_ℓ) (dψ_ℓ - ds_left)`. -/
theorem ipa_optimal_endogenous_event_deriv {s_left : ℝ → ℝ → ℝ} {ψ τ : ℝ → ℝ}
    {θ₀ s₀_ℓ dψ_ℓ ds_left dτ : ℝ}
    (hs_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ s_left θ t) (τ θ₀, θ₀))
    (hf_left : HasDerivAt (fun t ↦ s_left θ₀ t) (Real.sign (ψ θ₀ - s₀_ℓ)) (τ θ₀))
    (hds_left : HasDerivAt (fun θ ↦ s_left θ (τ θ₀)) ds_left θ₀)
    (hψ : HasDerivAt ψ dψ_ℓ θ₀)
    (hτ : HasDerivAt τ dτ θ₀)
    (hne : ψ θ₀ ≠ s₀_ℓ)
    (hevent : ∀ᶠ θ in 𝓝 θ₀, ψ θ - s_left θ (τ θ) = 0) :
    dτ = Real.sign (ψ θ₀ - s₀_ℓ) * (dψ_ℓ - ds_left) := by
  have hcomp := hasDerivAt_comp_moving_interface hs_diff hf_left hds_left hτ
  have hg : HasDerivAt (fun θ ↦ ψ θ - s_left θ (τ θ))
      (dψ_ℓ - (ds_left + dτ * Real.sign (ψ θ₀ - s₀_ℓ))) θ₀ := hψ.fun_sub hcomp
  have hg0 : HasDerivAt (fun _ ↦ (0 : ℝ))
      (dψ_ℓ - (ds_left + dτ * Real.sign (ψ θ₀ - s₀_ℓ))) θ₀ :=
    hg.congr_of_eventuallyEq (hevent.mono fun _ h ↦ h.symm)
  have hzero : dψ_ℓ - (ds_left + dτ * Real.sign (ψ θ₀ - s₀_ℓ)) = 0 :=
    hg0.unique (hasDerivAt_const θ₀ (0 : ℝ))
  have hrel : dτ * Real.sign (ψ θ₀ - s₀_ℓ) = dψ_ℓ - ds_left := by linarith
  have hsign_sq : Real.sign (ψ θ₀ - s₀_ℓ) * Real.sign (ψ θ₀ - s₀_ℓ) = 1 := by
    rcases lt_trichotomy (ψ θ₀ - s₀_ℓ) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt]; ring
    · exact absurd (sub_eq_zero.mp heq) hne
    · rw [Real.sign_of_pos hgt]; ring
  calc dτ = dτ * (Real.sign (ψ θ₀ - s₀_ℓ) * Real.sign (ψ θ₀ - s₀_ℓ)) := by rw [hsign_sq, mul_one]
    _ = Real.sign (ψ θ₀ - s₀_ℓ) * (dτ * Real.sign (ψ θ₀ - s₀_ℓ)) := by ring
    _ = Real.sign (ψ θ₀ - s₀_ℓ) * (dψ_ℓ - ds_left) := by rw [hrel]

/-- Optimal parameterization, induced tracking-duration event `τ_k(θ) = τ_m(θ) + φ_ℓ`:
`∂_{φ_ℓ} τ_k = 1`. -/
theorem ipa_optimal_induced_event_deriv {τ_m φ_ℓ : ℝ → ℝ} {θ₀ : ℝ}
    (hτ_m : HasDerivAt τ_m 0 θ₀) (hφ : HasDerivAt φ_ℓ 1 θ₀) :
    HasDerivAt (fun θ ↦ τ_m θ + φ_ℓ θ) 1 θ₀ := by
  simpa using hτ_m.fun_add hφ

/-! ### 2. Mode-Specific IPA Sensitivities for the Practical Parameterization -/

/-- Practical parameterization, saturated modes `±1`: from the constant-velocity trajectory
equation `s(θ, σ) = s(θ, t₀) + c (σ - t₀)`, the state sensitivity `ds(σ)` is constant and has
time derivative `0` on `(t₀, t₁)`. -/
theorem ipa_practical_saturated_mode_deriv {s : ℝ → ℝ → ℝ} {ds : ℝ → ℝ}
    {t₀ t₁ δ θ₀ ds₀ c t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioo t₀ t₁)
    (hs₀ : HasDerivAt (fun θ ↦ s θ t₀) ds₀ θ₀)
    (hs_deriv : ∀ σ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ s θ σ) (ds σ) θ₀)
    (hs_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ σ ∈ Icc t₀ t₁,
      s θ σ = s θ t₀ + c * (σ - t₀)) :
    HasDerivAt ds 0 t := by
  have heq := constant_velocity_mode_ds_eq hδ hs₀ hs_deriv hs_eq
  refine (hasDerivAt_const t ds₀).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with σ hσ
  exact heq σ (Ioo_subset_Icc_self hσ)

/-- Parametric derivative of the practical proportional control law
`f_ℓ^P(θ, t) = Kp * (∑ i, α_{ℓ,i}(θ) ϑ_i(t) - s(θ, t))`. -/
theorem ipa_practical_proportional_rhs_hasDerivAt {M : ℕ} (Kp : ℝ)
    (α dα : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s : ℝ → ℝ → ℝ) {θ₀ t ds_t : ℝ}
    (hα : ∀ i, HasDerivAt (fun θ ↦ α i + (θ - θ₀) * dα i) (dα i) θ₀)
    (hs : HasDerivAt (fun θ ↦ s θ t) ds_t θ₀) :
    HasDerivAt (fun θ ↦ Kp * (∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i t - s θ t))
      (-Kp * ds_t + Kp * ∑ i : Fin M, dα i * ϑ i t) θ₀ := by
  have hsum : HasDerivAt (fun θ ↦ ∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i t)
      (∑ i : Fin M, dα i * ϑ i t) θ₀ :=
    HasDerivAt.fun_sum fun i _ ↦ (hα i).mul_const (ϑ i t)
  refine ((hsum.fun_sub hs).const_mul Kp).congr_deriv ?_
  ring

/-- Practical parameterization, proportional mode (`f_ℓ^P`): differentiating the closed-loop
integral equation
`s(θ, σ) = s(θ, t₀) + ∫_{t₀}^σ Kp (∑_i (α_i + (θ - θ₀) dα_i) ϑ_i(u) - s(θ, u)) du`
under the integral sign and applying the Fundamental Theorem of Calculus gives
`∂_t ds(θ₀, t) = -Kp ds(θ₀, t) + Kp ∑_i dα_i ϑ_i(t)`. -/
theorem ipa_practical_proportional_mode_deriv {M : ℕ} (Kp : ℝ)
    (α dα : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s ds : ℝ → ℝ → ℝ)
    {t₀ t₁ δ θ₀ ds₀ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioo t₀ t₁)
    (hϑ_cont : ∀ i, Continuous (ϑ i))
    (hs_cont : ContinuousOn (Function.uncurry fun σ θ ↦ s θ σ)
      (Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hds_cont : ContinuousOn (Function.uncurry fun σ θ ↦ ds θ σ)
      (Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hs_deriv : ∀ σ ∈ Icc t₀ t₁, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ s η σ) (ds θ σ) θ)
    (hs₀ : HasDerivAt (fun θ ↦ s θ t₀) ds₀ θ₀)
    (hs_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ σ ∈ Icc t₀ t₁,
      s θ σ = s θ t₀ + ∫ u in t₀..σ,
        Kp * (∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i u - s θ u)) :
    HasDerivAt (fun σ ↦ ds θ₀ σ) (-Kp * ds θ₀ t + Kp * ∑ i : Fin M, dα i * ϑ i t) t := by
  let Bbox : Set (ℝ × ℝ) := Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)
  let F : ℝ → ℝ → ℝ := fun u θ ↦
    Kp * (∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i u - s θ u)
  let Ft : ℝ → ℝ → ℝ := fun u θ ↦ -Kp * ds θ u + Kp * ∑ i : Fin M, dα i * ϑ i u
  have hF_cont : ContinuousOn (Function.uncurry F) Bbox :=
    continuousOn_const.mul ((continuousOn_affine_comb θ₀ α dα ϑ hϑ_cont _ _).sub hs_cont)
  have hFt_cont : ContinuousOn (Function.uncurry Ft) Bbox :=
    (continuousOn_const.mul hds_cont).add
      (continuousOn_const.mul (continuousOn_linear_comb dα ϑ hϑ_cont _ _))
  have hF_deriv : ∀ u ∈ Icc t₀ t₁, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ F u η) (Ft u θ) θ := fun u hu θ hθ ↦
    (((hasDerivAt_affine_comb θ₀ θ u α dα ϑ).fun_sub (hs_deriv u hu θ hθ)).const_mul
      Kp).congr_deriv (by ring)
  have hθ₀_Icc : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hφ : ∀ σ ∈ Icc t₀ t₁,
      HasDerivAt (fun θ ↦ ∫ u in t₀..σ, F u θ) (ds θ₀ σ - ds₀) θ₀ := by
    intro σ hσ
    have hφ_ev : (fun θ ↦ ∫ u in t₀..σ, F u θ) =ᶠ[𝓝 θ₀] (fun θ ↦ s θ σ - s θ t₀) := by
      filter_upwards [Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ hθ
      linarith [hs_eq θ hθ σ hσ]
    exact ((hs_deriv σ hσ θ₀ hθ₀_Icc).fun_sub hs₀).congr_of_eventuallyEq hφ_ev
  have hmain := (hasDerivAt_integral_box_rhs hδ ht hF_cont hFt_cont hF_deriv hφ).const_add ds₀
  simpa [Ft] using hmain

/-- Parametric derivative of the practical PI control law
`f_ℓ^{PI}(θ, t) = Kp (∑ α_i(θ) ϑ_i(t) - s(θ, t))`
`+ Ki ∫_{t̃_ℓ(θ)}^t (∑ α_i(θ) ϑ_i(σ) - s(θ, σ)) dσ`
on a compact interval `[A, B]` containing `t` and a neighborhood of `t̃_ℓ(θ)`. -/
theorem ipa_practical_pi_rhs_hasDerivAt {M : ℕ} (Kp Ki A B t δ θ₀ : ℝ) (hδ : 0 < δ)
    (t_tilde : ℝ → ℝ) (dt_tilde : ℝ)
    (α dα : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s ds : ℝ → ℝ → ℝ)
    (hϑ_cont : ∀ i, Continuous (ϑ i))
    (hs_cont : ContinuousOn (Function.uncurry fun σ θ ↦ s θ σ)
      (Icc A B ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hds_cont : ContinuousOn (Function.uncurry fun σ θ ↦ ds θ σ)
      (Icc A B ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hs_deriv : ∀ σ ∈ Icc A B, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ s η σ) (ds θ σ) θ)
    (ht_mem : t ∈ Icc A B)
    (htt_mem : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), t_tilde θ ∈ Icc A B)
    (htt_deriv : HasDerivAt t_tilde dt_tilde θ₀)
    (hα : ∀ i, HasDerivAt (fun θ ↦ α i + (θ - θ₀) * dα i) (dα i) θ₀) :
    HasDerivAt
      (fun θ ↦
        Kp * (∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i t - s θ t) +
          Ki * ∫ σ in (t_tilde θ)..t,
            (∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i σ - s θ σ))
      (-Kp * ds θ₀ t - Ki * (∫ σ in (t_tilde θ₀)..t, ds θ₀ σ) -
        Ki * (∑ i : Fin M, α i * ϑ i (t_tilde θ₀) - s θ₀ (t_tilde θ₀)) * dt_tilde +
        Kp * ∑ i : Fin M, dα i * ϑ i t +
        Ki * ∫ σ in (t_tilde θ₀)..t, ∑ i : Fin M, dα i * ϑ i σ) θ₀ := by
  let Bbox : Set (ℝ × ℝ) := Icc A B ×ˢ Icc (θ₀ - δ) (θ₀ + δ)
  have hθ₀_mem : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hp_part := ipa_practical_proportional_rhs_hasDerivAt Kp α dα ϑ s hα
    (hs_deriv t ht_mem θ₀ hθ₀_mem)
  let F : ℝ → ℝ → ℝ := fun σ θ ↦ ∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i σ - s θ σ
  let Ft : ℝ → ℝ → ℝ := fun σ θ ↦ (∑ i : Fin M, dα i * ϑ i σ) - ds θ σ
  have hF_cont : ContinuousOn (Function.uncurry F) Bbox :=
    (continuousOn_affine_comb θ₀ α dα ϑ hϑ_cont _ _).sub hs_cont
  have hFt_cont : ContinuousOn (Function.uncurry Ft) Bbox :=
    (continuousOn_linear_comb dα ϑ hϑ_cont _ _).sub hds_cont
  have hF_deriv : ∀ σ ∈ Icc A B, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ F σ η) (Ft σ θ) θ := fun σ hσ θ hθ ↦
    (hasDerivAt_affine_comb θ₀ θ σ α dα ϑ).fun_sub (hs_deriv σ hσ θ hθ)
  have htt_ev : ∀ᶠ θ in 𝓝 θ₀, t_tilde θ ∈ Icc A B := by
    filter_upwards [Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ hθ
    exact htt_mem θ hθ
  have hint_deriv := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF_cont hFt_cont
    hF_deriv htt_ev (Eventually.of_forall fun _ ↦ ht_mem)
    htt_deriv (hasDerivAt_const θ₀ t)
  have hds_slice : ContinuousOn (fun σ ↦ ds θ₀ σ) (Icc A B) :=
    intervalIntegral.continuousOn_slice_left hds_cont hθ₀_mem
  have hint_split :
      (∫ σ in (t_tilde θ₀)..t, ((∑ i : Fin M, dα i * ϑ i σ) - ds θ₀ σ)) =
        (∫ σ in (t_tilde θ₀)..t, ∑ i : Fin M, dα i * ϑ i σ) -
          ∫ σ in (t_tilde θ₀)..t, ds θ₀ σ :=
    intervalIntegral.integral_sub
      ((continuous_finset_sum_aux Finset.univ _ fun i _ ↦
        continuous_const.mul (hϑ_cont i)).intervalIntegrable (t_tilde θ₀) t)
      ((hds_slice.mono (uIcc_subset_Icc (htt_mem θ₀ hθ₀_mem) ht_mem)).intervalIntegrable)
  have hF_tt : F (t_tilde θ₀) θ₀ = ∑ i : Fin M, α i * ϑ i (t_tilde θ₀) - s θ₀ (t_tilde θ₀) := by
    simp [F]
  refine (hp_part.fun_add (hint_deriv.const_mul Ki)).congr_deriv ?_
  dsimp [Ft]
  rw [hint_split, hF_tt]
  ring

/-- Practical parameterization, PI mode (`f_ℓ^{PI}`): differentiating the closed-loop Volterra
integral equation
`s(θ, σ) = s(θ, t₀) + ∫_{t₀}^σ (Kp e(θ, u) + Ki ∫_{t̃_ℓ(θ)}^u e(θ, v) dv) du`
under the integral sign and applying the Fundamental Theorem of Calculus yields
`∂_t ds(θ₀, t) = -Kp ds(θ₀, t) - Ki ∫_{t̃_ℓ(θ₀)}^t ds(θ₀, σ) dσ`
`- Ki (∑ α_i ϑ_i(t̃_ℓ(θ₀)) - s(θ₀, t̃_ℓ(θ₀))) t̃'_ℓ(θ₀)`
`+ Kp ∑ dα_i ϑ_i(t) + Ki ∫_{t̃_ℓ(θ₀)}^t ∑ dα_i ϑ_i(σ) dσ`. -/
theorem ipa_practical_pi_mode_deriv {M : ℕ} (Kp Ki A B t₀ t₁ t δ θ₀ ds₀ dt_tilde : ℝ)
    (hδ : 0 < δ) (ht₀_mem : t₀ ∈ Icc A B) (ht₁_mem : t₁ ∈ Icc A B) (ht : t ∈ Ioo t₀ t₁)
    (t_tilde : ℝ → ℝ) (α dα : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s ds : ℝ → ℝ → ℝ)
    (hϑ_cont : ∀ i, Continuous (ϑ i))
    (hs_cont : ContinuousOn (Function.uncurry fun σ θ ↦ s θ σ)
      (Icc A B ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hds_cont : ContinuousOn (Function.uncurry fun σ θ ↦ ds θ σ)
      (Icc A B ×ˢ Icc (θ₀ - δ) (θ₀ + δ)))
    (hs_deriv : ∀ σ ∈ Icc A B, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ s η σ) (ds θ σ) θ)
    (hs₀ : HasDerivAt (fun θ ↦ s θ t₀) ds₀ θ₀)
    (htt_mem : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), t_tilde θ ∈ Icc A B)
    (htt_deriv : HasDerivAt t_tilde dt_tilde θ₀)
    (hs_eq : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), ∀ σ ∈ Icc t₀ t₁,
      s θ σ = s θ t₀ + ∫ u in t₀..σ,
        (Kp * (∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i u - s θ u) +
          Ki * ∫ v in (t_tilde θ)..u,
            (∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i v - s θ v))) :
    HasDerivAt (fun σ ↦ ds θ₀ σ)
      (-Kp * ds θ₀ t - Ki * (∫ σ in (t_tilde θ₀)..t, ds θ₀ σ) -
        Ki * (∑ i : Fin M, α i * ϑ i (t_tilde θ₀) - s θ₀ (t_tilde θ₀)) * dt_tilde +
        Kp * ∑ i : Fin M, dα i * ϑ i t +
        Ki * ∫ σ in (t_tilde θ₀)..t, ∑ i : Fin M, dα i * ϑ i σ) t := by
  let Bbox_AB : Set (ℝ × ℝ) := Icc A B ×ˢ Icc (θ₀ - δ) (θ₀ + δ)
  let Bbox_t : Set (ℝ × ℝ) := Icc t₀ t₁ ×ˢ Icc (θ₀ - δ) (θ₀ + δ)
  have ht_sub_AB : Icc t₀ t₁ ⊆ Icc A B := Icc_subset_Icc ht₀_mem.1 ht₁_mem.2
  let E : ℝ → ℝ → ℝ := fun v θ ↦ ∑ i : Fin M, (α i + (θ - θ₀) * dα i) * ϑ i v - s θ v
  let Et : ℝ → ℝ → ℝ := fun v θ ↦ (∑ i : Fin M, dα i * ϑ i v) - ds θ v
  let G : ℝ → ℝ → ℝ := fun u θ ↦
    Kp * E u θ + Ki * (∫ v in (t_tilde θ₀)..u, E v θ) +
      Ki * ∫ v in (t_tilde θ)..(t_tilde θ₀), E v θ
  let Gt : ℝ → ℝ → ℝ := fun u θ ↦
    -Kp * ds θ u - Ki * (∫ v in (t_tilde θ₀)..u, ds θ v) +
      Kp * ∑ i : Fin M, dα i * ϑ i u +
      Ki * ∫ v in (t_tilde θ₀)..u, ∑ i : Fin M, dα i * ϑ i v
  let G_fixed : ℝ → ℝ → ℝ := fun u θ ↦ Kp * E u θ + Ki * ∫ v in (t_tilde θ₀)..u, E v θ
  have hE_cont : ContinuousOn (Function.uncurry E) Bbox_AB :=
    (continuousOn_affine_comb θ₀ α dα ϑ hϑ_cont _ _).sub hs_cont
  have hE_cont_t : ContinuousOn (Function.uncurry E) Bbox_t :=
    hE_cont.mono (Set.prod_mono_left ht_sub_AB)
  have hds_cont_t : ContinuousOn (Function.uncurry fun σ θ ↦ ds θ σ) Bbox_t :=
    hds_cont.mono (Set.prod_mono_left ht_sub_AB)
  have hEt_cont : ContinuousOn (Function.uncurry Et) Bbox_AB :=
    (continuousOn_linear_comb dα ϑ hϑ_cont _ _).sub hds_cont
  have hE_deriv : ∀ v ∈ Icc A B, ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
      HasDerivAt (fun η ↦ E v η) (Et v θ) θ := fun v hv θ hθ ↦
    (hasDerivAt_affine_comb θ₀ θ v α dα ϑ).fun_sub (hs_deriv v hv θ hθ)
  have hθ₀_mem : θ₀ ∈ Icc (θ₀ - δ) (θ₀ + δ) := ⟨by linarith, by linarith⟩
  have hint_fixed_cont : ContinuousOn
      (Function.uncurry fun u θ ↦ ∫ v in (t_tilde θ₀)..u, E v θ) Bbox_t :=
    continuousOn_box_integral_upper hE_cont (htt_mem θ₀ hθ₀_mem) ht_sub_AB
  have hG_fixed_cont : ContinuousOn (Function.uncurry G_fixed) Bbox_t :=
    (continuousOn_const.mul hE_cont_t).add (continuousOn_const.mul hint_fixed_cont)
  have hint_ds_fixed_cont : ContinuousOn
      (Function.uncurry fun u θ ↦ ∫ v in (t_tilde θ₀)..u, ds θ v) Bbox_t :=
    continuousOn_box_integral_upper hds_cont (htt_mem θ₀ hθ₀_mem) ht_sub_AB
  have hint_dϑ_fixed_cont : ContinuousOn
      (Function.uncurry fun u (_ : ℝ) ↦ ∫ v in (t_tilde θ₀)..u, ∑ i : Fin M, dα i * ϑ i v)
      Bbox_t :=
    continuousOn_box_integral_upper (continuousOn_linear_comb dα ϑ hϑ_cont _ _)
      (htt_mem θ₀ hθ₀_mem) ht_sub_AB
  have hGt_cont : ContinuousOn (Function.uncurry Gt) Bbox_t := by
    have h1 : ContinuousOn (Function.uncurry fun u θ ↦
        -Kp * ds θ u - Ki * (∫ v in (t_tilde θ₀)..u, ds θ v)) Bbox_t :=
      (continuousOn_const.mul hds_cont_t).sub (continuousOn_const.mul hint_ds_fixed_cont)
    have h2 : ContinuousOn (Function.uncurry fun u (_ : ℝ) ↦
        Kp * ∑ i : Fin M, dα i * ϑ i u) Bbox_t :=
      continuousOn_const.mul (continuousOn_linear_comb dα ϑ hϑ_cont _ _)
    exact (h1.add h2).add (continuousOn_const.mul hint_dϑ_fixed_cont)
  have h_move_deriv :
      HasDerivAt (fun θ ↦ ∫ v in (t_tilde θ)..(t_tilde θ₀), E v θ)
        (-E (t_tilde θ₀) θ₀ * dt_tilde) θ₀ := by
    have htt_ev : ∀ᶠ θ in 𝓝 θ₀, t_tilde θ ∈ Icc A B := by
      filter_upwards [Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ hθ
      exact htt_mem θ hθ
    have hd := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hE_cont hEt_cont
      hE_deriv htt_ev (Eventually.of_forall fun _ ↦ htt_mem θ₀ hθ₀_mem)
      htt_deriv (hasDerivAt_const θ₀ (t_tilde θ₀))
    refine hd.congr_deriv ?_
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    ring
  have ht₀_Icc : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 (le_of_lt (lt_trans ht.1 ht.2))
  have hs_ev_eq : ∀ σ ∈ Icc t₀ t₁,
      (fun θ ↦ s θ σ) =ᶠ[𝓝 θ₀] (fun θ ↦ s θ t₀ + ∫ u in t₀..σ, G u θ) := by
    intro σ hσ
    filter_upwards [Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ hθ
    rw [hs_eq θ hθ σ hσ]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_AB : u ∈ Icc A B := ht_sub_AB (uIcc_subset_Icc ht₀_Icc hσ hu)
    have hE_slice_θ : ContinuousOn (fun v ↦ E v θ) (Icc A B) :=
      intervalIntegral.continuousOn_slice_left hE_cont hθ
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hE_slice_θ.mono (uIcc_subset_Icc (htt_mem θ hθ) (htt_mem θ₀ hθ₀_mem))).intervalIntegrable
        (μ := volume))
      ((hE_slice_θ.mono (uIcc_subset_Icc (htt_mem θ₀ hθ₀_mem) hu_AB)).intervalIntegrable
        (μ := volume))
    dsimp [G]
    rw [← hadj]
    ring
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsub_half : Icc (θ₀ - δ / 2) (θ₀ + δ / 2) ⊆ Icc (θ₀ - δ) (θ₀ + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hG_part_deriv : ∀ u ∈ Icc t₀ t₁, ∀ θ ∈ Icc (θ₀ - δ / 2) (θ₀ + δ / 2),
      HasDerivAt (fun η ↦ G_fixed u η) (Gt u θ) θ := by
    intro u hu θ hθ
    have hθ_full : θ ∈ Icc (θ₀ - δ) (θ₀ + δ) := hsub_half hθ
    have hsub_θ : Icc (θ - δ / 2) (θ + δ / 2) ⊆ Icc (θ₀ - δ) (θ₀ + δ) :=
      Icc_subset_Icc (by linarith [hθ.1]) (by linarith [hθ.2])
    have hp : HasDerivAt (fun η ↦ Kp * E u η)
        (-Kp * ds θ u + Kp * ∑ i : Fin M, dα i * ϑ i u) θ :=
      (((hasDerivAt_affine_comb θ₀ θ u α dα ϑ).fun_sub
        (hs_deriv u (ht_sub_AB hu) θ hθ_full)).const_mul Kp).congr_deriv (by ring)
    have hint_d := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ2
      (hE_cont.mono (Set.prod_mono_right hsub_θ))
      (hEt_cont.mono (Set.prod_mono_right hsub_θ))
      (fun v hv η hη ↦ hE_deriv v hv η (hsub_θ hη))
      (Eventually.of_forall fun _ ↦ htt_mem θ₀ hθ₀_mem)
      (Eventually.of_forall fun _ ↦ ht_sub_AB hu)
      (hasDerivAt_const θ (t_tilde θ₀)) (hasDerivAt_const θ u)
    have hds_slice : ContinuousOn (fun v ↦ ds θ v) (Icc A B) :=
      intervalIntegral.continuousOn_slice_left hds_cont hθ_full
    have h_int1 :
        IntervalIntegrable (fun v ↦ ∑ i : Fin M, dα i * ϑ i v) volume (t_tilde θ₀) u :=
      (continuous_finset_sum_aux Finset.univ _ fun i _ ↦
        continuous_const.mul (hϑ_cont i)).intervalIntegrable (t_tilde θ₀) u
    have h_int2 : IntervalIntegrable (fun v ↦ ds θ v) volume (t_tilde θ₀) u :=
      (hds_slice.mono (uIcc_subset_Icc (htt_mem θ₀ hθ₀_mem) (ht_sub_AB hu))).intervalIntegrable
    have hint_split :
        (∫ v in (t_tilde θ₀)..u, ((∑ i : Fin M, dα i * ϑ i v) - ds θ v)) =
          (∫ v in (t_tilde θ₀)..u, ∑ i : Fin M, dα i * ϑ i v) -
            ∫ v in (t_tilde θ₀)..u, ds θ v :=
      intervalIntegral.integral_sub h_int1 h_int2
    refine (hp.fun_add (hint_d.const_mul Ki)).congr_deriv ?_
    dsimp [Gt, Et]
    rw [hint_split]
    ring
  have hφ : ∀ σ ∈ Icc t₀ t₁, HasDerivAt (fun θ ↦ ∫ u in t₀..σ, G_fixed u θ)
      (ds θ₀ σ - ds₀ - (σ - t₀) * (Ki * (-E (t_tilde θ₀) θ₀ * dt_tilde))) θ₀ := by
    intro σ hσ
    have hint2 : HasDerivAt
        (fun θ ↦ ∫ u in t₀..σ, Ki * ∫ v in (t_tilde θ)..(t_tilde θ₀), E v θ)
        ((σ - t₀) * (Ki * (-E (t_tilde θ₀) θ₀ * dt_tilde))) θ₀ := by
      have hmul := (h_move_deriv.const_mul Ki).const_mul (σ - t₀)
      refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hG_split : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ),
        (∫ u in t₀..σ, G u θ) =
          (∫ u in t₀..σ, G_fixed u θ) +
            ∫ u in t₀..σ, Ki * ∫ v in (t_tilde θ)..(t_tilde θ₀), E v θ := by
      intro θ hθ
      have h1_int : IntervalIntegrable (fun u ↦ G_fixed u θ) volume t₀ σ :=
        ((intervalIntegral.continuousOn_slice_left hG_fixed_cont hθ).mono
          (uIcc_subset_Icc ht₀_Icc hσ)).intervalIntegrable
      have h2_int : IntervalIntegrable
          (fun _ : ℝ ↦ Ki * ∫ v in (t_tilde θ)..(t_tilde θ₀), E v θ) volume t₀ σ :=
        intervalIntegrable_const
      exact intervalIntegral.integral_add h1_int h2_int
    have h_ev : (fun θ ↦ ∫ u in t₀..σ, G_fixed u θ) =ᶠ[𝓝 θ₀]
        (fun θ ↦ (s θ σ - s θ t₀) -
          ∫ u in t₀..σ, Ki * ∫ v in (t_tilde θ)..(t_tilde θ₀), E v θ) := by
      filter_upwards [hs_ev_eq σ hσ,
        Icc_mem_nhds (sub_lt_self θ₀ hδ) (lt_add_of_pos_right θ₀ hδ)] with θ h1 h2
      linarith [hG_split θ h2]
    exact (((hs_deriv σ (ht_sub_AB hσ) θ₀ hθ₀_mem).fun_sub hs₀).fun_sub
      hint2).congr_of_eventuallyEq h_ev
  have hbox := hasDerivAt_integral_box_rhs hδ2 ht
    (hG_fixed_cont.mono (Set.prod_mono_right hsub_half))
    (hGt_cont.mono (Set.prod_mono_right hsub_half))
    hG_part_deriv hφ
  have hlin_t : HasDerivAt
      (fun σ ↦ ds₀ + (σ - t₀) * (Ki * (-E (t_tilde θ₀) θ₀ * dt_tilde)))
      (Ki * (-E (t_tilde θ₀) θ₀ * dt_tilde)) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).mul_const
      (Ki * (-E (t_tilde θ₀) θ₀ * dt_tilde))).const_add ds₀
  have hsum := hbox.fun_add hlin_t
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by ring)).congr_deriv ?_
  dsimp [Gt, E]
  ring

private lemma hasDerivAt_one_sub_mul_exp_neg (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.exp (-u))
      ((-1) * Real.exp (-x) + (1 - x) * (-Real.exp (-x))) x := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have h1sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
    refine ((hasDerivAt_id x).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
      (f := fun u : ℝ ↦ 1 - u) ?_
    exact Eventually.of_forall fun u ↦ by ring
  exact h1sub.mul hexp

private lemma volterra_pi_inner_integral (θ σ : ℝ) :
    (∫ u in (0 : ℝ)..σ, (θ - θ * (1 - (1 - u) * Real.exp (-u)))) =
      θ * (σ * Real.exp (-σ)) := by
  let F : ℝ → ℝ := fun u ↦ θ * (u * Real.exp (-u))
  have hF_deriv : ∀ u ∈ uIcc (0 : ℝ) σ,
      HasDerivAt F (θ - θ * (1 - (1 - u) * Real.exp (-u))) u := by
    intro u _
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have huexp : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-x))
        (1 * Real.exp (-u) + u * (-Real.exp (-u))) u :=
      (hasDerivAt_id u).mul hexp
    refine (huexp.const_mul θ).congr_deriv ?_
    ring
  have hexp_cont : Continuous (fun u : ℝ ↦ Real.exp (-u)) :=
    Real.continuous_exp.comp continuous_neg
  have hint_cont : Continuous (fun u : ℝ ↦ θ - θ * (1 - (1 - u) * Real.exp (-u))) :=
    continuous_const.sub (continuous_const.mul
      (continuous_const.sub ((continuous_const.sub continuous_id).mul hexp_cont)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hint_cont.intervalIntegrable 0 σ)
  dsimp [F] at hftc
  simp only [zero_mul, mul_zero, sub_zero] at hftc
  exact hftc

private lemma volterra_pi_outer_integral (θ τ : ℝ) :
    θ * (1 - (1 - τ) * Real.exp (-τ)) =
      ∫ σ in (0 : ℝ)..τ, (2 * (θ - θ * (1 - (1 - σ) * Real.exp (-σ))) +
        ∫ u in (0 : ℝ)..σ, (θ - θ * (1 - (1 - u) * Real.exp (-u)))) := by
  have hrew : (fun σ : ℝ ↦ 2 * (θ - θ * (1 - (1 - σ) * Real.exp (-σ))) +
      ∫ u in (0 : ℝ)..σ, (θ - θ * (1 - (1 - u) * Real.exp (-u)))) =
      fun σ : ℝ ↦ θ * ((2 - σ) * Real.exp (-σ)) := by
    ext σ
    rw [volterra_pi_inner_integral θ σ]
    ring
  rw [hrew]
  have hs_deriv : ∀ σ ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (fun x : ℝ ↦ θ * (1 - (1 - x) * Real.exp (-x)))
        (θ * ((2 - σ) * Real.exp (-σ))) σ := by
    intro σ _
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) * Real.exp (-x))
        (-((-1) * Real.exp (-σ) + (1 - σ) * (-Real.exp (-σ)))) σ := by
      refine ((hasDerivAt_one_sub_mul_exp_neg σ).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
        (f := fun x : ℝ ↦ 1 - (1 - x) * Real.exp (-x)) ?_
      exact Eventually.of_forall fun x ↦ by ring
    refine (hsub.const_mul θ).congr_deriv ?_
    ring
  have hexp_cont : Continuous (fun σ : ℝ ↦ Real.exp (-σ)) :=
    Real.continuous_exp.comp continuous_neg
  have hint_cont : Continuous (fun σ : ℝ ↦ θ * ((2 - σ) * Real.exp (-σ))) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul hexp_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hs_deriv
    (hint_cont.intervalIntegrable 0 τ)
  have h0 : θ * (1 - (1 - (0 : ℝ)) * Real.exp (-(0 : ℝ))) = 0 := by simp
  rw [h0, sub_zero] at hftc
  exact hftc.symm

/-- Counterexample showing that the Section V PI-mode sensitivity expression
`∂ f_k(t) / ∂ s = -(Kp + Ki (t - t̃_ℓ))` (`sections/optimization.tex:56`) does not govern the
closed-loop time derivative `d/dt (∂ s / ∂ θ)`: for `Kp = 2`, `Ki = 1`, constant target
`ϑ₁(t) = 1`, activation time `t̃_ℓ = 0`, and `θ₀ = 1/4`, the exact unsaturated closed-loop
trajectory `s(θ, τ) = θ (1 - (1 - τ) e^{-τ})` satisfies
`s(θ, τ) = ∫_0^τ (2 (θ - s(θ, σ)) + ∫_0^σ (θ - s(θ, u)) du) dσ`,
has true sensitivity derivative `d/dt (∂_θ s)(1/4, 1) = e^{-1} ≠ 0`, whereas substituting
`∂ f / ∂ s = -(Kp + Ki (t - t̃_ℓ)) = -3` into Eq. (21) yields `0`. -/
theorem pi_ipa_volterra_counterexample :
    let s : ℝ → ℝ → ℝ := fun θ τ ↦ θ * (1 - (1 - τ) * Real.exp (-τ))
    (∀ θ τ : ℝ, s θ τ = ∫ σ in (0 : ℝ)..τ,
      (2 * (θ - s θ σ) + ∫ u in (0 : ℝ)..σ, (θ - s θ u))) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      |2 * ((1 / 4 : ℝ) - s (1 / 4) τ) + ∫ u in (0 : ℝ)..τ, ((1 / 4 : ℝ) - s (1 / 4) u)| < 1) ∧
    HasDerivAt (fun τ ↦ deriv (fun θ ↦ s θ τ) (1 / 4)) (Real.exp (-1)) 1 ∧
    -(2 + 1 * ((1 : ℝ) - 0)) * deriv (fun θ ↦ s θ 1) (1 / 4) +
        (2 * 1 + 1 * ∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 0 ∧
      Real.exp (-1) ≠ 0 := by
  intro s
  refine ⟨volterra_pi_outer_integral, ?_, ?_, ?_, Real.exp_ne_zero (-1)⟩
  · intro τ hτ
    dsimp [s]
    rw [volterra_pi_inner_integral (1 / 4) τ]
    have hrew : 2 * ((1 / 4 : ℝ) - (1 / 4 : ℝ) * (1 - (1 - τ) * Real.exp (-τ))) +
        (1 / 4 : ℝ) * (τ * Real.exp (-τ)) =
        ((2 - τ) / 4) * Real.exp (-τ) := by
      ring
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos (-τ))]
    have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
    have habs_le : |(2 - τ) / 4| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2]
    nlinarith [Real.exp_pos (-τ)]
  · have hderiv_theta : ∀ τ : ℝ,
        deriv (fun θ ↦ s θ τ) (1 / 4) = 1 - (1 - τ) * Real.exp (-τ) := by
      intro τ
      have hd : HasDerivAt (fun θ : ℝ ↦ θ * (1 - (1 - τ) * Real.exp (-τ)))
          (1 * (1 - (1 - τ) * Real.exp (-τ))) (1 / 4) :=
        (hasDerivAt_id (1 / 4 : ℝ)).mul_const (1 - (1 - τ) * Real.exp (-τ))
      exact (hd.congr_deriv (one_mul _)).deriv
    have hsub : HasDerivAt (fun τ ↦ 1 - (1 - τ) * Real.exp (-τ)) (Real.exp (-1)) 1 := by
      have h0 : HasDerivAt (fun τ ↦ 1 - (1 - τ) * Real.exp (-τ))
          (-((-1) * Real.exp (-1) + (1 - 1) * (-Real.exp (-1)))) 1 := by
        refine ((hasDerivAt_one_sub_mul_exp_neg 1).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
          (f := fun τ : ℝ ↦ 1 - (1 - τ) * Real.exp (-τ)) ?_
        exact Eventually.of_forall fun τ ↦ by ring
      exact h0.congr_deriv (by ring)
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall hderiv_theta)
  · have hd1 : deriv (fun θ ↦ s θ 1) (1 / 4) = 1 := by
      have hd : HasDerivAt (fun θ : ℝ ↦ θ * (1 - (1 - (1 : ℝ)) * Real.exp (-1)))
          (1 * (1 - (1 - (1 : ℝ)) * Real.exp (-1))) (1 / 4) :=
        (hasDerivAt_id (1 / 4 : ℝ)).mul_const _
      exact (hd.congr_deriv (by ring)).deriv
    rw [hd1, intervalIntegral.integral_const, smul_eq_mul]
    norm_num

/-- Practical parameterization, internal mode switch continuity: when `f_left = f_right` across an
internal mode transition, `ds_right = ds_left`. -/
theorem ipa_practical_internal_switch_no_jump {s_left s_right : ℝ → ℝ → ℝ} {τ : ℝ → ℝ}
    {θ₀ dτ ds_left f ds_right : ℝ}
    (hs_left_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ s_left θ t) (τ θ₀, θ₀))
    (hs_right_diff : DifferentiableAt ℝ (Function.uncurry fun t θ ↦ s_right θ t) (τ θ₀, θ₀))
    (hf_left : HasDerivAt (fun t ↦ s_left θ₀ t) f (τ θ₀))
    (hds_left : HasDerivAt (fun θ ↦ s_left θ (τ θ₀)) ds_left θ₀)
    (hf_right : HasDerivAt (fun t ↦ s_right θ₀ t) f (τ θ₀))
    (hds_right : HasDerivAt (fun θ ↦ s_right θ (τ θ₀)) ds_right θ₀)
    (hτ : HasDerivAt τ dτ θ₀)
    (hcont : ∀ᶠ θ in 𝓝 θ₀, s_left θ (τ θ) = s_right θ (τ θ)) :
    ds_right = ds_left := by
  have hj := ipa_state_boundary_jump hs_left_diff hs_right_diff hf_left hds_left
    hf_right hds_right hτ hcont
  linarith

/-- Practical parameterization, induced tracking-period event `τ_k(φ) = ∑_{m ≤ ℓ} φ_m`:
`∂_{φ_m} τ_k = 1` for `m ≤ ℓ` and `0` for `m > ℓ`. -/
theorem ipa_practical_induced_event_deriv {L : ℕ} (ℓ m : Fin L) (φ₀ : Fin L → ℝ) :
    HasDerivAt
      (fun x ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin L ↦ r ≤ ℓ), Function.update φ₀ m x r)
      (if m ≤ ℓ then 1 else 0) (φ₀ m) := by
  have hd : HasDerivAt
      (fun x ↦ ∑ r : Fin L, if r ≤ ℓ then Function.update φ₀ m x r else 0)
      (∑ r : Fin L, if r ≤ ℓ then (if r = m then (1 : ℝ) else 0) else 0) (φ₀ m) := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    by_cases hr_le : r ≤ ℓ
    · by_cases hrm : r = m
      · subst hrm
        simp only [hr_le, ↓reduceIte, Function.update_self]
        exact hasDerivAt_id (φ₀ r)
      · simp only [hr_le, hrm, ↓reduceIte, Function.update_of_ne hrm]
        exact hasDerivAt_const (φ₀ m) (φ₀ r)
    · simp only [hr_le, ↓reduceIte]
      exact hasDerivAt_const (φ₀ m) (0 : ℝ)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    Finset.sum_filter (fun r : Fin L ↦ r ≤ ℓ) (Function.update φ₀ m x))).congr_deriv ?_
  have hcollapse :
      (∑ r : Fin L, if r ≤ ℓ then (if r = m then (1 : ℝ) else 0) else 0) =
        ∑ r : Fin L, if r = m then (if m ≤ ℓ then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrm : r = m
    · subst hrm; simp
    · simp [hrm]
  rw [hcollapse, Finset.sum_ite_eq' Finset.univ m]
  simp

end Papers.arxiv_2210_01294
