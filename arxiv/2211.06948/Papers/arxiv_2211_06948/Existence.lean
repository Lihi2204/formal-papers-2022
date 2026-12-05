module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_06948.Trajectories

/-!
# Global Existence and Uniqueness of `(CDS)` and `(PCDS)` Trajectories

This module specializes `exists_and_eqOn_global_projected_ode` to the unperturbed viscosity
dynamical system `(CDS)` (Theorem 3.1, Step 1, ) and the perturbed viscosity
dynamical system `(PCDS)` (Theorem 4.1, first assertion, ) from Ramzi May,
*On the convergence of the continuous version of the Moudafi's viscosity approximation method*
(`arXiv:2211.06948`, staged source `main.tex` dated September 27, 2023).

## Main declarations

- `Papers.arxiv_2211_06948.exists_and_eqOn_isCDSTrajectory`,
  `Papers.arxiv_2211_06948.cdsTrajectory`, `Papers.arxiv_2211_06948.cdsTrajectory_def`,
  `Papers.arxiv_2211_06948.isCDSTrajectory_cdsTrajectory`,
  `Papers.arxiv_2211_06948.eqOn_cdsTrajectory_of_isCDSTrajectory`.
- `Papers.arxiv_2211_06948.exists_and_eqOn_isPCDSTrajectory`,
  `Papers.arxiv_2211_06948.pcdsTrajectory`, `Papers.arxiv_2211_06948.pcdsTrajectory_def`,
  `Papers.arxiv_2211_06948.isPCDSTrajectory_pcdsTrajectory`,
  `Papers.arxiv_2211_06948.eqOn_pcdsTrajectory_of_isPCDSTrajectory`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

-  (Section 3, Theorem 3.1, Step 1): `exists_and_eqOn_isCDSTrajectory`,
  `cdsTrajectory`, `isCDSTrajectory_cdsTrajectory`, `eqOn_cdsTrajectory_of_isCDSTrajectory`.
-  (Section 4, Theorem 4.1, existence and uniqueness of `y`):
  `exists_and_eqOn_isPCDSTrajectory`, `pcdsTrajectory`, `isPCDSTrajectory_pcdsTrajectory`,
  `eqOn_pcdsTrajectory_of_isPCDSTrajectory`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

section ExistenceUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Global existence and uniqueness of trajectories for `(CDS)`**: for every nonempty closed
convex `C ⊆ H`, `α ∈ [0, 1]`, `α`-Lipschitz `f : C → C`, nonexpansive `T : C → C`, continuous
`θ : [0, ∞) → [0, 1]`, and `x₀ ∈ C`, `(CDS)` admits a global trajectory `x`, and any two
trajectories coincide on `[0, ∞)`. -/
theorem exists_and_eqOn_isCDSTrajectory {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    (∃ x : ℝ → H, IsCDSTrajectory C f T θ x₀ x) ∧
      ∀ x₁ x₂ : ℝ → H, IsCDSTrajectory C f T θ x₀ x₁ → IsCDSTrajectory C f T θ x₀ x₂ →
        EqOn x₁ x₂ (Ici 0) := by
  obtain ⟨⟨z, hz_c1, hz_mem, hz0, hz_eq⟩, huniq⟩ :=
    exists_and_eqOn_global_projected_ode (G := viscRhs C f T θ)
      hC_closed hC_conv
      (fun t ht x ↦ viscRhs_mem hC_ne hC_closed hC_conv hf_maps hT_maps
        (hθ_mem t ht).1 (hθ_mem t ht).2 x)
      (fun T₀ _ ↦ ⟨1, fun t ht ↦ LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
        have hcoeff : 1 - (1 - α) * θ t ≤ 1 := by nlinarith [(hθ_mem t ht.1).1]
        exact (norm_viscRhs_sub_le hC_ne hC_closed hC_conv hα₀ hf_lip hT_lip
          (hθ_mem t ht.1).1 (hθ_mem t ht.1).2 x₁ x₂).trans
          (mul_le_of_le_one_left (norm_nonneg _) hcoeff)⟩)
      (fun x ↦ (hθ_cont.smul continuousOn_const).add
        ((continuousOn_const.sub hθ_cont).smul continuousOn_const))
      hx₀
  refine ⟨⟨z, hz_c1, hz_mem, hz0, fun t ht ↦ ?_⟩, fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  · have h1 := hz_eq t ht
    rw [viscRhs_eq_of_mem f T θ t (hz_mem t ht)] at h1
    exact h1
  · refine huniq x₁ x₂ hx₁.contDiffOn hx₁.initial (fun t ht ↦ ?_)
      hx₂.contDiffOn hx₂.initial (fun t ht ↦ ?_)
    · rw [viscRhs_eq_of_mem f T θ t (hx₁.mem_set ht)]
      exact hx₁.derivWithin_add_eq ht
    · rw [viscRhs_eq_of_mem f T θ t (hx₂.mem_set ht)]
      exact hx₂.derivWithin_add_eq ht

/-- Canonical selector for a trajectory of `(CDS)`, returning `0` if none exists. -/
noncomputable def cdsTrajectory (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (x₀ : H) : ℝ → H := by
  classical exact if h : ∃ x, IsCDSTrajectory C f T θ x₀ x then h.choose else 0

omit [CompleteSpace H] in
/-- Definitional unfolding of `cdsTrajectory`. -/
theorem cdsTrajectory_def (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (x₀ : H) :
    cdsTrajectory C f T θ x₀ =
      (by classical exact if h : ∃ x, IsCDSTrajectory C f T θ x₀ x then h.choose else 0) := rfl

/-- Under the hypotheses of `exists_and_eqOn_isCDSTrajectory`, `cdsTrajectory` is a trajectory of
`(CDS)`. -/
theorem isCDSTrajectory_cdsTrajectory {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    IsCDSTrajectory C f T θ x₀ (cdsTrajectory C f T θ x₀) := by
  classical
  have hex := (exists_and_eqOn_isCDSTrajectory hC_ne hC_closed hC_conv hα₀ hα₁ hf_maps hT_maps
    hf_lip hT_lip hθ_cont hθ_mem hx₀).1
  rw [cdsTrajectory_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Any trajectory `x` of `(CDS)` agrees with `cdsTrajectory` on `[0, ∞)`. -/
theorem eqOn_cdsTrajectory_of_isCDSTrajectory {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) :
    EqOn x (cdsTrajectory C f T θ x₀) (Ici 0) :=
  (exists_and_eqOn_isCDSTrajectory hC_ne hC_closed hC_conv hα₀ hα₁ hf_maps hT_maps hf_lip hT_lip
    hθ_cont hθ_mem hx₀).2 x (cdsTrajectory C f T θ x₀) hx
    (isCDSTrajectory_cdsTrajectory hC_ne hC_closed hC_conv hα₀ hα₁ hf_maps hT_maps hf_lip hT_lip
      hθ_cont hθ_mem hx₀)

/-- **Global existence and uniqueness of trajectories for `(PCDS)`**: for every nonempty closed
convex `C ⊆ H`, `α ≤ 1`, `α`-Lipschitz `f` on `C`, nonexpansive `T` on `C`, continuous
`θ : [0, ∞) → [0, ∞)`, continuous `h : [0, ∞) → H`, and `x₀ ∈ C`, `(PCDS)` admits a global
trajectory `y`, and any two trajectories coincide on `[0, ∞)`. -/
theorem exists_and_eqOn_isPCDSTrajectory {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₁ : α ≤ 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ θ t)
    {h : ℝ → H} (hh_cont : ContinuousOn h (Ici 0))
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    (∃ y : ℝ → H, IsPCDSTrajectory C f T θ h x₀ y) ∧
      ∀ y₁ y₂ : ℝ → H,
        IsPCDSTrajectory C f T θ h x₀ y₁ →
        IsPCDSTrajectory C f T θ h x₀ y₂ →
        EqOn y₁ y₂ (Ici 0) := by
  obtain ⟨⟨z, hz_c1, hz_mem, hz0, hz_eq⟩, huniq⟩ :=
    exists_and_eqOn_global_projected_ode
      (G := perturbedViscRhs C f T θ h) hC_closed hC_conv
      (fun t _ x ↦ perturbedViscRhs_mem hC_ne hC_closed hC_conv f T θ h t x)
      (fun T₀ _ ↦ by
        obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hθ_cont.mono Icc_subset_Ici_self)
        let K : ℝ≥0 := ⟨1 + 2 * max Mθ 0, by positivity⟩
        refine ⟨K, fun t ht ↦ LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
        rw [dist_eq_norm, dist_eq_norm]
        refine (norm_perturbedViscRhs_sub_le hC_ne hC_closed hC_conv hα₁ hf_lip hT_lip
          (hθ_nonneg t ht.1) h x₁ x₂).trans ?_
        have hθ_le : θ t ≤ max Mθ 0 :=
          (le_abs_self (θ t)).trans ((Real.norm_eq_abs (θ t)) ▸ (hMθ t ht).trans (le_max_left Mθ 0))
        have hK_ge : 1 + 2 * θ t ≤ (K : ℝ) := by
          change 1 + 2 * θ t ≤ 1 + 2 * max Mθ 0
          linarith
        exact mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _))
      (fun x ↦ (continuous_metricProj C).comp_continuousOn
        (((hθ_cont.smul continuousOn_const).add
          ((continuousOn_const.sub hθ_cont).smul continuousOn_const)).add hh_cont))
      hx₀
  refine ⟨⟨z, hz_c1, hz_mem, hz0, fun t ht ↦ ?_⟩, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · have h1 := hz_eq t ht
    rw [perturbedViscRhs_def,
      viscRhs_eq_of_mem f T θ t (hz_mem t ht)] at h1
    exact h1
  · refine huniq y₁ y₂ hy₁.contDiffOn hy₁.initial (fun t ht ↦ ?_)
      hy₂.contDiffOn hy₂.initial (fun t ht ↦ ?_)
    · rw [perturbedViscRhs_def,
        viscRhs_eq_of_mem f T θ t (hy₁.mem_set ht)]
      exact hy₁.derivWithin_add_eq ht
    · rw [perturbedViscRhs_def,
        viscRhs_eq_of_mem f T θ t (hy₂.mem_set ht)]
      exact hy₂.derivWithin_add_eq ht

/-- Canonical selector for a trajectory of `(PCDS)`, returning `0` if none exists. -/
noncomputable def pcdsTrajectory (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (h : ℝ → H)
    (x₀ : H) : ℝ → H := by
  classical
  exact if hex : ∃ y, IsPCDSTrajectory C f T θ h x₀ y then hex.choose else 0

/-- Definitional unfolding of `pcdsTrajectory`. -/
theorem pcdsTrajectory_def (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (h : ℝ → H) (x₀ : H) :
    pcdsTrajectory C f T θ h x₀ =
      (by
        classical
        exact if hex : ∃ y, IsPCDSTrajectory C f T θ h x₀ y
          then hex.choose else 0) := rfl

/-- Under the hypotheses of `exists_and_eqOn_isPCDSTrajectory`, `pcdsTrajectory` is a trajectory of
`(PCDS)`. -/
theorem isPCDSTrajectory_pcdsTrajectory {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₁ : α ≤ 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ θ t)
    {h : ℝ → H} (hh_cont : ContinuousOn h (Ici 0))
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    IsPCDSTrajectory C f T θ h x₀ (pcdsTrajectory C f T θ h x₀) := by
  classical
  have hex := (exists_and_eqOn_isPCDSTrajectory hC_ne hC_closed hC_conv hα₁ hf_lip hT_lip
    hθ_cont hθ_nonneg hh_cont hx₀).1
  rw [pcdsTrajectory_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Any trajectory `y` of `(PCDS)` agrees with `pcdsTrajectory` on `[0, ∞)`. -/
theorem eqOn_pcdsTrajectory_of_isPCDSTrajectory {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₁ : α ≤ 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Ici 0))
    (hθ_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ θ t)
    {h : ℝ → H} (hh_cont : ContinuousOn h (Ici 0))
    {x₀ : H} (hx₀ : x₀ ∈ C) {y : ℝ → H}
    (hy : IsPCDSTrajectory C f T θ h x₀ y) :
    EqOn y (pcdsTrajectory C f T θ h x₀) (Ici 0) :=
  (exists_and_eqOn_isPCDSTrajectory hC_ne hC_closed hC_conv hα₁ hf_lip hT_lip
    hθ_cont hθ_nonneg hh_cont hx₀).2 y (pcdsTrajectory C f T θ h x₀) hy
    (isPCDSTrajectory_pcdsTrajectory hC_ne hC_closed hC_conv hα₁ hf_lip hT_lip
      hθ_cont hθ_nonneg hh_cont hx₀)

end ExistenceUniqueness

end Papers.arxiv_2211_06948
