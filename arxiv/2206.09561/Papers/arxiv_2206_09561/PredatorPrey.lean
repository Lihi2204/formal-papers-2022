module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Isaiah Meyers, "Harmonic
   Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model", arXiv:2206.09561,
   https://arxiv.org/abs/2206.09561, DOI: https://doi.org/10.1080/0025570X.2022.2055424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09561.Basic
public import Papers.arxiv_2206_09561.LyapunovTheory

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Damped Predator-Prey Model: Global Attraction and Bifurcation to Extinction

Formalization under standard Lean axioms of Sections 5 and 6 of Sergiy Koshkin and Isaiah
Meyers, *"Harmonic Oscillators of Mathematical Biology: Many Faces of a Predator-Prey Model"*
(`arXiv:2206.09561`):

1. **Lotka–Volterra sublevel monotonicity and trapping**: along any global forward trajectory of
   `dampedPPField α β γ δ σ` starting in `openFirstQuadrant` with `0 ≤ α` and `0 < β, γ, δ, σ`,
   the Lotka–Volterra Lyapunov function `lvLyapunov β γ σ (dampedPPA α γ δ σ)` is antitone on
   `[0, ∞)`, and every open-quadrant sublevel set `{p ∈ openFirstQuadrant | V p ≤ C}` is
   positively invariant.
2. **Global attraction to the coexistence equilibrium**: for `0 ≤ α`, `0 < β, γ, δ, σ`, and
   `α * σ < γ * δ`, every trajectory starting in `openFirstQuadrant` converges to
   `coexEquilibrium α β γ δ σ = (σ / γ, a / β)` as $t \to \infty$ (extending the $\alpha > 0$
   statement to $\alpha = 0$ for the plant-growth reduction), making `coexEquilibrium` globally
   asymptotically stable in `openFirstQuadrant`.
3. **Bifurcation to predator extinction**: defining the right-open upper half-quadrant
   `posXNonnegY = {p | 0 < p.1 ∧ 0 ≤ p.2}`, proving its positive invariance for `0 ≤ α, β` and
   `0 < δ`, establishing monotonicity of `extinctLyapunov β γ (δ / α * γ)` when `γ * δ ≤ α * σ`,
   and proving convergence to `extinctEquilibrium α δ = (δ / α, 0)` in both the subcritical
   regime `γ * δ < α * σ` (with global asymptotic stability in `posXNonnegY`) and the critical
   regime `γ * δ = α * σ`.
4. **Concrete witnesses**: parameter witnesses for coexistence global attraction (`α > 0` and
   `α = 0`), subcritical extinction, and critical-threshold extinction.

## Main declarations

* `lvLyapunov_antitoneOn_dampedPP`, `lvLyapunov_le_initial_dampedPP`,
  `isPositivelyInvariant_lvLyapunov_sublevel`, `dampedPPSol_lvLyapunov_le`
* `omegaLimitSet_eq_singleton_coexEquilibrium`, `tendsto_coexEquilibrium_of_nonneg_alpha`,
  `dampedPPSol_tendsto_coexEquilibrium_of_nonneg_alpha`, `dampedPP_globalAttraction`,
  `dampedPP_isGloballyAsymptoticallyStableIn`
* `posXNonnegY`, `posXNonnegY_def`, `mem_posXNonnegY_iff`,
  `openFirstQuadrant_subset_posXNonnegY`, `posXNonnegY_subset_closedFirstQuadrant`,
  `extinctEquilibrium_mem_posXNonnegY`, `mem_posXNonnegY_of_hasDerivWithinAt_Ici`,
  `isPositivelyInvariant_posXNonnegY`, `dampedPPSol_mem_posXNonnegY`
* `continuousOn_fderiv_extinctLyapunov`, `extinctLyapunov_antitoneOn_dampedPP`,
  `extinctLyapunov_le_initial_dampedPP`, `isPositivelyInvariant_extinctLyapunov_sublevel`,
  `omegaLimitSet_eq_singleton_extinctEquilibrium`,
  `dampedPP_extinction_tendsto_of_mem_posXNonnegY`, `dampedPP_extinction_tendsto`,
  `dampedPPSol_extinction_tendsto_of_mem_posXNonnegY`, `dampedPPSol_extinction_tendsto`,
  `dampedPP_extinction_isGloballyAsymptoticallyStableIn`
* Witnesses: `witness_globalAttraction_coexistence`, `witness_globalAttraction_alpha_zero`,
  `witness_extinction_subcritical`, `witness_extinction_critical`

## Source correspondence

* `main.tex`:
  * Section 5 ("Global attraction", lines 218--232, Theorem 2 `\label{GlobAttr}`):
    `lvLyapunov_antitoneOn_dampedPP`, `isPositivelyInvariant_lvLyapunov_sublevel`,
    `tendsto_coexEquilibrium_of_nonneg_alpha`, `dampedPP_globalAttraction`, and
    `dampedPP_isGloballyAsymptoticallyStableIn` (together with the $\alpha = 0$ case used in
    Section 8).
  * Section 6 ("Bifurcation to predator extinction", lines 233--243):
    `posXNonnegY`, `isPositivelyInvariant_posXNonnegY`, `extinctLyapunov_antitoneOn_dampedPP`,
    `dampedPP_extinction_tendsto_of_mem_posXNonnegY`, `dampedPP_extinction_tendsto`, and
    `dampedPP_extinction_isGloballyAsymptoticallyStableIn`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2206_09561

/-! ### 1. Lotka–Volterra Sublevel Monotonicity and Trapping (§5) -/

section CoexistenceTrapping

private lemma dampedPP_mem_openFirstQuadrant_along {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    ∀ t ≥ 0, p t ∈ openFirstQuadrant :=
  mem_openFirstQuadrant_of_hasDerivWithinAt_Ici hα hβ hδ (hp.apply_zero.symm ▸ hp₀) hp.2.2

/-- Along any global forward solution `p` of `dampedPPField α β γ δ σ` starting in
`openFirstQuadrant` with `0 ≤ α` and `0 < β, γ, δ, σ`, the Lotka–Volterra Lyapunov function
`lvLyapunov β γ σ (dampedPPA α γ δ σ)` is antitone on `[0, ∞)`. -/
theorem lvLyapunov_antitoneOn_dampedPP {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    AntitoneOn (lvLyapunov β γ σ (dampedPPA α γ δ σ) ∘ p) (Set.Ici 0) := by
  have hp_open : ∀ t ≥ 0, p t ∈ openFirstQuadrant :=
    dampedPP_mem_openFirstQuadrant_along hα hβ.le hδ hp₀ hp
  have hd : ∀ t ≥ 0, HasDerivWithinAt (lvLyapunov β γ σ (dampedPPA α γ δ σ) ∘ p)
      (fderiv ℝ (lvLyapunov β γ σ (dampedPPA α γ δ σ)) (p t) (dampedPPField α β γ δ σ (p t)))
      (Ici 0) t := fun t ht ↦ by
    have hpt := mem_openFirstQuadrant_iff.mp (hp_open t ht)
    have hf := (hasFDerivAt_lvLyapunov β γ σ (dampedPPA α γ δ σ) hpt.1 hpt.2).comp_hasDerivWithinAt
      t (hp.hasDerivWithinAt ht)
    rwa [← fderiv_lvLyapunov β γ σ (dampedPPA α γ δ σ) hpt.1 hpt.2] at hf
  have hcont : ContinuousOn (lvLyapunov β γ σ (dampedPPA α γ δ σ) ∘ p) (Ici 0) := fun t ht ↦
    (hd t ht).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have hpt := mem_openFirstQuadrant_iff.mp (hp_open t (interior_subset ht))
  rw [dampedPPField_apply, dampedPPA_def]
  exact lvLyapunov_fderiv_dampedPP_nonpos hγ.ne' hδ.le hσ hpt.1 hpt.2

/-- Along any global forward solution `p` of `dampedPPField α β γ δ σ` starting in
`openFirstQuadrant` with `0 ≤ α` and `0 < β, γ, δ, σ`, the Lotka–Volterra Lyapunov value never
exceeds its initial value `lvLyapunov β γ σ (dampedPPA α γ δ σ) p₀`. -/
theorem lvLyapunov_le_initial_dampedPP {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    ∀ t ≥ 0,
      lvLyapunov β γ σ (dampedPPA α γ δ σ) (p t) ≤ lvLyapunov β γ σ (dampedPPA α γ δ σ) p₀ :=
  fun t ht ↦ by
    have hle := lvLyapunov_antitoneOn_dampedPP hα hβ hγ hδ hσ hp₀ hp le_rfl ht ht
    simpa only [Function.comp_apply, hp.apply_zero] using hle

/-- Specialization of `lvLyapunov_le_initial_dampedPP` to the canonical global solution
`dampedPPSol α β γ δ σ p₀`. -/
theorem dampedPPSol_lvLyapunov_le {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ openFirstQuadrant) {t : ℝ} (ht : 0 ≤ t) :
    lvLyapunov β γ σ (dampedPPA α γ δ σ) (dampedPPSol α β γ δ σ p₀ t) ≤
      lvLyapunov β γ σ (dampedPPA α γ δ σ) p₀ :=
  lvLyapunov_le_initial_dampedPP hα hβ hγ hδ hσ hp₀
    (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ
      (openFirstQuadrant_subset_closedFirstQuadrant hp₀)) t ht

/-- Every open-quadrant sublevel set of `lvLyapunov β γ σ (dampedPPA α γ δ σ)` is positively
invariant under `dampedPPField α β γ δ σ` when `0 ≤ α` and `0 < β, γ, δ, σ`. -/
theorem isPositivelyInvariant_lvLyapunov_sublevel {α β γ δ σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ) (C : ℝ) :
    ODE.IsPositivelyInvariant (dampedPPField α β γ δ σ)
      {p ∈ openFirstQuadrant | lvLyapunov β γ σ (dampedPPA α γ δ σ) p ≤ C} := by
  intro x hx hx0 t ht
  exact ⟨dampedPP_mem_openFirstQuadrant_along hα hβ.le hδ hx0.1 hx t ht,
    (lvLyapunov_le_initial_dampedPP hα hβ hγ hδ hσ hx0.1 hx t ht).trans hx0.2⟩

end CoexistenceTrapping

/-! ### 2. Global Attraction to the Coexistence Equilibrium (§5) -/

section GlobalAttraction

private lemma lv_sublevel_compact_and_trap {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    let a := dampedPPA α γ δ σ
    let K := {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ lvLyapunov β γ σ a q ≤ lvLyapunov β γ σ a p₀}
    IsCompact K ∧ ∀ t ≥ 0, p t ∈ K := by
  intro a K
  have ha : 0 < a := (dampedPPA_pos_iff hσ).mpr hR
  refine ⟨isCompact_lvLyapunov_sublevel hβ hγ hσ ha (lvLyapunov β γ σ a p₀), fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact mem_openFirstQuadrant_iff.mp
      (dampedPP_mem_openFirstQuadrant_along hα hβ.le hδ hp₀ hp t ht)
  · exact lvLyapunov_le_initial_dampedPP hα hβ hγ hδ hσ hp₀ hp t ht

/-- Under `0 ≤ α`, `0 < β, γ, δ, σ`, and `α * σ < γ * δ`, the $\omega$-limit set of any global
forward solution starting in `openFirstQuadrant` is the singleton `{coexEquilibrium α β γ δ σ}`. -/
theorem omegaLimitSet_eq_singleton_coexEquilibrium {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    ODE.omegaLimitSet p = {coexEquilibrium α β γ δ σ} := by
  set a : ℝ := dampedPPA α γ δ σ
  set K : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | (0 < q.1 ∧ 0 < q.2) ∧ lvLyapunov β γ σ a q ≤ lvLyapunov β γ σ a p₀}
  obtain ⟨hK_comp, hp_K⟩ := lv_sublevel_compact_and_trap hα hβ hγ hδ hσ hR hp₀ hp
  obtain ⟨hΩ_ne, _, hΩ_sub_K⟩ :=
    omegaLimitSet_isCompact_nonempty_of_isCompact_range hK_comp hp_K
  have hp_open : ∀ t ≥ 0, p t ∈ openFirstQuadrant :=
    dampedPP_mem_openFirstQuadrant_along hα hβ.le hδ hp₀ hp
  have hf_cont : ContinuousOn (dampedPPField α β γ δ σ) openFirstQuadrant :=
    (contDiff_dampedPPField α β γ δ σ (n := 1)).continuous.continuousOn
  have hlyap : ∀ q ∈ ODE.omegaLimitSet p ∩ openFirstQuadrant,
      fderiv ℝ (lvLyapunov β γ σ a) q (dampedPPField α β γ δ σ q) = 0 :=
    lyapunov_omegaLimit_subset hf_cont
      (fun q hq ↦ by
        have hq' := mem_openFirstQuadrant_iff.mp hq
        rw [fderiv_lvLyapunov β γ σ a hq'.1 hq'.2]
        exact hasFDerivAt_lvLyapunov β γ σ a hq'.1 hq'.2)
      ((continuousOn_fderiv_lvLyapunov β γ σ a).mono fun _ hq ↦ mem_openFirstQuadrant_iff.mp hq)
      (fun q hq ↦ by
        have hq' := mem_openFirstQuadrant_iff.mp hq
        rw [dampedPPField_apply]; dsimp [a]; rw [dampedPPA_def]
        exact lvLyapunov_fderiv_dampedPP_nonpos hγ.ne' hδ.le hσ hq'.1 hq'.2)
      hp_open (fun _ ht ↦ hp.hasDerivWithinAt ht)
  have hΩ_fst : ∀ q ∈ ODE.omegaLimitSet p, q.1 = σ / γ := fun q hq ↦ by
    have hqK := hΩ_sub_K hq
    have hq_open : q ∈ openFirstQuadrant := mem_openFirstQuadrant_iff.mpr hqK.1
    have hzero := hlyap q ⟨hq, hq_open⟩
    rw [dampedPPField_apply] at hzero
    dsimp [a] at hzero
    rw [dampedPPA_def, lvLyapunov_fderiv_dampedPP hγ.ne' hσ hqK.1.1 hqK.1.2] at hzero
    have hcoef : 0 < γ ^ 2 * δ / (σ * q.1) := by have := hqK.1.1; positivity
    have hsq : (q.1 - σ / γ) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  have hΩ_eq : ∀ q ∈ ODE.omegaLimitSet p, q = coexEquilibrium α β γ δ σ := fun q hq ↦ by
    obtain ⟨z, hz0, hz_mem, hz_deriv⟩ := exists_globalForwardODESol_in_omegaLimitSet_of_isCompact
      hK_comp (contDiff_dampedPPField α β γ δ σ (n := 1)).continuous.continuousOn hp_K
      (fun _ ht ↦ hp.hasDerivWithinAt ht) hq
    have hz_fst_const : ∀ t ≥ 0, (z t).1 = σ / γ := fun t ht ↦ hΩ_fst (z t) (hz_mem t ht).1
    have hd_field : HasDerivWithinAt (fun t ↦ (z t).1)
        (dampedPPField α β γ δ σ q).1 (Ici 0) 0 := by
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        ((hz_deriv 0 le_rfl).hasDerivWithinAt (s := Ici 0))
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', hz0] using hd
    have hd_zero : HasDerivWithinAt (fun t ↦ (z t).1) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (σ / γ)).congr
        (fun t ht ↦ hz_fst_const t ht) (hz_fst_const 0 le_rfl)
    have hfield_fst : (dampedPPField α β γ δ σ q).1 = 0 :=
      (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ hd_field hd_zero
    have hqx : q.1 = σ / γ := hΩ_fst q hq
    rw [dampedPPField_apply] at hfield_fst
    dsimp only at hfield_fst
    rw [hqx] at hfield_fst
    have hqy : q.2 = dampedPPA α γ δ σ / β := by
      rw [dampedPPA_def]
      have hstep : β * (σ / γ) * q.2 = δ - α * (σ / γ) := by linarith
      have hstep2 := congrArg (· * (γ / σ)) hstep
      field_simp [hβ.ne', hγ.ne', hσ.ne'] at hstep2 ⊢
      linarith
    exact Prod.ext hqx (hqy.trans (coexEquilibrium_snd α β γ δ σ).symm) |>.trans
      (Prod.ext (coexEquilibrium_fst α β γ δ σ).symm rfl)
  ext q
  exact ⟨fun hq ↦ mem_singleton_iff.mpr (hΩ_eq q hq), fun hq ↦ by
    obtain ⟨w, hw⟩ := hΩ_ne
    rwa [mem_singleton_iff.mp hq, ← hΩ_eq w hw]⟩

/-- **Global attraction to the coexistence equilibrium (including `α = 0`)**:
when `0 ≤ α`, `0 < β, γ, δ, σ`, `α * σ < γ * δ`, and `p₀ ∈ openFirstQuadrant`, every global
forward ODE solution `p` of `dampedPPField α β γ δ σ` starting at `p₀` converges to
`coexEquilibrium α β γ δ σ` as $t \to \infty$. -/
theorem tendsto_coexEquilibrium_of_nonneg_alpha {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    Tendsto p atTop (𝓝 (coexEquilibrium α β γ δ σ)) := by
  obtain ⟨hK_comp, hp_K⟩ := lv_sublevel_compact_and_trap hα hβ hγ hδ hσ hR hp₀ hp
  have hbdd : Bornology.IsBounded (p '' Ici 0) :=
    hK_comp.isBounded.subset (by rintro _ ⟨t, ht, rfl⟩; exact hp_K t ht)
  have hdist : Tendsto (fun t ↦ Metric.infDist (p t) (ODE.omegaLimitSet p)) atTop (𝓝 0) :=
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd
  rw [omegaLimitSet_eq_singleton_coexEquilibrium hα hβ hγ hδ hσ hR hp₀ hp] at hdist
  simp only [Metric.infDist_singleton] at hdist
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

/-- Specialization of `tendsto_coexEquilibrium_of_nonneg_alpha` to `dampedPPSol α β γ δ σ p₀`. -/
theorem dampedPPSol_tendsto_coexEquilibrium_of_nonneg_alpha {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hp₀ : p₀ ∈ openFirstQuadrant) :
    Tendsto (dampedPPSol α β γ δ σ p₀) atTop (𝓝 (coexEquilibrium α β γ δ σ)) :=
  tendsto_coexEquilibrium_of_nonneg_alpha hα hβ hγ hδ hσ hR hp₀
    (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ
      (openFirstQuadrant_subset_closedFirstQuadrant hp₀))

/-- **Global attraction to the coexistence equilibrium**:
when `α, β, γ, δ, σ > 0` and `α * σ < γ * δ`, every global forward trajectory starting in
`openFirstQuadrant` converges to `coexEquilibrium α β γ δ σ` as $t \to \infty$. -/
theorem dampedPP_globalAttraction {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    Tendsto p atTop (𝓝 (coexEquilibrium α β γ δ σ)) :=
  tendsto_coexEquilibrium_of_nonneg_alpha hα.le hβ hγ hδ hσ hR hp₀ hp

/-- **Global asymptotic stability of the coexistence equilibrium in `openFirstQuadrant`**:
for `0 ≤ α`, `0 < β, γ, δ, σ`, and `α * σ < γ * δ`, `coexEquilibrium α β γ δ σ` lies in
`openFirstQuadrant`, is Lyapunov stable, and attracts every global forward trajectory starting in
`openFirstQuadrant`. -/
theorem dampedPP_isGloballyAsymptoticallyStableIn {α β γ δ σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hR : α * σ < γ * δ) :
    ODE.IsGloballyAsymptoticallyStableIn (dampedPPField α β γ δ σ) openFirstQuadrant
      (coexEquilibrium α β γ δ σ) :=
  ⟨(coexEquilibrium_mem_openFirstQuadrant_iff hβ hγ hσ).mpr hR,
    (isLocallyAsymptoticallyStable_coexEquilibrium hβ hγ hδ hσ hR).isLyapunovStable,
    fun _ hp hx0 ↦ tendsto_coexEquilibrium_of_nonneg_alpha hα hβ hγ hδ hσ hR hx0 hp⟩

end GlobalAttraction

/-! ### 3. Bifurcation to Predator Extinction (§6) -/

section ExtinctionBifurcation

/-- The right-open upper half-quadrant $\{(x, y) \in \mathbb{R}^2 \mid x > 0,\; y \ge 0\}$,
serving as the domain of attraction of `(δ / α, 0)` when `γ * δ < α * σ`. -/
def posXNonnegY : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 ≤ p.2}

/-- Defining equality for `posXNonnegY`. -/
theorem posXNonnegY_def : posXNonnegY = {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} := rfl

/-- Membership characterization for `posXNonnegY`. -/
@[simp, grind =]
theorem mem_posXNonnegY_iff {p : ℝ × ℝ} : p ∈ posXNonnegY ↔ 0 < p.1 ∧ 0 ≤ p.2 := Iff.rfl

/-- `openFirstQuadrant` is a subset of `posXNonnegY`. -/
theorem openFirstQuadrant_subset_posXNonnegY : openFirstQuadrant ⊆ posXNonnegY := fun _ hp ↦
  let h := mem_openFirstQuadrant_iff.mp hp
  mem_posXNonnegY_iff.mpr ⟨h.1, h.2.le⟩

/-- `posXNonnegY` is a subset of `closedFirstQuadrant`. -/
theorem posXNonnegY_subset_closedFirstQuadrant : posXNonnegY ⊆ closedFirstQuadrant := fun _ hp ↦
  let h := mem_posXNonnegY_iff.mp hp
  mem_closedFirstQuadrant_iff.mpr ⟨h.1.le, h.2⟩

/-- For `α > 0` and `δ > 0`, `extinctEquilibrium α δ = (δ / α, 0)` lies in `posXNonnegY`. -/
theorem extinctEquilibrium_mem_posXNonnegY {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    extinctEquilibrium α δ ∈ posXNonnegY :=
  mem_posXNonnegY_iff.mpr ⟨by simp [extinctEquilibrium_fst, div_pos hδ hα],
    by simp [extinctEquilibrium_snd]⟩

/-- Forward invariance of `posXNonnegY` along solutions of `dampedPPField α β γ δ σ` on `[0, ∞)`
when `0 ≤ α`, `0 ≤ β`, and `0 < δ`. -/
theorem mem_posXNonnegY_of_hasDerivWithinAt_Ici {α β γ δ σ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) {p : ℝ → ℝ × ℝ} (hp₀ : p 0 ∈ posXNonnegY)
    (hp : ∀ t ∈ Ici 0, HasDerivWithinAt p (dampedPPField α β γ δ σ (p t)) (Ici 0) t) :
    ∀ t ≥ 0, p t ∈ posXNonnegY := fun t ht ↦ by
  have hquad : ∀ s ≥ 0, p s ∈ closedFirstQuadrant :=
    mem_closedFirstQuadrant_of_hasDerivWithinAt_Ici hα hβ hδ.le
      (posXNonnegY_subset_closedFirstQuadrant hp₀) hp
  have hy_nn : ∀ s ≥ 0, 0 ≤ (p s).2 := fun s hs ↦ (mem_closedFirstQuadrant_iff.mp (hquad s hs)).2
  have hw_deriv : ∀ s ∈ Ico (0 : ℝ) (t + 1),
      HasDerivWithinAt (fun u ↦ -(p u).1)
        (-(dampedPPField α β γ δ σ (p s)).1) (Ico 0 (t + 1)) s := fun s hs ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hp s hs.1)).neg).mono Ico_subset_Ici_self
  have hw_lt : -(p t).1 < 0 := ODE.lt_of_hasDerivWithinAt_neg_of_ge hw_deriv
    (neg_lt_zero.mpr (mem_posXNonnegY_iff.mp hp₀).1) (fun s hs hge ↦ by
      rw [dampedPPField_apply]; dsimp only
      have hxs : 0 ≤ -(p s).1 := by linarith
      have h1 : 0 ≤ α * (-(p s).1) := mul_nonneg hα hxs
      have h2 : 0 ≤ β * (-(p s).1) * (p s).2 :=
        mul_nonneg (mul_nonneg hβ hxs) (hy_nn s hs.1)
      linarith) t ⟨ht, by linarith⟩
  exact mem_posXNonnegY_iff.mpr ⟨by linarith, hy_nn t ht⟩

/-- `posXNonnegY` is positively invariant under `dampedPPField α β γ δ σ` when `0 ≤ α`, `0 ≤ β`,
and `0 < δ`. -/
theorem isPositivelyInvariant_posXNonnegY {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 < δ) (γ σ : ℝ) :
    ODE.IsPositivelyInvariant (dampedPPField α β γ δ σ) posXNonnegY :=
  fun _ hp hp0 _ ht ↦ mem_posXNonnegY_of_hasDerivWithinAt_Ici hα hβ hδ hp0 hp.2.2 _ ht

/-- Forward invariance of `posXNonnegY` along `dampedPPSol α β γ δ σ p₀`. -/
theorem dampedPPSol_mem_posXNonnegY {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hp₀ : p₀ ∈ posXNonnegY) {t : ℝ} (ht : 0 ≤ t) :
    dampedPPSol α β γ δ σ p₀ t ∈ posXNonnegY :=
  mem_posXNonnegY_of_hasDerivWithinAt_Ici hα hβ.le hδ (by simpa using hp₀)
    (dampedPPSol_isGlobalForwardODESol hα hβ hγ hδ hσ
      (posXNonnegY_subset_closedFirstQuadrant hp₀)).2.2 t ht

/-- Continuity of `fderiv ℝ (extinctLyapunov β γ b)` on the right half-plane `{p | 0 < p.1}`. -/
theorem continuousOn_fderiv_extinctLyapunov (β γ b : ℝ) :
    ContinuousOn (fderiv ℝ (extinctLyapunov β γ b)) {p : ℝ × ℝ | 0 < p.1} := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (γ - b / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        β • ContinuousLinearMap.snd ℝ ℝ ℝ)
      {p : ℝ × ℝ | 0 < p.1} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ γ - b / p.1) {p : ℝ × ℝ | 0 < p.1} :=
      continuousOn_const.sub
        (continuousOn_const.div continuous_fst.continuousOn fun _ hp ↦ ne_of_gt hp)
    exact (h1.smul continuousOn_const).add continuousOn_const
  exact hcont.congr fun _ hp ↦ fderiv_extinctLyapunov β γ b hp

/-- Along any global forward trajectory `p` of `dampedPPField α β γ δ σ` starting in
`posXNonnegY` with `0 < α`, `0 ≤ β, γ`, `0 < δ`, and `γ * δ ≤ α * σ`, the extinction
Lyapunov function `extinctLyapunov β γ (δ / α * γ)` is antitone on `[0, ∞)`. -/
theorem extinctLyapunov_antitoneOn_dampedPP {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ posXNonnegY)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    AntitoneOn (extinctLyapunov β γ (δ / α * γ) ∘ p) (Set.Ici 0) := by
  have hp_mem : ∀ t ≥ 0, p t ∈ posXNonnegY :=
    mem_posXNonnegY_of_hasDerivWithinAt_Ici hα.le hβ hδ (hp.apply_zero.symm ▸ hp₀) hp.2.2
  have hd : ∀ t ≥ 0, HasDerivWithinAt (extinctLyapunov β γ (δ / α * γ) ∘ p)
      (fderiv ℝ (extinctLyapunov β γ (δ / α * γ)) (p t) (dampedPPField α β γ δ σ (p t)))
      (Ici 0) t := fun t ht ↦ by
    have hpt := mem_posXNonnegY_iff.mp (hp_mem t ht)
    have hf := (hasFDerivAt_extinctLyapunov β γ (δ / α * γ) hpt.1).comp_hasDerivWithinAt
      t (hp.hasDerivWithinAt ht)
    rwa [← fderiv_extinctLyapunov β γ (δ / α * γ) hpt.1] at hf
  have hcont : ContinuousOn (extinctLyapunov β γ (δ / α * γ) ∘ p) (Ici 0) := fun t ht ↦
    (hd t ht).continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have hpt := mem_posXNonnegY_iff.mp (hp_mem t (interior_subset ht))
  rw [dampedPPField_apply]
  exact extinctLyapunov_fderiv_dampedPP_nonpos hα hβ hγ hsub hpt.1 hpt.2

/-- Along any global forward solution `p` of `dampedPPField α β γ δ σ` starting in `posXNonnegY`
with `0 < α`, `0 ≤ β, γ`, `0 < δ`, and `γ * δ ≤ α * σ`, `extinctLyapunov β γ (δ / α * γ)`
never exceeds its initial value at `p₀`. -/
theorem extinctLyapunov_le_initial_dampedPP {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ posXNonnegY)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    ∀ t ≥ 0,
      extinctLyapunov β γ (δ / α * γ) (p t) ≤ extinctLyapunov β γ (δ / α * γ) p₀ :=
  fun t ht ↦ by
    have hle := extinctLyapunov_antitoneOn_dampedPP hα hβ hγ hδ hsub hp₀ hp le_rfl ht ht
    simpa only [Function.comp_apply, hp.apply_zero] using hle

/-- Every `posXNonnegY` sublevel set of `extinctLyapunov β γ (δ / α * γ)` is positively invariant
under `dampedPPField α β γ δ σ` when `0 < α`, `0 ≤ β, γ`, `0 < δ`, and `γ * δ ≤ α * σ`. -/
theorem isPositivelyInvariant_extinctLyapunov_sublevel {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hsub : γ * δ ≤ α * σ) (C : ℝ) :
    ODE.IsPositivelyInvariant (dampedPPField α β γ δ σ)
      {p ∈ posXNonnegY | extinctLyapunov β γ (δ / α * γ) p ≤ C} := by
  intro x hx hx0 t ht
  exact ⟨isPositivelyInvariant_posXNonnegY hα.le hβ hδ γ σ x hx hx0.1 t ht,
    (extinctLyapunov_le_initial_dampedPP hα hβ hγ hδ hsub hx0.1 hx t ht).trans hx0.2⟩

private lemma extinct_sublevel_compact_and_trap {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ posXNonnegY)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    let b := δ / α * γ
    let K := {q : ℝ × ℝ | (0 < q.1 ∧ 0 ≤ q.2) ∧ extinctLyapunov β γ b q ≤ extinctLyapunov β γ b p₀}
    IsCompact K ∧ ∀ t ≥ 0, p t ∈ K := by
  intro b K
  have hb : 0 < b := mul_pos (div_pos hδ hα) hγ
  refine ⟨isCompact_extinctLyapunov_sublevel hβ hγ hb (extinctLyapunov β γ b p₀),
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact mem_posXNonnegY_iff.mp
      (mem_posXNonnegY_of_hasDerivWithinAt_Ici hα.le hβ.le hδ
        (hp.apply_zero.symm ▸ hp₀) hp.2.2 t ht)
  · exact extinctLyapunov_le_initial_dampedPP hα hβ.le hγ.le hδ hsub hp₀ hp t ht

/-- Under `0 < α, β, γ, δ` and `γ * δ ≤ α * σ` (including the critical threshold
`γ * δ = α * σ`), the $\omega$-limit set of any global forward trajectory starting in
`posXNonnegY` is the singleton `{extinctEquilibrium α δ}`. -/
theorem omegaLimitSet_eq_singleton_extinctEquilibrium {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ posXNonnegY)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    ODE.omegaLimitSet p = {extinctEquilibrium α δ} := by
  set b : ℝ := δ / α * γ
  set K : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | (0 < q.1 ∧ 0 ≤ q.2) ∧ extinctLyapunov β γ b q ≤ extinctLyapunov β γ b p₀}
  obtain ⟨hK_comp, hp_K⟩ := extinct_sublevel_compact_and_trap hα hβ hγ hδ hsub hp₀ hp
  obtain ⟨hΩ_ne, _, hΩ_sub_K⟩ :=
    omegaLimitSet_isCompact_nonempty_of_isCompact_range hK_comp hp_K
  have hp_mem : ∀ t ≥ 0, p t ∈ posXNonnegY :=
    mem_posXNonnegY_of_hasDerivWithinAt_Ici hα.le hβ.le hδ (hp.apply_zero.symm ▸ hp₀) hp.2.2
  have hf_cont : ContinuousOn (dampedPPField α β γ δ σ) posXNonnegY :=
    (contDiff_dampedPPField α β γ δ σ (n := 1)).continuous.continuousOn
  have hlyap : ∀ q ∈ ODE.omegaLimitSet p ∩ posXNonnegY,
      fderiv ℝ (extinctLyapunov β γ b) q (dampedPPField α β γ δ σ q) = 0 :=
    lyapunov_omegaLimit_subset hf_cont
      (fun q hq ↦ by
        have hq' := mem_posXNonnegY_iff.mp hq
        rw [fderiv_extinctLyapunov β γ b hq'.1]
        exact hasFDerivAt_extinctLyapunov β γ b hq'.1)
      ((continuousOn_fderiv_extinctLyapunov β γ b).mono fun _ hq ↦
        (mem_posXNonnegY_iff.mp hq).1)
      (fun q hq ↦ by
        have hq' := mem_posXNonnegY_iff.mp hq
        rw [dampedPPField_apply]
        exact extinctLyapunov_fderiv_dampedPP_nonpos hα hβ.le hγ.le hsub hq'.1 hq'.2)
      hp_mem (fun _ ht ↦ hp.hasDerivWithinAt ht)
  have hΩ_fst : ∀ q ∈ ODE.omegaLimitSet p, q.1 = δ / α := fun q hq ↦ by
    have hqK := hΩ_sub_K hq
    have hq_mem : q ∈ posXNonnegY := mem_posXNonnegY_iff.mpr hqK.1
    have hzero := hlyap q ⟨hq, hq_mem⟩
    rw [dampedPPField_apply, extinctLyapunov_fderiv_dampedPP hα.ne' hqK.1.1] at hzero
    have h1 : 0 ≤ (α * γ / q.1) * (q.1 - δ / α) ^ 2 := by have := hqK.1.1; positivity
    have h2 : 0 ≤ σ - δ * γ / α := by rw [sub_nonneg, div_le_iff₀ hα]; linarith
    have h3 : 0 ≤ β * (σ - δ * γ / α) * q.2 := by have := hqK.1.2; positivity
    have hterm : (α * γ / q.1) * (q.1 - δ / α) ^ 2 = 0 := by linarith
    have hcoef : 0 < α * γ / q.1 := by have := hqK.1.1; positivity
    have hsq : (q.1 - δ / α) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  have hΩ_eq : ∀ q ∈ ODE.omegaLimitSet p, q = extinctEquilibrium α δ := fun q hq ↦ by
    obtain ⟨z, hz0, hz_mem, hz_deriv⟩ := exists_globalForwardODESol_in_omegaLimitSet_of_isCompact
      hK_comp (contDiff_dampedPPField α β γ δ σ (n := 1)).continuous.continuousOn hp_K
      (fun _ ht ↦ hp.hasDerivWithinAt ht) hq
    have hz_fst_const : ∀ t ≥ 0, (z t).1 = δ / α := fun t ht ↦ hΩ_fst (z t) (hz_mem t ht).1
    have hd_field : HasDerivWithinAt (fun t ↦ (z t).1)
        (dampedPPField α β γ δ σ q).1 (Ici 0) 0 := by
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
        ((hz_deriv 0 le_rfl).hasDerivWithinAt (s := Ici 0))
      simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', hz0] using hd
    have hd_zero : HasDerivWithinAt (fun t ↦ (z t).1) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (δ / α)).congr
        (fun t ht ↦ hz_fst_const t ht) (hz_fst_const 0 le_rfl)
    have hfield_fst : (dampedPPField α β γ δ σ q).1 = 0 :=
      (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ hd_field hd_zero
    have hqx : q.1 = δ / α := hΩ_fst q hq
    have hright : dampedPPField α β γ δ σ q =
        (-(β * δ / α) * q.2, (γ * δ / α - σ) * q.2) := by
      rw [show q = (δ / α, q.2) from Prod.ext hqx rfl]
      exact dampedPPField_rightEdge hα.ne' β γ δ σ q.2
    have hqy_prod : -(β * δ / α) * q.2 = 0 := by
      simpa only [hright] using hfield_fst
    have hcoef_ne : -(β * δ / α) ≠ 0 := neg_ne_zero.mpr (div_pos (mul_pos hβ hδ) hα).ne'
    have hqy : q.2 = 0 := (mul_eq_zero.mp hqy_prod).resolve_left hcoef_ne
    exact Prod.ext (hqx.trans (extinctEquilibrium_fst α δ).symm)
      (hqy.trans (extinctEquilibrium_snd α δ).symm)
  ext q
  exact ⟨fun hq ↦ mem_singleton_iff.mpr (hΩ_eq q hq), fun hq ↦ by
    obtain ⟨w, hw⟩ := hΩ_ne
    rwa [mem_singleton_iff.mp hq, ← hΩ_eq w hw]⟩

/-- **Predator extinction on `posXNonnegY` (including critical `γ * δ = α * σ`)**:
for `0 < α, β, γ, δ`, `γ * δ ≤ α * σ`, and `p₀ ∈ posXNonnegY`, every global forward trajectory
`p` of `dampedPPField α β γ δ σ` starting at `p₀` converges to `extinctEquilibrium α δ = (δ / α, 0)`
as $t \to \infty$. -/
theorem dampedPP_extinction_tendsto_of_mem_posXNonnegY {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ posXNonnegY)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    Tendsto p atTop (𝓝 (extinctEquilibrium α δ)) := by
  obtain ⟨hK_comp, hp_K⟩ := extinct_sublevel_compact_and_trap hα hβ hγ hδ hsub hp₀ hp
  have hbdd : Bornology.IsBounded (p '' Ici 0) :=
    hK_comp.isBounded.subset (by rintro _ ⟨t, ht, rfl⟩; exact hp_K t ht)
  have hdist : Tendsto (fun t ↦ Metric.infDist (p t) (ODE.omegaLimitSet p)) atTop (𝓝 0) :=
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd
  rw [omegaLimitSet_eq_singleton_extinctEquilibrium hα hβ hγ hδ hsub hp₀ hp] at hdist
  simp only [Metric.infDist_singleton] at hdist
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

/-- **Predator extinction on `openFirstQuadrant` (including critical `γ * δ = α * σ`)**:
specialization of `dampedPP_extinction_tendsto_of_mem_posXNonnegY` to `p₀ ∈ openFirstQuadrant`. -/
theorem dampedPP_extinction_tendsto {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ openFirstQuadrant)
    (hp : ODE.IsGlobalForwardODESol (dampedPPField α β γ δ σ) univ p₀ p) :
    Tendsto p atTop (𝓝 (extinctEquilibrium α δ)) :=
  dampedPP_extinction_tendsto_of_mem_posXNonnegY hα hβ hγ hδ hsub
    (openFirstQuadrant_subset_posXNonnegY hp₀) hp

/-- Specialization of `dampedPP_extinction_tendsto_of_mem_posXNonnegY` to
`dampedPPSol α β γ δ σ p₀`. -/
theorem dampedPPSol_extinction_tendsto_of_mem_posXNonnegY {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ posXNonnegY) :
    Tendsto (dampedPPSol α β γ δ σ p₀) atTop (𝓝 (extinctEquilibrium α δ)) :=
  dampedPP_extinction_tendsto_of_mem_posXNonnegY hα hβ hγ hδ hsub hp₀
    (dampedPPSol_isGlobalForwardODESol hα.le hβ hγ hδ hσ
      (posXNonnegY_subset_closedFirstQuadrant hp₀))

/-- Specialization of `dampedPP_extinction_tendsto` to `dampedPPSol α β γ δ σ p₀` on
`openFirstQuadrant`. -/
theorem dampedPPSol_extinction_tendsto {α β γ δ σ : ℝ} {p₀ : ℝ × ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    (hsub : γ * δ ≤ α * σ) (hp₀ : p₀ ∈ openFirstQuadrant) :
    Tendsto (dampedPPSol α β γ δ σ p₀) atTop (𝓝 (extinctEquilibrium α δ)) :=
  dampedPP_extinction_tendsto hα hβ hγ hδ hsub hp₀
    (dampedPPSol_isGlobalForwardODESol hα.le hβ hγ hδ hσ
      (openFirstQuadrant_subset_closedFirstQuadrant hp₀))

/-- **Global asymptotic stability of the predator-extinction equilibrium in `posXNonnegY`**:
for `0 < α, β, γ, δ` and `γ * δ < α * σ`, `extinctEquilibrium α δ = (δ / α, 0)` lies in
`posXNonnegY`, is Lyapunov stable, and attracts every global forward trajectory starting in
`posXNonnegY`. -/
theorem dampedPP_extinction_isGloballyAsymptoticallyStableIn {α β γ δ σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hR : γ * δ < α * σ) :
    ODE.IsGloballyAsymptoticallyStableIn (dampedPPField α β γ δ σ) posXNonnegY
      (extinctEquilibrium α δ) :=
  ⟨extinctEquilibrium_mem_posXNonnegY hα hδ,
    (isLocallyAsymptoticallyStable_extinctEquilibrium hα hR).isLyapunovStable,
    fun _ hp hx0 ↦ dampedPP_extinction_tendsto_of_mem_posXNonnegY hα hβ hγ hδ hR.le hx0 hp⟩

end ExtinctionBifurcation

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- **Coexistence global-attraction witness** (`α = 1, β = 2, γ = 2, δ = 2, σ = 1`, $R = 4 > 1$,
`p₀ = (1, 1)`): global asymptotic stability of `(1 / 2, 3 / 2)` in `openFirstQuadrant`,
sublevel positive invariance, monotonicity of `lvLyapunov`, and convergence of `dampedPPSol`
from `(1, 1)` to `(1 / 2, 3 / 2)`. -/
theorem witness_globalAttraction_coexistence :
    coexEquilibrium (1 : ℝ) 2 2 2 1 = (1 / 2, 3 / 2) ∧
    ODE.IsGloballyAsymptoticallyStableIn (dampedPPField (1 : ℝ) 2 2 2 1) openFirstQuadrant
      (1 / 2, 3 / 2) ∧
    ODE.IsPositivelyInvariant (dampedPPField (1 : ℝ) 2 2 2 1)
      {p ∈ openFirstQuadrant | lvLyapunov 2 2 1 (dampedPPA 1 2 2 1) p ≤ 4} ∧
    AntitoneOn (lvLyapunov 2 2 1 (dampedPPA 1 2 2 1) ∘ dampedPPSol 1 2 2 2 1 (1, 1))
      (Set.Ici 0) ∧
    Tendsto (dampedPPSol (1 : ℝ) 2 2 2 1 (1, 1)) atTop (𝓝 (1 / 2, 3 / 2)) := by
  have hcoex : coexEquilibrium (1 : ℝ) 2 2 2 1 = (1 / 2, 3 / 2) := by
    rw [coexEquilibrium_def, dampedPPA_def]; ext <;> norm_num
  have hR : (1 : ℝ) * 1 < 2 * 2 := by norm_num
  have hp₀ : ((1 : ℝ), (1 : ℝ)) ∈ openFirstQuadrant :=
    mem_openFirstQuadrant_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsol := dampedPPSol_isGlobalForwardODESol (α := 1) (β := 2) (γ := 2) (δ := 2) (σ := 1)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (openFirstQuadrant_subset_closedFirstQuadrant hp₀)
  refine ⟨hcoex, ?_,
    isPositivelyInvariant_lvLyapunov_sublevel zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 4,
    lvLyapunov_antitoneOn_dampedPP zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hp₀ hsol, ?_⟩
  · rw [← hcoex]
    exact dampedPP_isGloballyAsymptoticallyStableIn zero_le_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR
  · rw [← hcoex]
    exact dampedPP_globalAttraction one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hR hp₀ hsol

/-- **Zero-damping global-attraction witness** (`α = 0, β = 1, γ = 1, δ = 1, σ = 1`,
`p₀ = (1 / 2, 2)`): global asymptotic stability of `(1, 1)` in `openFirstQuadrant`,
monotonicity of `lvLyapunov`, and convergence of `dampedPPSol` from `(1 / 2, 2)` to `(1, 1)`. -/
theorem witness_globalAttraction_alpha_zero :
    coexEquilibrium (0 : ℝ) 1 1 1 1 = (1, 1) ∧
    ODE.IsGloballyAsymptoticallyStableIn (dampedPPField (0 : ℝ) 1 1 1 1) openFirstQuadrant
      (1, 1) ∧
    AntitoneOn (lvLyapunov 1 1 1 (dampedPPA 0 1 1 1) ∘ dampedPPSol 0 1 1 1 1 (1 / 2, 2))
      (Set.Ici 0) ∧
    Tendsto (dampedPPSol (0 : ℝ) 1 1 1 1 (1 / 2, 2)) atTop (𝓝 (1, 1)) := by
  have hcoex : coexEquilibrium (0 : ℝ) 1 1 1 1 = (1, 1) := by
    rw [coexEquilibrium_def, dampedPPA_def]; ext <;> norm_num
  have hR : (0 : ℝ) * 1 < 1 * 1 := by norm_num
  have hp₀ : ((1 / 2 : ℝ), (2 : ℝ)) ∈ openFirstQuadrant :=
    mem_openFirstQuadrant_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsol := dampedPPSol_isGlobalForwardODESol (α := 0) (β := 1) (γ := 1) (δ := 1) (σ := 1)
    le_rfl one_pos one_pos one_pos one_pos (openFirstQuadrant_subset_closedFirstQuadrant hp₀)
  refine ⟨hcoex, ?_,
    lvLyapunov_antitoneOn_dampedPP le_rfl one_pos one_pos one_pos one_pos hp₀ hsol, ?_⟩
  · rw [← hcoex]
    exact dampedPP_isGloballyAsymptoticallyStableIn le_rfl one_pos one_pos one_pos one_pos hR
  · rw [← hcoex]
    exact dampedPPSol_tendsto_coexEquilibrium_of_nonneg_alpha le_rfl one_pos one_pos one_pos
      one_pos hR hp₀

/-- **Subcritical extinction witness** (`α = 2, β = 1, γ = 1, δ = 1, σ = 1`, $R = 1 / 2 < 1$,
`p₀ = (1 / 4, 1)`): positive invariance of `posXNonnegY`, global asymptotic stability of
`(1 / 2, 0)` in `posXNonnegY`, monotonicity of `extinctLyapunov`, and convergence of `dampedPPSol`
from `(1 / 4, 1)` to `(1 / 2, 0)`. -/
theorem witness_extinction_subcritical :
    extinctEquilibrium (2 : ℝ) 1 = (1 / 2, 0) ∧
    ODE.IsPositivelyInvariant (dampedPPField (2 : ℝ) 1 1 1 1) posXNonnegY ∧
    ODE.IsGloballyAsymptoticallyStableIn (dampedPPField (2 : ℝ) 1 1 1 1) posXNonnegY
      (1 / 2, 0) ∧
    AntitoneOn (extinctLyapunov 1 1 (1 / 2 * 1) ∘ dampedPPSol 2 1 1 1 1 (1 / 4, 1))
      (Set.Ici 0) ∧
    Tendsto (dampedPPSol (2 : ℝ) 1 1 1 1 (1 / 4, 1)) atTop (𝓝 (1 / 2, 0)) := by
  have hext : extinctEquilibrium (2 : ℝ) 1 = (1 / 2, 0) := by
    rw [extinctEquilibrium_def]
  have hR : (1 : ℝ) * 1 < 2 * 1 := by norm_num
  have hp₀ : ((1 / 4 : ℝ), (1 : ℝ)) ∈ openFirstQuadrant :=
    mem_openFirstQuadrant_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsol := dampedPPSol_isGlobalForwardODESol (α := 2) (β := 1) (γ := 1) (δ := 1) (σ := 1)
    (by norm_num) one_pos one_pos one_pos one_pos
    (openFirstQuadrant_subset_closedFirstQuadrant hp₀)
  refine ⟨hext, isPositivelyInvariant_posXNonnegY (by norm_num) zero_le_one one_pos 1 1, ?_,
    extinctLyapunov_antitoneOn_dampedPP (by norm_num) zero_le_one zero_le_one one_pos
      hR.le (openFirstQuadrant_subset_posXNonnegY hp₀) hsol, ?_⟩
  · rw [← hext]
    exact dampedPP_extinction_isGloballyAsymptoticallyStableIn (by norm_num) one_pos one_pos
      one_pos hR
  · rw [← hext]
    exact dampedPPSol_extinction_tendsto (by norm_num) one_pos one_pos one_pos one_pos hR.le hp₀

/-- **Critical-threshold extinction witness** (`α = 1, β = 1, γ = 1, δ = 1, σ = 1`, $R = 1$,
`p₀ = (2, 3)`): at the bifurcation threshold `γ * δ = α * σ`, the coexistence and extinction
equilibria coalesce at `(1, 0)`, `extinctLyapunov` is antitone along `dampedPPSol 1 1 1 1 1 (2, 3)`,
and the trajectory converges to `(1, 0)`. -/
theorem witness_extinction_critical :
    extinctEquilibrium (1 : ℝ) 1 = (1, 0) ∧
    coexEquilibrium (1 : ℝ) 1 1 1 1 = (1, 0) ∧
    AntitoneOn (extinctLyapunov 1 1 (1 / 1 * 1) ∘ dampedPPSol 1 1 1 1 1 (2, 3)) (Set.Ici 0) ∧
    Tendsto (dampedPPSol (1 : ℝ) 1 1 1 1 (2, 3)) atTop (𝓝 (1, 0)) := by
  have hext : extinctEquilibrium (1 : ℝ) 1 = (1, 0) := by
    rw [extinctEquilibrium_def]; ext <;> norm_num
  have hcoex : coexEquilibrium (1 : ℝ) 1 1 1 1 = (1, 0) := by
    rw [coexEquilibrium_def, dampedPPA_def]; ext <;> norm_num
  have hsub : (1 : ℝ) * 1 ≤ 1 * 1 := le_rfl
  have hp₀ : ((2 : ℝ), (3 : ℝ)) ∈ openFirstQuadrant :=
    mem_openFirstQuadrant_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsol := dampedPPSol_isGlobalForwardODESol (α := 1) (β := 1) (γ := 1) (δ := 1) (σ := 1)
    zero_le_one one_pos one_pos one_pos one_pos
    (openFirstQuadrant_subset_closedFirstQuadrant hp₀)
  refine ⟨hext, hcoex,
    extinctLyapunov_antitoneOn_dampedPP one_pos zero_le_one zero_le_one one_pos hsub
      (openFirstQuadrant_subset_posXNonnegY hp₀) hsol, ?_⟩
  rw [← hext]
  exact dampedPPSol_extinction_tendsto one_pos one_pos one_pos one_pos one_pos hsub hp₀

end Witnesses

end Papers.arxiv_2206_09561

end
