module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PiecewiseGluing
public import Papers.arxiv_2208_13306.LinearizedSaddle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Periodic Switched Saddle Loop Engine and Four-Configuration Classification

Periodic two-phase switched linear saddle trajectories, the anti-aligned two-saddle periodic loop
theorem via exact Cayley/Poincaré fixed-point inversion, and the exhaustive four-case configuration
classification of distinct saddle pairs (left-right, up-down, shared-manifold, and mixed), proved
under standard Lean axioms.

## Main declarations

* **Switched periodic loops**: `IsPeriodicSwitchedLinearLoop`, `switchedLoopCurve`,
  `isPeriodicSwitchedLinearLoop_switchedLoopCurve`,
  `exists_isPeriodicSwitchedLinearLoop_of_antiAligned`.
* **Configuration partition**: `IsLeftRightConfig`, `IsUpDownConfig`, `IsSharedManifoldConfig`,
  `IsMixedConfig`, `saddleConfig_exhaustive_partition`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306` / `arXiv:2208.13306v2`):
  Section 6 (`main.tex:716-736, 767-772, 799-809`): switched linear periodic trapping framework and
  exhaustive configuration inequalities Eq. (23)–Eq. (24), Eq. (27)–Eq. (28).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Matrix Metric Set Topology

/-! ### 3. Switched Periodic Loop and Reusable Two-Saddle Periodic Loop Engine -/

/-- A non-constant continuous `(τ₁ + τ₂)`-periodic switched trajectory `γ : ℝ → ℝ × ℝ` remaining
in `R` and following `linearSaddleVec E₁ α₁ β₁` for duration `τ₁ > 0` then
`linearSaddleVec E₂ α₂ β₂` for duration `τ₂ > 0` on every period. -/
def IsPeriodicSwitchedLinearLoop (E₁ : ℝ × ℝ) (α₁ β₁ : ℝ) (E₂ : ℝ × ℝ) (α₂ β₂ : ℝ)
    (R : Set (ℝ × ℝ)) (τ₁ τ₂ : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  0 < τ₁ ∧ 0 < τ₂ ∧ Continuous γ ∧ Function.Periodic γ (τ₁ + τ₂) ∧
    (∃ t₁ t₂, γ t₁ ≠ γ t₂) ∧ (∀ t, γ t ∈ R) ∧
    ∀ k : ℤ,
      (∀ t ∈ Ioo ((k : ℝ) * (τ₁ + τ₂)) ((k : ℝ) * (τ₁ + τ₂) + τ₁),
        HasDerivAt γ (linearSaddleVec E₁ α₁ β₁ (γ t)) t) ∧
      (∀ t ∈ Ioo ((k : ℝ) * (τ₁ + τ₂) + τ₁) (((k : ℝ) + 1) * (τ₁ + τ₂)),
        HasDerivAt γ (linearSaddleVec E₂ α₂ β₂ (γ t)) t)

theorem isPeriodicSwitchedLinearLoop_def (E₁ : ℝ × ℝ) (α₁ β₁ : ℝ) (E₂ : ℝ × ℝ) (α₂ β₂ : ℝ)
    (R : Set (ℝ × ℝ)) (τ₁ τ₂ : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ =
      (0 < τ₁ ∧ 0 < τ₂ ∧ Continuous γ ∧ Function.Periodic γ (τ₁ + τ₂) ∧
        (∃ t₁ t₂, γ t₁ ≠ γ t₂) ∧ (∀ t, γ t ∈ R) ∧
        ∀ k : ℤ,
          (∀ t ∈ Ioo ((k : ℝ) * (τ₁ + τ₂)) ((k : ℝ) * (τ₁ + τ₂) + τ₁),
            HasDerivAt γ (linearSaddleVec E₁ α₁ β₁ (γ t)) t) ∧
          (∀ t ∈ Ioo ((k : ℝ) * (τ₁ + τ₂) + τ₁) (((k : ℝ) + 1) * (τ₁ + τ₂)),
            HasDerivAt γ (linearSaddleVec E₂ α₂ β₂ (γ t)) t)) := by rfl

@[grind =] theorem isPeriodicSwitchedLinearLoop_iff {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ}
    {α₂ β₂ : ℝ} {R : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ ↔
      0 < τ₁ ∧ 0 < τ₂ ∧ Continuous γ ∧ Function.Periodic γ (τ₁ + τ₂) ∧
        (∃ t₁ t₂, γ t₁ ≠ γ t₂) ∧ (∀ t, γ t ∈ R) ∧
        ∀ k : ℤ,
          (∀ t ∈ Ioo ((k : ℝ) * (τ₁ + τ₂)) ((k : ℝ) * (τ₁ + τ₂) + τ₁),
            HasDerivAt γ (linearSaddleVec E₁ α₁ β₁ (γ t)) t) ∧
          (∀ t ∈ Ioo ((k : ℝ) * (τ₁ + τ₂) + τ₁) (((k : ℝ) + 1) * (τ₁ + τ₂)),
            HasDerivAt γ (linearSaddleVec E₂ α₂ β₂ (γ t)) t) := by rfl

theorem IsPeriodicSwitchedLinearLoop.mono {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {R R' : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ γ) (hsub : R ⊆ R') :
    IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R' τ₁ τ₂ γ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun t ↦ hsub (h.2.2.2.2.2.1 t), h.2.2.2.2.2.2⟩

/-- Time-shifting by `τ₂` swaps the order of the two saddle regimes in
`IsPeriodicSwitchedLinearLoop`. -/
theorem IsPeriodicSwitchedLinearLoop.symm {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {R : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPeriodicSwitchedLinearLoop E₂ α₂ β₂ E₁ α₁ β₁ R τ₂ τ₁ γ) :
    IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂ (fun t ↦ γ (t + τ₂)) := by
  obtain ⟨hτ₂, hτ₁, hcont, hper, ⟨t₁, t₂, hne⟩, hmem, hode⟩ := h
  refine ⟨hτ₁, hτ₂, hcont.comp (continuous_id.add continuous_const), fun t ↦ by
      simpa only [show t + (τ₁ + τ₂) + τ₂ = t + τ₂ + (τ₂ + τ₁) by ring] using hper (t + τ₂),
    ⟨t₁ - τ₂, t₂ - τ₂, by simpa using hne⟩, fun t ↦ hmem (t + τ₂), fun k ↦ ⟨fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩⟩
  · simpa [Function.comp_def] using ((hode k).2 (t + τ₂)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).scomp t ((hasDerivAt_id t).add_const τ₂)
  · simpa [Function.comp_def] using ((hode (k + 1)).1 (t + τ₂) (by
      push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).scomp t
        ((hasDerivAt_id t).add_const τ₂)

/-- Canonical `(τ₁ + τ₂)`-periodic switched curve flowing from `z₀` under `(E₁, α₁, β₁)` on
`[0, τ₁)` and `(E₂, α₂, β₂)` on `[τ₁, τ₁ + τ₂)`, extended via `ODE.periodicExtendIco`. -/
noncomputable def switchedLoopCurve (E₁ : ℝ × ℝ) (α₁ β₁ : ℝ) (E₂ : ℝ × ℝ) (α₂ β₂ : ℝ)
    (τ₁ τ₂ : ℝ) (z₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  let z₁ := linearSaddleFlow E₁ α₁ β₁ τ₁ z₀
  (ODE.periodicExtendIco (τ₁ + τ₂) (ODE.glueTwoPiece τ₁
      (fun s ↦ (linearSaddleFlow E₁ α₁ β₁ s z₀).1)
      (fun s ↦ (linearSaddleFlow E₂ α₂ β₂ (s - τ₁) z₁).1)) t,
   ODE.periodicExtendIco (τ₁ + τ₂) (ODE.glueTwoPiece τ₁
      (fun s ↦ (linearSaddleFlow E₁ α₁ β₁ s z₀).2)
      (fun s ↦ (linearSaddleFlow E₂ α₂ β₂ (s - τ₁) z₁).2)) t)

theorem switchedLoopCurve_def (E₁ : ℝ × ℝ) (α₁ β₁ : ℝ) (E₂ : ℝ × ℝ) (α₂ β₂ : ℝ)
    (τ₁ τ₂ : ℝ) (z₀ : ℝ × ℝ) (t : ℝ) :
    switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀ t =
      (ODE.periodicExtendIco (τ₁ + τ₂) (ODE.glueTwoPiece τ₁
          (fun s ↦ (linearSaddleFlow E₁ α₁ β₁ s z₀).1)
          (fun s ↦ (linearSaddleFlow E₂ α₂ β₂ (s - τ₁)
            (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀)).1)) t,
       ODE.periodicExtendIco (τ₁ + τ₂) (ODE.glueTwoPiece τ₁
          (fun s ↦ (linearSaddleFlow E₁ α₁ β₁ s z₀).2)
          (fun s ↦ (linearSaddleFlow E₂ α₂ β₂ (s - τ₁)
            (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀)).2)) t) := by rfl

private lemma glue_twoArc_endpoints {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {z₀ : ℝ × ℝ}
    (hfix : linearSaddleFlow E₂ α₂ β₂ τ₂ (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) = z₀)
    (proj : ℝ × ℝ → ℝ) :
    ODE.glueTwoPiece τ₁ (fun s ↦ proj (linearSaddleFlow E₁ α₁ β₁ s z₀))
      (fun s ↦ proj (linearSaddleFlow E₂ α₂ β₂ (s - τ₁) (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀))) 0 =
    ODE.glueTwoPiece τ₁ (fun s ↦ proj (linearSaddleFlow E₁ α₁ β₁ s z₀))
      (fun s ↦ proj (linearSaddleFlow E₂ α₂ β₂ (s - τ₁) (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀)))
      (τ₁ + τ₂) := by
  rw [ODE.glueTwoPiece_of_lt hτ₁, ODE.glueTwoPiece_of_ge (by linarith)]
  simpa [add_sub_cancel_left] using (congrArg proj hfix).symm

theorem switchedLoopCurve_of_mem_first {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {τ₁ τ₂ t : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (z₀ : ℝ × ℝ) (ht : t ∈ Icc 0 τ₁) :
    switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀ t = linearSaddleFlow E₁ α₁ β₁ t z₀ := by
  have hP : 0 < τ₁ + τ₂ := by linarith
  have hIco : t ∈ Ico 0 (τ₁ + τ₂) := ⟨ht.1, by linarith [ht.2]⟩
  rw [switchedLoopCurve_def, ODE.periodicExtendIco_eq_of_mem_Ico hP _ hIco,
    ODE.periodicExtendIco_eq_of_mem_Ico hP _ hIco]
  ext <;> dsimp only <;> exact ODE.glueTwoPiece_of_le (by simp) ht.2

theorem switchedLoopCurve_of_mem_second {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {τ₁ τ₂ t : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) {z₀ : ℝ × ℝ}
    (hfix : linearSaddleFlow E₂ α₂ β₂ τ₂ (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) = z₀)
    (ht : t ∈ Icc τ₁ (τ₁ + τ₂)) :
    switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀ t =
      linearSaddleFlow E₂ α₂ β₂ (t - τ₁) (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) := by
  have hP : 0 < τ₁ + τ₂ := by linarith
  have hIcc : t ∈ Icc 0 (τ₁ + τ₂) := ⟨by linarith [ht.1], ht.2⟩
  rw [switchedLoopCurve_def,
    ODE.periodicExtendIco_eq_of_mem_Icc hP (glue_twoArc_endpoints hτ₁ hτ₂ hfix Prod.fst) hIcc,
    ODE.periodicExtendIco_eq_of_mem_Icc hP (glue_twoArc_endpoints hτ₁ hτ₂ hfix Prod.snd) hIcc]
  ext <;> dsimp only <;> exact ODE.glueTwoPiece_of_ge ht.1 _ _

/-- Any non-equilibrium fixed point `z₀ ≠ E₁` of the two-phase saddle flow composition whose two
arcs stay in `R` generates a valid `IsPeriodicSwitchedLinearLoop`. -/
theorem isPeriodicSwitchedLinearLoop_switchedLoopCurve
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ} {R : Set (ℝ × ℝ)} {τ₁ τ₂ : ℝ}
    {z₀ : ℝ × ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hne : z₀ ≠ E₁)
    (hfix : linearSaddleFlow E₂ α₂ β₂ τ₂ (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) = z₀)
    (hR₁ : ∀ t ∈ Icc 0 τ₁, linearSaddleFlow E₁ α₁ β₁ t z₀ ∈ R)
    (hR₂ : ∀ t ∈ Icc 0 τ₂,
      linearSaddleFlow E₂ α₂ β₂ t (linearSaddleFlow E₁ α₁ β₁ τ₁ z₀) ∈ R) :
    IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ R τ₁ τ₂
      (switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀) := by
  set z₁ := linearSaddleFlow E₁ α₁ β₁ τ₁ z₀; set P := τ₁ + τ₂; have hP : 0 < P := by linarith
  have hcF₁ := (continuous_linearSaddleFlow E₁ α₁ β₁).comp
    (continuous_id.prodMk (continuous_const (y := z₀)))
  have hcF₂ := (continuous_linearSaddleFlow E₂ α₂ β₂).comp
    ((continuous_id.sub (continuous_const (y := τ₁))).prodMk (continuous_const (y := z₁)))
  have hgu₁ := ODE.continuous_glueTwoPiece (a := τ₁) (continuous_fst.comp hcF₁).continuousOn
    (continuous_fst.comp hcF₂).continuousOn (by simp [z₁])
  have hgu₂ := ODE.continuous_glueTwoPiece (a := τ₁) (continuous_snd.comp hcF₁).continuousOn
    (continuous_snd.comp hcF₂).continuousOn (by simp [z₁])
  have hper : Function.Periodic (switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀) P := fun t ↦ by
    rw [switchedLoopCurve_def, switchedLoopCurve_def]
    ext <;> dsimp only <;> exact ODE.periodic_periodicExtendIco hP _ t
  have hshift : ∀ (k : ℤ) (x : ℝ), switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀ x =
      switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀ (x - (k : ℝ) * P) := fun k x ↦ by
    have h := hper.int_mul k (x - (k : ℝ) * P); rwa [sub_add_cancel] at h
  refine ⟨hτ₁, hτ₂, (ODE.continuous_periodicExtendIco hP hgu₁.continuousOn
      (glue_twoArc_endpoints hτ₁ hτ₂ hfix Prod.fst)).prodMk
    (ODE.continuous_periodicExtendIco hP hgu₂.continuousOn
      (glue_twoArc_endpoints hτ₁ hτ₂ hfix Prod.snd)),
    hper, ⟨0, τ₁, ?_⟩, fun t ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [switchedLoopCurve_of_mem_first hτ₁ hτ₂ z₀ ⟨le_rfl, hτ₁.le⟩,
      switchedLoopCurve_of_mem_first hτ₁ hτ₂ z₀ ⟨hτ₁.le, le_rfl⟩, linearSaddleFlow_zero]
    exact (linearSaddleFlow_ne_self hα₁ hβ₁ hτ₁.ne' hne).symm
  · have hr := ODE.sub_floor_div_mul_mem_Ico hP t; rw [hshift ⌊t / P⌋ t]
    rcases lt_or_ge (t - (⌊t / P⌋ : ℝ) * P) τ₁ with hlt | hge
    · rw [switchedLoopCurve_of_mem_first hτ₁ hτ₂ z₀ ⟨hr.1, hlt.le⟩]; exact hR₁ _ ⟨hr.1, hlt.le⟩
    · rw [switchedLoopCurve_of_mem_second hτ₁ hτ₂ hfix ⟨hge, hr.2.le⟩]
      exact hR₂ _ ⟨sub_nonneg.mpr hge, by dsimp [P] at hr; linarith [hr.2]⟩
  · intro t ht
    have heq : switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀ =ᶠ[𝓝 t]
        fun x ↦ linearSaddleFlow E₁ α₁ β₁ (x - (k : ℝ) * P) z₀ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      rw [hshift k x]
      exact switchedLoopCurve_of_mem_first hτ₁ hτ₂ z₀ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd : HasDerivAt (fun x ↦ linearSaddleFlow E₁ α₁ β₁ (x - (k : ℝ) * P) z₀)
        (linearSaddleVec E₁ α₁ β₁ (linearSaddleFlow E₁ α₁ β₁ (t - (k : ℝ) * P) z₀)) t := by
      simpa [Function.comp_def] using (hasDerivAt_linearSaddleFlow hα₁ hβ₁ z₀
        (t - (k : ℝ) * P)).scomp t ((hasDerivAt_id t).sub_const ((k : ℝ) * P))
    rw [heq.eq_of_nhds]; exact hd.congr_of_eventuallyEq heq
  · intro t ht
    have heq : switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ τ₁ τ₂ z₀ =ᶠ[𝓝 t]
        fun x ↦ linearSaddleFlow E₂ α₂ β₂ (x - (k : ℝ) * P - τ₁) z₁ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      rw [hshift k x]
      exact switchedLoopCurve_of_mem_second hτ₁ hτ₂ hfix
        ⟨by linarith [hx.1], by dsimp [P]; linarith [hx.2]⟩
    have hd : HasDerivAt (fun x ↦ linearSaddleFlow E₂ α₂ β₂ (x - (k : ℝ) * P - τ₁) z₁)
        (linearSaddleVec E₂ α₂ β₂ (linearSaddleFlow E₂ α₂ β₂ (t - (k : ℝ) * P - τ₁) z₁)) t := by
      simpa [Function.comp_def] using (hasDerivAt_linearSaddleFlow hα₂ hβ₂ z₁
        (t - (k : ℝ) * P - τ₁)).scomp t (((hasDerivAt_id t).sub_const ((k : ℝ) * P)).sub_const τ₁)
    rw [heq.eq_of_nhds]; exact hd.congr_of_eventuallyEq heq

private noncomputable def saddleFlowMat (α β t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := Real.sqrt (α * β)
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then Real.cosh (r * t) else (Real.sqrt α / Real.sqrt β) * Real.sinh (r * t)
    else
      if j = 0 then (Real.sqrt β / Real.sqrt α) * Real.sinh (r * t) else Real.cosh (r * t)

private lemma linearSaddleFlow_sub_eq_prodMatrixCLM (E : ℝ × ℝ) (α β t : ℝ) (z w : ℝ × ℝ) :
    linearSaddleFlow E α β t z - linearSaddleFlow E α β t w =
      ODE.prodMatrixCLM (saddleFlowMat α β t) (z - w) := by
  ext <;> simp [linearSaddleFlow_def, saddleFlowMat, ODE.prodMatrixCLM_apply] <;> ring

private lemma det_one_sub_saddleFlowMat_mul_neg {α₁ β₁ α₂ β₂ t₁ t₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (1 - saddleFlowMat α₂ β₂ t₂ * saddleFlowMat α₁ β₁ t₁).det < 0 := by
  have hdet : ∀ {α β t : ℝ}, 0 < α → 0 < β → (saddleFlowMat α β t).det = 1 :=
    fun {α β t} hα hβ ↦ by
      have hsα := (Real.sqrt_pos.mpr hα).ne'; have hsβ := (Real.sqrt_pos.mpr hβ).ne'
      simp only [saddleFlowMat, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      rw [show (Real.sqrt α / Real.sqrt β) * Real.sinh (Real.sqrt (α * β) * t) *
          ((Real.sqrt β / Real.sqrt α) * Real.sinh (Real.sqrt (α * β) * t)) =
          Real.sinh (Real.sqrt (α * β) * t) ^ 2 by field_simp [hsα, hsβ], ← sq]
      exact Real.cosh_sq_sub_sinh_sq _
  set N := saddleFlowMat α₂ β₂ t₂ * saddleFlowMat α₁ β₁ t₁
  have hdetN : N.det = 1 := by rw [Matrix.det_mul, hdet hα₂ hβ₂, hdet hα₁ hβ₁, one_mul]
  rw [show (1 - N).det = 1 - (N 0 0 + N 1 1) + N.det by simp [Matrix.det_fin_two]; ring, hdetN]
  have hc₁ := Real.one_le_cosh (Real.sqrt (α₁ * β₁) * t₁)
  have hc₂ := Real.one_le_cosh (Real.sqrt (α₂ * β₂) * t₂)
  have hs₁ := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (mul_pos hα₁ hβ₁)) ht₁)
  have hs₂ := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (mul_pos hα₂ hβ₂)) ht₂)
  have hss₁ : 0 < (Real.sqrt α₂ / Real.sqrt β₂) * Real.sinh (Real.sqrt (α₂ * β₂) * t₂) *
      ((Real.sqrt β₁ / Real.sqrt α₁) * Real.sinh (Real.sqrt (α₁ * β₁) * t₁)) := by positivity
  have hss₂ : 0 < (Real.sqrt β₂ / Real.sqrt α₂) * Real.sinh (Real.sqrt (α₂ * β₂) * t₂) *
      ((Real.sqrt α₁ / Real.sqrt β₁) * Real.sinh (Real.sqrt (α₁ * β₁) * t₁)) := by positivity
  have htr : 2 < N 0 0 + N 1 1 := by
    simp only [N, saddleFlowMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]; nlinarith
  linarith

private lemma tendsto_inv_mul_cosh_sub_one (r v : ℝ) :
    Tendsto (fun ε ↦ ε⁻¹ * (Real.cosh (r * (ε * v)) - 1)) (𝓝[>] 0) (𝓝 0) := by
  have hlin : HasDerivAt (fun ε ↦ r * (ε * v)) (r * v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_mul r
  simpa [slope_def_module] using (by simpa using hlin.cosh :
    HasDerivAt (fun ε ↦ Real.cosh (r * (ε * v))) 0 0).tendsto_slope_zero_right

private lemma tendsto_inv_mul_sinh (r v : ℝ) :
    Tendsto (fun ε ↦ ε⁻¹ * Real.sinh (r * (ε * v))) (𝓝[>] 0) (𝓝 (r * v)) := by
  have hlin : HasDerivAt (fun ε ↦ r * (ε * v)) (r * v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_mul r
  simpa [slope_def_module] using (by simpa using hlin.sinh :
    HasDerivAt (fun ε ↦ Real.sinh (r * (ε * v))) (r * v) 0).tendsto_slope_zero_right

private lemma tendsto_saddleFlowMat_slopes {α₁ β₁ α₂ β₂ v₁ v₂ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) :
    let A := fun ε ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      saddleFlowMat α₂ β₂ (ε * v₂) * saddleFlowMat α₁ β₁ (ε * v₁)
    Tendsto (fun ε ↦ ε⁻¹ * A ε 0 0) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ ε⁻¹ * A ε 1 1) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ ε⁻¹ * A ε 0 1) (𝓝[>] 0) (𝓝 (-(v₁ * α₁ + v₂ * α₂))) ∧
    Tendsto (fun ε ↦ ε⁻¹ * A ε 1 0) (𝓝[>] 0) (𝓝 (-(v₁ * β₁ + v₂ * β₂))) := by
  intro A
  have hc₁ : Tendsto (fun ε ↦ Real.cosh (Real.sqrt (α₁ * β₁) * (ε * v₁))) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun ε ↦ Real.cosh (Real.sqrt (α₁ * β₁) * (ε * v₁))).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hc₂ : Tendsto (fun ε ↦ Real.cosh (Real.sqrt (α₂ * β₂) * (ε * v₂))) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun ε ↦ Real.cosh (Real.sqrt (α₂ * β₂) * (ε * v₂))).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hs₂ : Tendsto (fun ε ↦ Real.sinh (Real.sqrt (α₂ * β₂) * (ε * v₂))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun ε ↦ Real.sinh (Real.sqrt (α₂ * β₂) * (ε * v₂))).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  have hdc₁ := tendsto_inv_mul_cosh_sub_one (Real.sqrt (α₁ * β₁)) v₁
  have hdc₂ := tendsto_inv_mul_cosh_sub_one (Real.sqrt (α₂ * β₂)) v₂
  have hds₁ := tendsto_inv_mul_sinh (Real.sqrt (α₁ * β₁)) v₁
  have hds₂ := tendsto_inv_mul_sinh (Real.sqrt (α₂ * β₂)) v₂
  have hid : ∀ {α β : ℝ}, 0 < α → 0 < β →
      (Real.sqrt α / Real.sqrt β) * Real.sqrt (α * β) = α ∧
      (Real.sqrt β / Real.sqrt α) * Real.sqrt (α * β) = β := fun {α β} hα hβ ↦ by
    have ha := (Real.sqrt_pos.mpr hα).ne'; have hb := (Real.sqrt_pos.mpr hβ).ne'
    rw [Real.sqrt_mul hα.le β]
    refine ⟨?_, ?_⟩
    · calc Real.sqrt α / Real.sqrt β * (Real.sqrt α * Real.sqrt β)
          = Real.sqrt α ^ 2 := by field_simp [hb]
        _ = α := Real.sq_sqrt hα.le
    · calc Real.sqrt β / Real.sqrt α * (Real.sqrt α * Real.sqrt β)
          = Real.sqrt β ^ 2 := by field_simp [ha]
        _ = β := Real.sq_sqrt hβ.le
  obtain ⟨ha₁, hb₁⟩ := hid hα₁ hβ₁; obtain ⟨ha₂, hb₂⟩ := hid hα₂ hβ₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ((hdc₂.neg.mul hc₁).sub hdc₁).sub
      ((hs₂.const_mul ((Real.sqrt α₂ / Real.sqrt β₂) * (Real.sqrt β₁ / Real.sqrt α₁))).mul hds₁)
    simpa using h.congr fun ε ↦ by
      simp only [A, saddleFlowMat, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  · have h := ((hdc₂.neg.mul hc₁).sub hdc₁).sub
      ((hs₂.const_mul ((Real.sqrt β₂ / Real.sqrt α₂) * (Real.sqrt α₁ / Real.sqrt β₁))).mul hds₁)
    simpa using h.congr fun ε ↦ by
      simp only [A, saddleFlowMat, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  · have h := ((hc₂.mul (hds₁.const_mul (Real.sqrt α₁ / Real.sqrt β₁))).add
      ((hds₂.const_mul (Real.sqrt α₂ / Real.sqrt β₂)).mul hc₁)).neg
    have hlim : -(1 * (Real.sqrt α₁ / Real.sqrt β₁ * (Real.sqrt (α₁ * β₁) * v₁)) +
        Real.sqrt α₂ / Real.sqrt β₂ * (Real.sqrt (α₂ * β₂) * v₂) * 1) =
        -(v₁ * α₁ + v₂ * α₂) := by
      linear_combination -(v₁ * ha₁ + v₂ * ha₂)
    rw [hlim] at h
    exact h.congr fun ε ↦ by
      simp only [A, saddleFlowMat, Matrix.sub_apply, Matrix.one_apply_ne zero_ne_one,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero]; ring
  · have h := (((hds₂.const_mul (Real.sqrt β₂ / Real.sqrt α₂)).mul hc₁).add
      (hc₂.mul (hds₁.const_mul (Real.sqrt β₁ / Real.sqrt α₁)))).neg
    have hlim : -(Real.sqrt β₂ / Real.sqrt α₂ * (Real.sqrt (α₂ * β₂) * v₂) * 1 +
        1 * (Real.sqrt β₁ / Real.sqrt α₁ * (Real.sqrt (α₁ * β₁) * v₁))) =
        -(v₁ * β₁ + v₂ * β₂) := by
      linear_combination -(v₁ * hb₁ + v₂ * hb₂)
    rw [hlim] at h
    exact h.congr fun ε ↦ by
      simp only [A, saddleFlowMat, Matrix.sub_apply, Matrix.one_apply_ne one_ne_zero,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero]; ring

private lemma tendsto_twoPhase_disp_zero {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ}
    {z₀ : ℝ × ℝ} {v₁ v₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hanti : v₁ • linearSaddleVec E₁ α₁ β₁ z₀ + v₂ • linearSaddleVec E₂ α₂ β₂ z₀ = 0) :
    let b := fun ε ↦
      linearSaddleFlow E₂ α₂ β₂ (ε * v₂) (linearSaddleFlow E₁ α₁ β₁ (ε * v₁) z₀) - z₀
    Tendsto (fun ε ↦ ε⁻¹ * (b ε).1) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ ε⁻¹ * (b ε).2) (𝓝[>] 0) (𝓝 0) := by
  intro b
  have hflow : ∀ {E : ℝ × ℝ} {α β v : ℝ}, 0 < α → 0 < β →
      Tendsto (fun ε ↦ ε⁻¹ • (linearSaddleFlow E α β (ε * v) z₀ - z₀)) (𝓝[>] 0)
        (𝓝 (v • linearSaddleVec E α β z₀)) := fun {E α β v} hα hβ ↦ by
    have hd : HasDerivAt (fun ε ↦ linearSaddleFlow E α β (ε * v) z₀)
        (v • linearSaddleVec E α β z₀) 0 := by
      simpa [Function.comp_def] using (hasDerivAt_linearSaddleFlow hα hβ z₀ (0 * v)).scomp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).mul_const v)
    simpa [slope_def_module] using hd.tendsto_slope_zero_right
  have hf₁ := hflow (E := E₁) (v := v₁) hα₁ hβ₁; have hf₂ := hflow (E := E₂) (v := v₂) hα₂ hβ₂
  have hc₂ : Tendsto (fun ε ↦ Real.cosh (Real.sqrt (α₂ * β₂) * (ε * v₂))) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : Continuous fun ε ↦ Real.cosh (Real.sqrt (α₂ * β₂) * (ε * v₂))).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hs₂ : Tendsto (fun ε ↦ Real.sinh (Real.sqrt (α₂ * β₂) * (ε * v₂))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun ε ↦ Real.sinh (Real.sqrt (α₂ * β₂) * (ε * v₂))).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  have hb_eq : ∀ ε, b ε = (linearSaddleFlow E₂ α₂ β₂ (ε * v₂) z₀ - z₀) +
      ODE.prodMatrixCLM (saddleFlowMat α₂ β₂ (ε * v₂))
        (linearSaddleFlow E₁ α₁ β₁ (ε * v₁) z₀ - z₀) := fun ε ↦ by
    rw [← linearSaddleFlow_sub_eq_prodMatrixCLM E₂]
    dsimp only [b]; abel
  have ha1 := congrArg Prod.fst hanti; have ha2 := congrArg Prod.snd hanti
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at ha1 ha2
  refine ⟨?_, ?_⟩
  · have h := ((continuous_fst.tendsto _).comp hf₂).add
      ((hc₂.mul ((continuous_fst.tendsto _).comp hf₁)).add
        ((hs₂.const_mul (Real.sqrt α₂ / Real.sqrt β₂)).mul ((continuous_snd.tendsto _).comp hf₁)))
    have h0 : (v₂ • linearSaddleVec E₂ α₂ β₂ z₀).1 + (1 * (v₁ • linearSaddleVec E₁ α₁ β₁ z₀).1 +
        Real.sqrt α₂ / Real.sqrt β₂ * 0 * (v₁ • linearSaddleVec E₁ α₁ β₁ z₀).2) = 0 := by linarith
    rw [h0] at h
    exact h.congr fun ε ↦ by
      rw [hb_eq ε]; simp [saddleFlowMat, ODE.prodMatrixCLM_apply]; ring
  · have h := ((continuous_snd.tendsto _).comp hf₂).add
      (((hs₂.const_mul (Real.sqrt β₂ / Real.sqrt α₂)).mul
        ((continuous_fst.tendsto _).comp hf₁)).add
        (hc₂.mul ((continuous_snd.tendsto _).comp hf₁)))
    have h0 : (v₂ • linearSaddleVec E₂ α₂ β₂ z₀).2 + (Real.sqrt β₂ / Real.sqrt α₂ * 0 *
        (v₁ • linearSaddleVec E₁ α₁ β₁ z₀).1 + 1 * (v₁ • linearSaddleVec E₁ α₁ β₁ z₀).2) = 0 := by
      linarith
    rw [h0] at h
    exact h.congr fun ε ↦ by
      rw [hb_eq ε]; simp [saddleFlowMat, ODE.prodMatrixCLM_apply]; ring

/-- **Two-Saddle Anti-Aligned Periodic Loop Theorem**: if at `z₀ ∈ U` (`IsOpen U`, `z₀ ≠ E₁`) the
two linearized saddle vector fields satisfy `v₁ • V₁(z₀) + v₂ • V₂(z₀) = 0` with `v₁, v₂ > 0`,
then there exists a periodic switched linear saddle loop contained entirely inside `U`. -/
theorem exists_isPeriodicSwitchedLinearLoop_of_antiAligned
    {E₁ : ℝ × ℝ} {α₁ β₁ : ℝ} {E₂ : ℝ × ℝ} {α₂ β₂ : ℝ} {U : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    {v₁ v₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hne : z₀ ≠ E₁) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hanti : v₁ • linearSaddleVec E₁ α₁ β₁ z₀ + v₂ • linearSaddleVec E₂ α₂ β₂ z₀ = 0) :
    ∃ τ₁ τ₂ γ, IsPeriodicSwitchedLinearLoop E₁ α₁ β₁ E₂ α₂ β₂ U τ₁ τ₂ γ := by
  let P : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun ε z ↦
    linearSaddleFlow E₂ α₂ β₂ (ε * v₂) (linearSaddleFlow E₁ α₁ β₁ (ε * v₁) z)
  let N : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦
    saddleFlowMat α₂ β₂ (ε * v₂) * saddleFlowMat α₁ β₁ (ε * v₁)
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ 1 - N ε
  let b : ℝ → ℝ × ℝ := fun ε ↦ P ε z₀ - z₀
  let zSol : ℝ → ℝ × ℝ := fun ε ↦
    (z₀.1 + (A ε 1 1 * (b ε).1 - A ε 0 1 * (b ε).2) / (A ε).det,
     z₀.2 + (-A ε 1 0 * (b ε).1 + A ε 0 0 * (b ε).2) / (A ε).det)
  have hfix : ∀ {ε : ℝ}, 0 < ε → P ε (zSol ε) = zSol ε := fun {ε} hε ↦ by
    have hd : (A ε).det ≠ 0 :=
      (det_one_sub_saddleFlowMat_mul_neg hα₁ hβ₁ hα₂ hβ₂ (mul_pos hε hv₁) (mul_pos hε hv₂)).ne
    have hsol : ODE.prodMatrixCLM (A ε) (zSol ε - z₀) = b ε := by
      ext <;> simp only [ODE.prodMatrixCLM_apply, zSol, Prod.fst_sub, Prod.snd_sub,
        add_sub_cancel_left] <;> field_simp [hd] <;> rw [Matrix.det_fin_two] <;> ring
    have haff : P ε (zSol ε) - P ε z₀ = ODE.prodMatrixCLM (N ε) (zSol ε - z₀) := by
      dsimp [P, N]
      rw [linearSaddleFlow_sub_eq_prodMatrixCLM, linearSaddleFlow_sub_eq_prodMatrixCLM]
      ext <;> simp [ODE.prodMatrixCLM_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    ext <;> [have h1 := congrArg Prod.fst haff; have h1 := congrArg Prod.snd haff] <;>
      [have h2 := congrArg Prod.fst hsol; have h2 := congrArg Prod.snd hsol] <;>
      simp only [ODE.prodMatrixCLM_apply, A, b, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, Prod.fst_sub,
        Prod.snd_sub] at h1 h2 <;> linarith
  obtain ⟨htA00, htA11, htA01, htA10⟩ := tendsto_saddleFlowMat_slopes hα₁ hβ₁ hα₂ hβ₂ (v₁ := v₁)
    (v₂ := v₂)
  obtain ⟨htb1, htb2⟩ := tendsto_twoPhase_disp_zero hα₁ hβ₁ hα₂ hβ₂ hanti
  let dLim := -((v₁ * α₁ + v₂ * α₂) * (v₁ * β₁ + v₂ * β₂))
  have hdLim : dLim ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by positivity) (by positivity))
  have htdet : Tendsto (fun ε ↦ ε⁻¹ * ε⁻¹ * (A ε).det) (𝓝[>] 0) (𝓝 dLim) := by
    have h := (htA00.mul htA11).sub (htA01.mul htA10)
    have hlim : 0 * 0 - -(v₁ * α₁ + v₂ * α₂) * -(v₁ * β₁ + v₂ * β₂) = dLim := by
      dsimp [dLim]; ring
    rw [hlim] at h
    exact h.congr fun ε ↦ by dsimp only [A, N]; rw [Matrix.det_fin_two]; ring
  have htz : Tendsto zSol (𝓝[>] 0) (𝓝 z₀) := by
    have hnum1 : Tendsto (fun ε ↦ (ε⁻¹ * A ε 1 1) * (ε⁻¹ * (b ε).1) -
        (ε⁻¹ * A ε 0 1) * (ε⁻¹ * (b ε).2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (htA11.mul htb1).sub (htA01.mul htb2)
      rwa [mul_zero, mul_zero, sub_zero] at h
    have hnum2 : Tendsto (fun ε ↦ -(ε⁻¹ * A ε 1 0) * (ε⁻¹ * (b ε).1) +
        (ε⁻¹ * A ε 0 0) * (ε⁻¹ * (b ε).2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (htA10.neg.mul htb1).add (htA00.mul htb2)
      rwa [mul_zero, mul_zero, add_zero] at h
    have ht1 : Tendsto (fun ε ↦ z₀.1 + ((ε⁻¹ * A ε 1 1) * (ε⁻¹ * (b ε).1) -
        (ε⁻¹ * A ε 0 1) * (ε⁻¹ * (b ε).2)) / (ε⁻¹ * ε⁻¹ * (A ε).det)) (𝓝[>] 0) (𝓝 z₀.1) := by
      have h := (tendsto_const_nhds (x := z₀.1)).add (hnum1.div htdet hdLim)
      rwa [zero_div, add_zero] at h
    have ht2 : Tendsto (fun ε ↦ z₀.2 + (-(ε⁻¹ * A ε 1 0) * (ε⁻¹ * (b ε).1) +
        (ε⁻¹ * A ε 0 0) * (ε⁻¹ * (b ε).2)) / (ε⁻¹ * ε⁻¹ * (A ε).det)) (𝓝[>] 0) (𝓝 z₀.2) := by
      have h := (tendsto_const_nhds (x := z₀.2)).add (hnum2.div htdet hdLim)
      rwa [zero_div, add_zero] at h
    refine (ht1.prodMk_nhds ht2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε0 : ε⁻¹ * ε⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hε.ne') (inv_ne_zero hε.ne')
    ext <;> dsimp [zSol] <;> congr 1
    · rw [show (ε⁻¹ * A ε 1 1) * (ε⁻¹ * (b ε).1) - (ε⁻¹ * A ε 0 1) * (ε⁻¹ * (b ε).2) =
        (ε⁻¹ * ε⁻¹) * (A ε 1 1 * (b ε).1 - A ε 0 1 * (b ε).2) by ring]
      exact mul_div_mul_left _ _ hε0
    · rw [show -(ε⁻¹ * A ε 1 0) * (ε⁻¹ * (b ε).1) + (ε⁻¹ * A ε 0 0) * (ε⁻¹ * (b ε).2) =
        (ε⁻¹ * ε⁻¹) * (-A ε 1 0 * (b ε).1 + A ε 0 0 * (b ε).2) by ring]
      exact mul_div_mul_left _ _ hε0
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.mp
    (hU.preimage (continuous_linearSaddleFlow E₂ α₂ β₂)) ((0 : ℝ), z₀) (by simpa using hz₀)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp
    ((hU.inter (Metric.isOpen_ball (x := z₀) (ε := δ₂))).preimage
      (continuous_linearSaddleFlow E₁ α₁ β₁)) ((0 : ℝ), z₀) (by simp [hz₀, hδ₂])
  have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε * v₁ < δ₁ ∧ ε * v₂ < δ₂ ∧ dist (zSol ε) z₀ < min δ₁ (dist z₀ E₁) :=
    Filter.Eventually.and self_mem_nhdsWithin <|
      Filter.Eventually.and ((h0.mul_const v₁).eventually (gt_mem_nhds (by simpa using hδ₁))) <|
      Filter.Eventually.and ((h0.mul_const v₂).eventually (gt_mem_nhds (by simpa using hδ₂))) <|
      Metric.tendsto_nhds.mp htz _ (lt_min hδ₁ (dist_pos.mpr hne))
  obtain ⟨ε, hε, hεv₁, hεv₂, hdz⟩ := hev.exists
  have hτ₁ : 0 < ε * v₁ := mul_pos hε hv₁; have hτ₂ : 0 < ε * v₂ := mul_pos hε hv₂
  have hne_ε : zSol ε ≠ E₁ := fun heq ↦ lt_irrefl _ <| by
    have hlt := hdz.trans_le (min_le_right _ _); rwa [heq, dist_comm] at hlt
  have hstep₁ : ∀ t ∈ Icc 0 (ε * v₁),
      linearSaddleFlow E₁ α₁ β₁ t (zSol ε) ∈ U ∩ Metric.ball z₀ δ₂ := fun t ht ↦
    hsub₁ (show (t, zSol ε) ∈ Metric.ball ((0 : ℝ), z₀) δ₁ from Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hεv₁,
        hdz.trans_le (min_le_left _ _)⟩))
  exact ⟨ε * v₁, ε * v₂, switchedLoopCurve E₁ α₁ β₁ E₂ α₂ β₂ (ε * v₁) (ε * v₂) (zSol ε),
    isPeriodicSwitchedLinearLoop_switchedLoopCurve hα₁ hβ₁ hα₂ hβ₂ hτ₁ hτ₂ hne_ε (hfix hε)
      (fun t ht ↦ (hstep₁ t ht).1) fun t ht ↦ hsub₂
        (show (t, linearSaddleFlow E₁ α₁ β₁ (ε * v₁) (zSol ε)) ∈ Metric.ball ((0 : ℝ), z₀) δ₂ from
          Metric.mem_ball.mpr (by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hεv₂,
              Metric.mem_ball.mp (hstep₁ (ε * v₁) ⟨hτ₁.le, le_rfl⟩).2⟩))⟩

/-! ### 4. Exhaustive Four-Configuration Classification -/

/-- Left-right configuration: chord slope strictly smaller than `min m₁ m₂`. -/
def IsLeftRightConfig (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Prop :=
  |E₁.2 - E₂.2| < min m₁ m₂ * |E₁.1 - E₂.1|

theorem isLeftRightConfig_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsLeftRightConfig E₁ m₁ E₂ m₂ = (|E₁.2 - E₂.2| < min m₁ m₂ * |E₁.1 - E₂.1|) := by rfl
@[simp, grind =] theorem isLeftRightConfig_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} :
    IsLeftRightConfig E₁ m₁ E₂ m₂ ↔ |E₁.2 - E₂.2| < min m₁ m₂ * |E₁.1 - E₂.1| := by rfl
theorem IsLeftRightConfig.symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (h : IsLeftRightConfig E₁ m₁ E₂ m₂) : IsLeftRightConfig E₂ m₂ E₁ m₁ := by
  simpa only [isLeftRightConfig_iff, abs_sub_comm E₂.2 E₁.2, abs_sub_comm E₂.1 E₁.1,
    min_comm m₂ m₁] using h
theorem IsLeftRightConfig.fst_ne {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (h : IsLeftRightConfig E₁ m₁ E₂ m₂) : E₁.1 ≠ E₂.1 := fun heq ↦ by
  rw [isLeftRightConfig_iff, heq, sub_self, abs_zero, mul_zero] at h
  exact not_lt_of_ge (abs_nonneg _) h
theorem isLeftRightConfig_iff_div {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (h : E₁.1 ≠ E₂.1) :
    IsLeftRightConfig E₁ m₁ E₂ m₂ ↔ |(E₁.2 - E₂.2) / (E₁.1 - E₂.1)| < min m₁ m₂ := by
  rw [isLeftRightConfig_iff, abs_div, div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]

/-- Up-down configuration: chord slope strictly exceeds `max m₁ m₂` (or vertical alignment). -/
def IsUpDownConfig (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Prop :=
  max m₁ m₂ * |E₁.1 - E₂.1| < |E₁.2 - E₂.2|

theorem isUpDownConfig_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsUpDownConfig E₁ m₁ E₂ m₂ = (max m₁ m₂ * |E₁.1 - E₂.1| < |E₁.2 - E₂.2|) := by rfl
@[simp, grind =] theorem isUpDownConfig_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} :
    IsUpDownConfig E₁ m₁ E₂ m₂ ↔ max m₁ m₂ * |E₁.1 - E₂.1| < |E₁.2 - E₂.2| := by rfl
theorem IsUpDownConfig.symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (h : IsUpDownConfig E₁ m₁ E₂ m₂) : IsUpDownConfig E₂ m₂ E₁ m₁ := by
  simpa only [isUpDownConfig_iff, abs_sub_comm E₂.2 E₁.2, abs_sub_comm E₂.1 E₁.1,
    max_comm m₂ m₁] using h
theorem IsUpDownConfig.snd_ne {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hm₁ : 0 < m₁) (h : IsUpDownConfig E₁ m₁ E₂ m₂) : E₁.2 ≠ E₂.2 := fun heq ↦ by
  rw [isUpDownConfig_iff, heq, sub_self, abs_zero] at h
  exact not_lt_of_ge (mul_nonneg (hm₁.le.trans (le_max_left _ _)) (abs_nonneg _)) h
theorem isUpDownConfig_iff_div {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (h : E₁.1 ≠ E₂.1) :
    IsUpDownConfig E₁ m₁ E₂ m₂ ↔ max m₁ m₂ < |(E₁.2 - E₂.2) / (E₁.1 - E₂.1)| := by
  rw [isUpDownConfig_iff, abs_div, lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]

/-- Shared-manifold configuration: distinct saddles with one on an eigenmanifold of the other. -/
def IsSharedManifoldConfig (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Prop :=
  E₁ ≠ E₂ ∧ (|E₁.2 - E₂.2| = m₁ * |E₁.1 - E₂.1| ∨ |E₁.2 - E₂.2| = m₂ * |E₁.1 - E₂.1|)

theorem isSharedManifoldConfig_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsSharedManifoldConfig E₁ m₁ E₂ m₂ = (E₁ ≠ E₂ ∧
      (|E₁.2 - E₂.2| = m₁ * |E₁.1 - E₂.1| ∨ |E₁.2 - E₂.2| = m₂ * |E₁.1 - E₂.1|)) := by rfl
@[simp, grind =] theorem isSharedManifoldConfig_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} :
    IsSharedManifoldConfig E₁ m₁ E₂ m₂ ↔ E₁ ≠ E₂ ∧
      (|E₁.2 - E₂.2| = m₁ * |E₁.1 - E₂.1| ∨ |E₁.2 - E₂.2| = m₂ * |E₁.1 - E₂.1|) := by rfl
theorem IsSharedManifoldConfig.symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (h : IsSharedManifoldConfig E₁ m₁ E₂ m₂) : IsSharedManifoldConfig E₂ m₂ E₁ m₁ := by
  rw [isSharedManifoldConfig_iff] at h ⊢
  rw [abs_sub_comm E₂.2 E₁.2, abs_sub_comm E₂.1 E₁.1]; exact ⟨h.1.symm, h.2.symm⟩
theorem isSharedManifoldConfig_iff_div {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (h : E₁.1 ≠ E₂.1) : IsSharedManifoldConfig E₁ m₁ E₂ m₂ ↔
      |(E₁.2 - E₂.2) / (E₁.1 - E₂.1)| = m₁ ∨ |(E₁.2 - E₂.2) / (E₁.1 - E₂.1)| = m₂ := by
  have habs := (abs_pos.mpr (sub_ne_zero.mpr h)).ne'
  rw [isSharedManifoldConfig_iff, and_iff_right (fun heq ↦ h (congrArg Prod.fst heq)),
    abs_div, div_eq_iff habs, div_eq_iff habs]

/-- Mixed configuration: chord slope strictly between `min m₁ m₂` and `max m₁ m₂`. -/
def IsMixedConfig (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) : Prop :=
  min m₁ m₂ * |E₁.1 - E₂.1| < |E₁.2 - E₂.2| ∧ |E₁.2 - E₂.2| < max m₁ m₂ * |E₁.1 - E₂.1|

theorem isMixedConfig_def (E₁ : ℝ × ℝ) (m₁ : ℝ) (E₂ : ℝ × ℝ) (m₂ : ℝ) :
    IsMixedConfig E₁ m₁ E₂ m₂ = (min m₁ m₂ * |E₁.1 - E₂.1| < |E₁.2 - E₂.2| ∧
      |E₁.2 - E₂.2| < max m₁ m₂ * |E₁.1 - E₂.1|) := by rfl
@[simp, grind =] theorem isMixedConfig_iff {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} :
    IsMixedConfig E₁ m₁ E₂ m₂ ↔ min m₁ m₂ * |E₁.1 - E₂.1| < |E₁.2 - E₂.2| ∧
      |E₁.2 - E₂.2| < max m₁ m₂ * |E₁.1 - E₂.1| := by rfl
theorem IsMixedConfig.symm {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (h : IsMixedConfig E₁ m₁ E₂ m₂) : IsMixedConfig E₂ m₂ E₁ m₁ := by
  simpa only [isMixedConfig_iff, abs_sub_comm E₂.2 E₁.2, abs_sub_comm E₂.1 E₁.1,
    min_comm m₂ m₁, max_comm m₂ m₁] using h
theorem isMixedConfig_iff_div {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ} (h : E₁.1 ≠ E₂.1) :
    IsMixedConfig E₁ m₁ E₂ m₂ ↔ min m₁ m₂ < |(E₁.2 - E₂.2) / (E₁.1 - E₂.1)| ∧
      |(E₁.2 - E₂.2) / (E₁.1 - E₂.1)| < max m₁ m₂ := by
  have habs := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [isMixedConfig_iff, abs_div, lt_div_iff₀ habs, div_lt_iff₀ habs]

/-- **Exhaustive Four-Configuration Partition**: for any two distinct saddles `E₁ ≠ E₂`, exactly
one of `IsLeftRightConfig`, `IsUpDownConfig`, `IsSharedManifoldConfig`, `IsMixedConfig` holds. -/
theorem saddleConfig_exhaustive_partition {E₁ : ℝ × ℝ} {m₁ : ℝ} {E₂ : ℝ × ℝ} {m₂ : ℝ}
    (hE : E₁ ≠ E₂) :
    (IsLeftRightConfig E₁ m₁ E₂ m₂ ∨ IsUpDownConfig E₁ m₁ E₂ m₂ ∨
      IsSharedManifoldConfig E₁ m₁ E₂ m₂ ∨ IsMixedConfig E₁ m₁ E₂ m₂) ∧
    ¬ (IsLeftRightConfig E₁ m₁ E₂ m₂ ∧ IsUpDownConfig E₁ m₁ E₂ m₂) ∧
    ¬ (IsLeftRightConfig E₁ m₁ E₂ m₂ ∧ IsSharedManifoldConfig E₁ m₁ E₂ m₂) ∧
    ¬ (IsLeftRightConfig E₁ m₁ E₂ m₂ ∧ IsMixedConfig E₁ m₁ E₂ m₂) ∧
    ¬ (IsUpDownConfig E₁ m₁ E₂ m₂ ∧ IsSharedManifoldConfig E₁ m₁ E₂ m₂) ∧
    ¬ (IsUpDownConfig E₁ m₁ E₂ m₂ ∧ IsMixedConfig E₁ m₁ E₂ m₂) ∧
    ¬ (IsSharedManifoldConfig E₁ m₁ E₂ m₂ ∧ IsMixedConfig E₁ m₁ E₂ m₂) := by
  simp only [isLeftRightConfig_iff, isUpDownConfig_iff, isSharedManifoldConfig_iff,
    isMixedConfig_iff]
  have hle : min m₁ m₂ * |E₁.1 - E₂.1| ≤ max m₁ m₂ * |E₁.1 - E₂.1| :=
    mul_le_mul_of_nonneg_right min_le_max (abs_nonneg _)
  have hc : (min m₁ m₂ = m₁ ∧ max m₁ m₂ = m₂) ∨ (min m₁ m₂ = m₂ ∧ max m₁ m₂ = m₁) :=
    (le_total m₁ m₂).elim (fun h ↦ Or.inl ⟨min_eq_left h, max_eq_right h⟩)
      (fun h ↦ Or.inr ⟨min_eq_right h, max_eq_left h⟩)
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ by linarith, ?_, fun ⟨h1, h2, _⟩ ↦ by linarith, ?_,
    fun ⟨h1, _, h2⟩ ↦ by linarith, ?_⟩
  · rcases lt_trichotomy |E₁.2 - E₂.2| (min m₁ m₂ * |E₁.1 - E₂.1|) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr <| Or.inr <| Or.inl ⟨hE, by
        rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> simpa [h1] using heq⟩
    · rcases lt_trichotomy |E₁.2 - E₂.2| (max m₁ m₂ * |E₁.1 - E₂.1|) with hlt2 | heq2 | hgt2
      · exact Or.inr (Or.inr (Or.inr ⟨hgt, hlt2⟩))
      · exact Or.inr <| Or.inr <| Or.inl ⟨hE, by
          rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [right; left] <;> simpa [h2] using heq2⟩
      · exact Or.inr (Or.inl hgt2)
  · rintro ⟨h1, _, h2 | h2⟩ <;> rcases hc with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      nlinarith [abs_nonneg (E₁.1 - E₂.1)]
  · rintro ⟨h1, _, h2 | h2⟩ <;> rcases hc with ⟨_, hM⟩ | ⟨_, hM⟩ <;>
      nlinarith [abs_nonneg (E₁.1 - E₂.1)]
  · rintro ⟨⟨_, h1 | h1⟩, h2, h3⟩ <;> rcases hc with ⟨hm, hM⟩ | ⟨hm, hM⟩ <;>
      [rw [hm] at h2; rw [hM] at h3; rw [hM] at h3; rw [hm] at h2] <;> linarith


end Papers.arxiv_2208_13306
