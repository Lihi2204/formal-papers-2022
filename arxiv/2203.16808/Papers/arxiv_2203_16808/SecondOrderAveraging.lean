/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Title: Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking
   Creators: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   Source: arXiv:2203.16808 (v1, 2022-03-31), https://arxiv.org/abs/2203.16808
   Copyright: Copyright (c) 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work.
-/

public import Papers.arxiv_2203_16808.Defs

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Second-Order Periodic Averaging Trajectory Approximation and Practical Trapping

General second-order periodic averaging theory for two-scale oscillatory ODEs
`x'(t) = √ω • F₁(x(t), ω * t) + F₂(x(t), ω * t)` on closed forward-invariant subsets `X ⊆ E` of
proper real normed spaces (`arXiv:2203.16808v1`), proved without `C³` derivatives via Lie bracket
integration by parts, the near-identity antiderivative correction
`η(t) = x(t) - (√ω)⁻¹ • ∫_0^{ω t} F₁(x(t), s) ds`, period-splitting oscillatory cancellation,
continuous integral Grönwall, and radial-retraction bootstrap on `ODE.nonautFlow`.

## Main declarations

* `Papers.arxiv_2203_16808.secondOrderAvgField`,
  `Papers.arxiv_2203_16808.secondOrderAvgField_def`,
  `Papers.arxiv_2203_16808.reducedAvgField_eq_secondOrderAvgField`.
* `Papers.arxiv_2203_16808.IsSecondOrderOscSolIn`,
  `Papers.arxiv_2203_16808.IsSecondOrderOscSolOn`,
  `Papers.arxiv_2203_16808.isReducedSolIn_iff_isSecondOrderOscSolIn`,
  `Papers.arxiv_2203_16808.isReducedSolOn_iff_isSecondOrderOscSolOn`,
  `Papers.arxiv_2203_16808.IsSecondOrderOscSolIn.eqOn_Icc`,
  `Papers.arxiv_2203_16808.IsSecondOrderOscSolIn.eqOn_Ici`.
* `Papers.arxiv_2203_16808.ContDiffParam.intervalIntegral_zero`,
  `Papers.arxiv_2203_16808.secondOrderAvgField_eq_integral_sub_fderiv`,
  `Papers.arxiv_2203_16808.contDiff_secondOrderAvgField`,
  `Papers.arxiv_2203_16808.secondOrderAvgField_add_time`.
* `Papers.arxiv_2203_16808.secondOrderAvg_trajectory_approx_on`,
  `Papers.arxiv_2203_16808.secondOrderAvg_trajectory_approx`.
* `Papers.arxiv_2203_16808.secondOrderAvg_global_bounded_on`,
  `Papers.arxiv_2203_16808.secondOrderAvg_global_bounded`.

## Source correspondence

- `3d_source_seeking.tex` (`arXiv:2203.16808v1`):
  , , and the second-order averaging
  trajectory approximation and practical compact trapping properties used in `\thlabel{lem:A}` and
  `\thlabel{prop:A}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2203_16808

open ODE

/-! ### 1. Second-Order Averaged Vector Field and Oscillatory Solution Predicates -/

section OscDefs

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order periodic averaged vector field for an `O(√ω)` zero-mean oscillatory field `F₁` and
an `O(1)` drift field `F₂` of period `T`:
`T⁻¹ • ∫ τ₁ in 0..T, (F₂ x τ₁ + (1 / 2) • [∫_0^{τ₁} F₁(·, τ₂) dτ₂, F₁(·, τ₁)](x))`. -/
noncomputable def secondOrderAvgField (T : ℝ) (F₁ F₂ : E → ℝ → E) (x : E) : E :=
  T⁻¹ • ∫ τ₁ in (0 : ℝ)..T, (F₂ x τ₁ + (1 / 2 : ℝ) • VectorField.lieBracket ℝ
    (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, F₁ w τ₂) (fun w ↦ F₁ w τ₁) x)

/-- Definitional unfolding of `Papers.arxiv_2203_16808.secondOrderAvgField`. -/
theorem secondOrderAvgField_def (T : ℝ) (F₁ F₂ : E → ℝ → E) (x : E) :
    secondOrderAvgField T F₁ F₂ x = T⁻¹ • ∫ τ₁ in (0 : ℝ)..T, (F₂ x τ₁ + (1 / 2 : ℝ) •
      VectorField.lieBracket ℝ (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ₁, F₁ w τ₂) (fun w ↦ F₁ w τ₁) x) := rfl

/-- Solution predicate for `x'(t) = √ω • F₁(x(t), ω * t) + F₂(x(t), ω * t)` constrained to `X ⊆ E`
on `I` with `x t₀ = x₀`. -/
def IsSecondOrderOscSolIn (X : Set E) (F₁ F₂ : E → ℝ → E) (ω : ℝ) (I : Set ℝ) (t₀ : ℝ) (x₀ : E)
    (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ I, x t ∈ X ∧
    HasDerivWithinAt x (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) I t

/-- Definitional unfolding of `Papers.arxiv_2203_16808.IsSecondOrderOscSolIn`. -/
theorem isSecondOrderOscSolIn_def (X : Set E) (F₁ F₂ : E → ℝ → E) (ω : ℝ) (I : Set ℝ) (t₀ : ℝ)
    (x₀ : E) (x : ℝ → E) : IsSecondOrderOscSolIn X F₁ F₂ ω I t₀ x₀ x = (x t₀ = x₀ ∧ ∀ t ∈ I,
      x t ∈ X ∧ HasDerivWithinAt x (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) I t) := rfl

/-- Characterization of `Papers.arxiv_2203_16808.IsSecondOrderOscSolIn`. -/
@[simp, grind =]
theorem isSecondOrderOscSolIn_iff {X : Set E} {F₁ F₂ : E → ℝ → E} {ω : ℝ} {I : Set ℝ} {t₀ : ℝ}
    {x₀ : E} {x : ℝ → E} : IsSecondOrderOscSolIn X F₁ F₂ ω I t₀ x₀ x ↔ x t₀ = x₀ ∧ ∀ t ∈ I,
      x t ∈ X ∧ HasDerivWithinAt x (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) I t :=
  Iff.rfl

/-- Unconstrained solution predicate for the two-scale oscillatory ODE (`X = Set.univ`). -/
def IsSecondOrderOscSolOn (F₁ F₂ : E → ℝ → E) (ω : ℝ) (I : Set ℝ) (t₀ : ℝ) (x₀ : E)
    (x : ℝ → E) : Prop := IsSecondOrderOscSolIn univ F₁ F₂ ω I t₀ x₀ x

/-- Definitional unfolding of `Papers.arxiv_2203_16808.IsSecondOrderOscSolOn`. -/
theorem isSecondOrderOscSolOn_def (F₁ F₂ : E → ℝ → E) (ω : ℝ) (I : Set ℝ) (t₀ : ℝ) (x₀ : E)
    (x : ℝ → E) : IsSecondOrderOscSolOn F₁ F₂ ω I t₀ x₀ x =
      IsSecondOrderOscSolIn univ F₁ F₂ ω I t₀ x₀ x := rfl

/-- Characterization of `Papers.arxiv_2203_16808.IsSecondOrderOscSolOn`. -/
@[simp, grind =]
theorem isSecondOrderOscSolOn_iff {F₁ F₂ : E → ℝ → E} {ω : ℝ} {I : Set ℝ} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} : IsSecondOrderOscSolOn F₁ F₂ ω I t₀ x₀ x ↔ x t₀ = x₀ ∧ ∀ t ∈ I,
      HasDerivWithinAt x (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) I t := by
  simp [isSecondOrderOscSolOn_def]

private lemma IsSecondOrderOscSolIn.continuousOn {X : Set E} {F₁ F₂ : E → ℝ → E} {ω : ℝ}
    {I : Set ℝ} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} (hx : IsSecondOrderOscSolIn X F₁ F₂ ω I t₀ x₀ x) :
    ContinuousOn x I := fun _ ht ↦ (hx.2 _ ht).2.continuousWithinAt

private lemma IsSecondOrderOscSolIn.restrict {X : Set E} {F₁ F₂ : E → ℝ → E} {ω : ℝ}
    {I J : Set ℝ} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} (hx : IsSecondOrderOscSolIn X F₁ F₂ ω I t₀ x₀ x)
    (hJI : J ⊆ I) : IsSecondOrderOscSolIn X F₁ F₂ ω J t₀ x₀ x :=
  ⟨hx.1, fun _ ht ↦ ⟨(hx.2 _ (hJI ht)).1, (hx.2 _ (hJI ht)).2.mono hJI⟩⟩

end OscDefs

section ReducedBridge

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Papers.arxiv_2203_16808.reducedAvgField` is the specialization of
`Papers.arxiv_2203_16808.secondOrderAvgField` to
`Papers.arxiv_2203_16808.reducedTildeF1` and `Papers.arxiv_2203_16808.reducedTildeF2`. -/
theorem reducedAvgField_eq_secondOrderAvgField (φ₀ : E → F) (A : F →L[ℝ] F) (T : ℝ)
    (f₁ f₂ : E → F → ℝ → E) (g₁ : E → F → ℝ → F) : reducedAvgField φ₀ A T f₁ f₂ g₁ =
      secondOrderAvgField T (reducedTildeF1 φ₀ f₁) (reducedTildeF2 φ₀ A T f₁ f₂ g₁) := by
  ext x; rw [reducedAvgField_def, secondOrderAvgField_def]

/-- Equivalence between `Papers.arxiv_2203_16808.IsReducedSolIn` and
`Papers.arxiv_2203_16808.IsSecondOrderOscSolIn`. -/
theorem isReducedSolIn_iff_isSecondOrderOscSolIn {X : Set E} {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {g₁ : E → F → ℝ → F} {ω : ℝ} {I : Set ℝ} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} : IsReducedSolIn X φ₀ A T f₁ f₂ g₁ ω I t₀ x₀ x ↔
      IsSecondOrderOscSolIn X (reducedTildeF1 φ₀ f₁) (reducedTildeF2 φ₀ A T f₁ f₂ g₁)
        ω I t₀ x₀ x := by rw [isReducedSolIn_iff, isSecondOrderOscSolIn_iff]

/-- Equivalence between `Papers.arxiv_2203_16808.IsReducedSolOn` and
`Papers.arxiv_2203_16808.IsSecondOrderOscSolOn`. -/
@[simp, grind =]
theorem isReducedSolOn_iff_isSecondOrderOscSolOn {φ₀ : E → F} {A : F →L[ℝ] F} {T : ℝ}
    {f₁ f₂ : E → F → ℝ → E} {g₁ : E → F → ℝ → F} {ω : ℝ} {I : Set ℝ} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} : IsReducedSolOn φ₀ A T f₁ f₂ g₁ ω I t₀ x₀ x ↔
      IsSecondOrderOscSolOn (reducedTildeF1 φ₀ f₁) (reducedTildeF2 φ₀ A T f₁ f₂ g₁)
        ω I t₀ x₀ x := Iff.rfl

end ReducedBridge

/-! ### 2. Parametric Antiderivatives and Integration-by-Parts Lie Bracket Identity -/

section ParametricAntideriv

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ContDiffParam.continuous_time {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k b) (x : E) : Continuous (b x) :=
  hb.continuous.comp (continuous_const.prodMk continuous_id)

private lemma ContDiffParam.continuousOn_eval {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam k b) {y : ℝ → E} {I : Set ℝ}
    (hy : ContinuousOn y I) (ω : ℝ) : ContinuousOn (fun s ↦ b (y s) (ω * s)) I :=
  hb.continuous.comp_continuousOn (hy.prodMk (continuousOn_const.mul continuousOn_id))

omit [NormedSpace ℝ E] in
private lemma continuous_intervalIntegral_zero {G : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {b : E → ℝ → G}
    (hb : Continuous (fun q : E × ℝ ↦ b q.1 q.2)) :
    Continuous (fun q : E × ℝ ↦ ∫ s in (0 : ℝ)..q.2, b q.1 s) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, τ₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  let R : ℝ := |τ₀| + 1; have hR_pos : 0 < R := by positivity
  have hK : IsCompact (({x₀} : Set E) ×ˢ Icc (-R) R) := isCompact_singleton.prod isCompact_Icc
  let η : ℝ := ε / (2 * R); have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hd⟩ := Metric.mem_uniformity_dist.mp <| hK.uniformContinuousAt_of_continuousAt
    (uncurry b) (fun _ _ ↦ hb.continuousAt) (Metric.dist_mem_uniformity hη)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    (hb.comp (continuous_const.prodMk continuous_id)).continuousOn
  let B : ℝ := max M 0 + η + 1; have hB_pos : 0 < B := by positivity
  refine ⟨min δ₁ (min 1 (ε / (2 * B))), by positivity, fun ⟨x, τ⟩ hdist ↦ ?_⟩
  have hx_lt : dist x x₀ < δ₁ :=
    (le_max_left _ (dist τ τ₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hτ_lt1 : |τ - τ₀| < 1 := by
    simpa [Real.dist_eq] using (le_max_right (dist x x₀) _).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_ltB : |τ - τ₀| < ε / (2 * B) := by
    simpa [Real.dist_eq] using (le_max_right (dist x x₀) _).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hcont_t (y : E) : Continuous (b y) := hb.comp (continuous_const.prodMk continuous_id)
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith [abs_nonneg τ₀], hR_pos.le⟩
  have hτ₀_mem : τ₀ ∈ Icc (-R) R :=
    ⟨by dsimp [R]; linarith [neg_abs_le τ₀], by dsimp [R]; linarith [le_abs_self τ₀]⟩
  have hτ_mem : τ ∈ Icc (-R) R := by
    have := abs_lt.mp hτ_lt1
    exact ⟨by dsimp [R]; linarith [neg_abs_le τ₀], by dsimp [R]; linarith [le_abs_self τ₀]⟩
  have hclose : ∀ s ∈ Icc (-R) R, ‖b x s - b x₀ s‖ ≤ η := fun s hs ↦ by
    have hp : dist (x₀, s) (x, s) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]; exact hx_lt
    have hlt : dist (b x₀ s) (b x s) < η := hd hp ⟨mem_singleton x₀, hs⟩
    rw [dist_comm, dist_eq_norm] at hlt; exact hlt.le
  rw [dist_eq_norm, ← intervalIntegral.integral_add_adjacent_intervals
    ((hcont_t x).intervalIntegrable 0 τ₀) ((hcont_t x).intervalIntegrable τ₀ τ),
    add_sub_right_comm, ← intervalIntegral.integral_sub
    ((hcont_t x).intervalIntegrable 0 τ₀) ((hcont_t x₀).intervalIntegrable 0 τ₀)]
  have hI₁ : ‖∫ s in (0 : ℝ)..τ₀, (b x s - b x₀ s)‖ < ε / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun s hs ↦
      hclose s (uIcc_subset_Icc h0_mem hτ₀_mem (uIoc_subset_uIcc hs))
    have hlt : η * |τ₀ - 0| < η * R := by
      rw [sub_zero]; exact mul_lt_mul_of_pos_left (by dsimp [R]; linarith) hη
    have heq : η * R = ε / 2 := by dsimp [η]; field_simp [hR_pos.ne']
    linarith
  have hI₂ : ‖∫ s in τ₀..τ, b x s‖ < ε / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun s hs ↦ by
      have hsR : s ∈ Icc (-R) R := uIcc_subset_Icc hτ₀_mem hτ_mem (uIoc_subset_uIcc hs)
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add (hclose s hsR)
        ((hM s hsR).trans (le_max_left M 0))).trans (by dsimp [B]; linarith))
    have hlt : B * |τ - τ₀| < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hτ_ltB hB_pos
    have heq : B * (ε / (2 * B)) = ε / 2 := by field_simp [hB_pos.ne']
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma hasFDerivAt_intervalIntegral_zero {G : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {k : ℕ} {b : E → ℝ → G} (hb : ContDiffParam (k + 1) b)
    (x₀ : E) (τ : ℝ) : HasFDerivAt (fun x ↦ ∫ s in (0 : ℝ)..τ, b x s)
      (∫ s in (0 : ℝ)..τ, fderiv ℝ (fun y ↦ b y s) x₀) x₀ :=
  intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv Filter.univ_mem
    hb.continuous.continuousOn
    (fun t _ ↦ ((hb.contDiff t).differentiable (by simp)).differentiableOn)
    (hb.continuous_fderiv (Nat.succ_pos k)).continuousOn

/-- Integrating a `Papers.arxiv_2203_16808.ContDiffParam k` family `b : E → ℝ → G` in time from
`0` to `τ` preserves
`Papers.arxiv_2203_16808.ContDiffParam k`. -/
theorem ContDiffParam.intervalIntegral_zero {k : ℕ} :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {b : E → ℝ → G},
      ContDiffParam k b → ContDiffParam k (fun x τ ↦ ∫ s in (0 : ℝ)..τ, b x s) := by
  have hzero : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {b : E → ℝ → G}, Continuous (fun q : E × ℝ ↦ b q.1 q.2) →
      Continuous (fun q : E × ℝ ↦ iteratedFDeriv ℝ 0 (fun x ↦ ∫ s in (0 : ℝ)..q.2, b x s) q.1) := by
    intro G _ _ _ b hbc
    have hfun : (fun q : E × ℝ ↦ iteratedFDeriv ℝ 0 (fun x ↦ ∫ s in (0 : ℝ)..q.2, b x s) q.1) =
        (continuousMultilinearCurryFin0 ℝ E G).symm ∘
          (fun q : E × ℝ ↦ ∫ s in (0 : ℝ)..q.2, b q.1 s) := by ext q; simp
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp
      (continuous_intervalIntegral_zero hbc)
  induction k with
  | zero =>
    intro G _ _ _ b hb
    have hc := continuous_intervalIntegral_zero hb.continuous
    exact contDiffParam_iff.mpr
      ⟨fun τ ↦ contDiff_zero.mpr (hc.comp (continuous_id.prodMk continuous_const)),
        fun j hj ↦ Nat.le_zero.mp hj ▸ hzero hb.continuous⟩
  | succ k ih =>
    intro G _ _ _ b hb
    have hB' := ih hb.fderiv_right
    rw [contDiffParam_iff]
    refine ⟨fun τ ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
      exact ⟨_, hB'.contDiff τ, fun x ↦ hasFDerivAt_intervalIntegral_zero hb x τ⟩
    · rcases j with _ | j
      · exact hzero hb.continuous
      · let L := (continuousMultilinearCurryRightEquiv' ℝ j E G).symm
        have hfun : (fun q : E × ℝ ↦
            iteratedFDeriv ℝ (j + 1) (fun x ↦ ∫ s in (0 : ℝ)..q.2, b x s) q.1) =
            L ∘ (fun q : E × ℝ ↦ iteratedFDeriv ℝ j
              (fun x ↦ ∫ s in (0 : ℝ)..q.2, fderiv ℝ (fun y ↦ b y s) x) q.1) := by
          ext q v
          have hfn : (fun x ↦ fderiv ℝ (fun y ↦ ∫ s in (0 : ℝ)..q.2, b y s) x) =
              fun x ↦ ∫ s in (0 : ℝ)..q.2, fderiv ℝ (fun y ↦ b y s) x :=
            funext fun x ↦ (hasFDerivAt_intervalIntegral_zero hb x q.2).fderiv
          rw [iteratedFDeriv_succ_eq_comp_right, hfn]; simp [L]
        rw [hfun]
        exact L.continuous.comp (hB'.continuous_iteratedFDeriv (Nat.succ_le_succ_iff.mp hj))

end ParametricAntideriv

section LieBracketIBP

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def oscAntideriv (F₁ : E → ℝ → E) (x : E) (τ : ℝ) : E :=
  ∫ s in (0 : ℝ)..τ, F₁ x s

private noncomputable def oscEffectiveField (F₁ F₂ : E → ℝ → E) (x : E) (τ : ℝ) : E :=
  F₂ x τ - fderiv ℝ (fun w ↦ oscAntideriv F₁ w τ) x (F₁ x τ)

private lemma oscAntideriv_zero (F₁ : E → ℝ → E) (x : E) : oscAntideriv F₁ x 0 = 0 := by
  simp [oscAntideriv]

private lemma oscAntideriv_periodic {T : ℝ} {F₁ : E → ℝ → E} (hF₁ : ContDiffParam 0 F₁)
    (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ) (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0)
    (x : E) (τ : ℝ) : oscAntideriv F₁ x (τ + T) = oscAntideriv F₁ x τ := by
  have hc := hF₁.continuous_time x
  have hper : Function.Periodic (F₁ x) T := fun s ↦ hF₁_per x s
  dsimp [oscAntideriv]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 τ)
    (hc.intervalIntegrable τ (τ + T)), hper.intervalIntegral_add_eq τ 0, zero_add, hmean x,
    add_zero]

private lemma oscEffectiveField_periodic {T : ℝ} {F₁ F₂ : E → ℝ → E} (hF₁ : ContDiffParam 0 F₁)
    (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ) (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ)
    (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0) (x : E) (τ : ℝ) :
    oscEffectiveField F₁ F₂ x (τ + T) = oscEffectiveField F₁ F₂ x τ := by
  have hfn : (fun w ↦ oscAntideriv F₁ w (τ + T)) = fun w ↦ oscAntideriv F₁ w τ :=
    funext fun w ↦ oscAntideriv_periodic hF₁ hF₁_per hmean w τ
  simp only [oscEffectiveField, hfn, hF₁_per, hF₂_per]

variable [CompleteSpace E]

private lemma oscAntideriv_hasDerivAt {F₁ : E → ℝ → E} (hF₁ : ContDiffParam 0 F₁) (x : E) (τ : ℝ) :
    HasDerivAt (oscAntideriv F₁ x) (F₁ x τ) τ :=
  ((hF₁.continuous_time x).integral_hasStrictDerivAt 0 τ).hasDerivAt

private lemma contDiffParam_oscEffectiveField {F₁ F₂ : E → ℝ → E} (hF₁ : ContDiffParam 2 F₁)
    (hF₂ : ContDiffParam 1 F₂) : ContDiffParam 1 (oscEffectiveField F₁ F₂) :=
  hF₂.sub (hF₁.intervalIntegral_zero.fderiv_right.clm_apply (hF₁.of_le (by decide)))

/-- **Integration-by-parts Lie bracket formula for
`Papers.arxiv_2203_16808.secondOrderAvgField`**: when `F₁` has
`C^{2,0}` parametric regularity and zero integral over `0..T` and `F₂` has `C^{1,0}` parametric
regularity, `Papers.arxiv_2203_16808.secondOrderAvgField T F₁ F₂ x` equals
`T⁻¹ • ∫ τ in 0..T, (F₂ x τ - ∂_x (∫_0^τ F₁(·, s) ds)(x) (F₁ x τ))`. -/
theorem secondOrderAvgField_eq_integral_sub_fderiv {T : ℝ} {F₁ F₂ : E → ℝ → E}
    (hF₁ : ContDiffParam 2 F₁) (hF₂ : ContDiffParam 1 F₂)
    (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0) (x : E) :
    secondOrderAvgField T F₁ F₂ x = T⁻¹ • ∫ τ in (0 : ℝ)..T,
      (F₂ x τ - fderiv ℝ (fun w ↦ ∫ s in (0 : ℝ)..τ, F₁ w s) x (F₁ x τ)) := by
  have hU₁ : ContDiffParam 2 (oscAntideriv F₁) := hF₁.intervalIntegral_zero
  have hG : ContDiffParam 1 (oscEffectiveField F₁ F₂) := contDiffParam_oscEffectiveField hF₁ hF₂
  let A : ℝ → (E →L[ℝ] E) := fun τ ↦ fderiv ℝ (fun w ↦ oscAntideriv F₁ w τ) x
  let u : ℝ → E := oscAntideriv F₁ x
  have hDF₁_cont : Continuous (fun s : ℝ ↦ fderiv ℝ (fun w ↦ F₁ w s) x) :=
    hF₁.fderiv_right.continuous_time x
  have hA_deriv (τ : ℝ) : HasDerivAt A (fderiv ℝ (fun w ↦ F₁ w τ) x) τ := by
    have heq : A = fun r ↦ ∫ s in (0 : ℝ)..r, fderiv ℝ (fun w ↦ F₁ w s) x :=
      funext fun r ↦ (hasFDerivAt_intervalIntegral_zero (k := 1) hF₁ x r).fderiv
    rw [heq]; exact (hDF₁_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
  let H' : ℝ → E := fun τ ↦ fderiv ℝ (fun w ↦ F₁ w τ) x (u τ) + A τ (F₁ x τ)
  have hH_deriv (τ : ℝ) : HasDerivAt (fun s ↦ A s (u s)) (H' τ) τ :=
    (hA_deriv τ).clm_apply (oscAntideriv_hasDerivAt (hF₁.of_le (Nat.zero_le 2)) x τ)
  have hH'_cont : Continuous H' :=
    (hDF₁_cont.clm_apply (hU₁.continuous_time x)).add
      ((hU₁.fderiv_right.continuous_time x).clm_apply (hF₁.continuous_time x))
  have hint_H' : ∫ τ in (0 : ℝ)..T, H' τ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hH_deriv τ)
      (hH'_cont.intervalIntegrable 0 T)]
    have hu0 : u 0 = 0 := oscAntideriv_zero F₁ x
    have huT : u T = 0 := hmean x
    simp [hu0, huT]
  have hpoint (τ : ℝ) : F₂ x τ + (1 / 2 : ℝ) • VectorField.lieBracket ℝ
      (fun w ↦ ∫ τ₂ in (0 : ℝ)..τ, F₁ w τ₂) (fun w ↦ F₁ w τ) x =
      oscEffectiveField F₁ F₂ x τ + (1 / 2 : ℝ) • H' τ := by
    change F₂ x τ + (1 / 2 : ℝ) • (fderiv ℝ (fun w ↦ F₁ w τ) x (u τ) - A τ (F₁ x τ)) =
      (F₂ x τ - A τ (F₁ x τ)) + (1 / 2 : ℝ) • (fderiv ℝ (fun w ↦ F₁ w τ) x (u τ) + A τ (F₁ x τ))
    module
  have hH'2 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) • H' τ) volume 0 T :=
    (hH'_cont.intervalIntegrable 0 T).smul (1 / 2 : ℝ)
  rw [secondOrderAvgField_def, intervalIntegral.integral_congr (fun τ _ ↦ hpoint τ),
    intervalIntegral.integral_add ((hG.continuous_time x).intervalIntegrable 0 T) hH'2,
    intervalIntegral.integral_smul, hint_H', smul_zero, add_zero]
  rfl

/-- **`C¹` regularity of `Papers.arxiv_2203_16808.secondOrderAvgField`** assuming `ContDiffParam 2
F₁`,
`ContDiffParam 1 F₂`, and zero mean of `F₁` over `0..T`. -/
theorem contDiff_secondOrderAvgField {T : ℝ} {F₁ F₂ : E → ℝ → E} (hF₁ : ContDiffParam 2 F₁)
    (hF₂ : ContDiffParam 1 F₂) (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0) :
    ContDiff ℝ 1 (secondOrderAvgField T F₁ F₂) := by
  have hfn : secondOrderAvgField T F₁ F₂ =
      fun x ↦ T⁻¹ • ∫ τ in (0 : ℝ)..T, oscEffectiveField F₁ F₂ x τ :=
    funext fun x ↦ secondOrderAvgField_eq_integral_sub_fderiv hF₁ hF₂ hmean x
  rw [hfn]
  exact ((contDiffParam_oscEffectiveField hF₁ hF₂).intervalIntegral_zero.contDiff T).const_smul T⁻¹

/-- **Time-phase shift invariance of `Papers.arxiv_2203_16808.secondOrderAvgField`** under `τ ↦ τ
+ θ₀`. -/
theorem secondOrderAvgField_add_time {T : ℝ} {F₁ F₂ : E → ℝ → E} (hF₁ : ContDiffParam 2 F₁)
    (hF₂ : ContDiffParam 1 F₂) (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ)
    (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ) (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0)
    (θ₀ : ℝ) : secondOrderAvgField T (fun x τ ↦ F₁ x (τ + θ₀)) (fun x τ ↦ F₂ x (τ + θ₀)) =
      secondOrderAvgField T F₁ F₂ := by
  let F₁' : E → ℝ → E := fun x τ ↦ F₁ x (τ + θ₀)
  let F₂' : E → ℝ → E := fun x τ ↦ F₂ x (τ + θ₀)
  have hF₁' : ContDiffParam 2 F₁' := hF₁.add_time θ₀
  have hF₂' : ContDiffParam 1 F₂' := hF₂.add_time θ₀
  have hmean' (x : E) : ∫ s in (0 : ℝ)..T, F₁' x s = 0 := by
    have hper : Function.Periodic (F₁ x) T := fun s ↦ hF₁_per x s
    dsimp [F₁']
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T θ₀,
      hper.intervalIntegral_add_eq θ₀ 0, zero_add, hmean x]
  ext x
  rw [secondOrderAvgField_eq_integral_sub_fderiv hF₁' hF₂' hmean' x,
    secondOrderAvgField_eq_integral_sub_fderiv hF₁ hF₂ hmean x]
  have hU_shift (w : E) (τ : ℝ) :
      (∫ s in (0 : ℝ)..τ, F₁' w s) = oscAntideriv F₁ w (τ + θ₀) - oscAntideriv F₁ w θ₀ := by
    have hc := hF₁.continuous_time w
    dsimp [F₁', oscAntideriv]
    rw [intervalIntegral.integral_comp_add_right, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 θ₀)
        (hc.intervalIntegrable θ₀ (τ + θ₀)), add_sub_cancel_left]
  have hU_diff (τ : ℝ) : DifferentiableAt ℝ (fun w ↦ oscAntideriv F₁ w τ) x :=
    (hF₁.intervalIntegral_zero.contDiff τ).differentiable (by decide) x
  let L : E →L[ℝ] E := fderiv ℝ (fun w ↦ oscAntideriv F₁ w θ₀) x
  have hpoint (τ : ℝ) : F₂' x τ - fderiv ℝ (fun w ↦ ∫ s in (0 : ℝ)..τ, F₁' w s) x (F₁' x τ) =
      oscEffectiveField F₁ F₂ x (τ + θ₀) + L (F₁' x τ) := by
    have hfn : (fun w ↦ ∫ s in (0 : ℝ)..τ, F₁' w s) =
        (fun w ↦ oscAntideriv F₁ w (τ + θ₀)) - (fun w ↦ oscAntideriv F₁ w θ₀) :=
      funext fun w ↦ hU_shift w τ
    rw [hfn, fderiv_sub (hU_diff (τ + θ₀)) (hU_diff θ₀), sub_apply]
    dsimp [F₁', F₂', oscEffectiveField, L]; abel
  have hG_cont : Continuous (fun τ : ℝ ↦ oscEffectiveField F₁ F₂ x (τ + θ₀)) :=
    ((contDiffParam_oscEffectiveField hF₁ hF₂).add_time θ₀).continuous_time x
  have hF₁'_cont : Continuous (F₁' x) := hF₁'.continuous_time x
  have hLF₁_int : IntervalIntegrable (fun τ ↦ L (F₁' x τ)) volume 0 T :=
    (L.continuous.comp hF₁'_cont).intervalIntegrable 0 T
  have hG_per : Function.Periodic (oscEffectiveField F₁ F₂ x) T :=
    oscEffectiveField_periodic (hF₁.of_le (Nat.zero_le 2)) hF₁_per hF₂_per hmean x
  congr 1
  rw [intervalIntegral.integral_congr (fun τ _ ↦ hpoint τ),
    intervalIntegral.integral_add (hG_cont.intervalIntegrable 0 T) hLF₁_int,
    L.intervalIntegral_comp_comm (hF₁'_cont.intervalIntegrable 0 T), hmean' x, map_zero, add_zero,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm T θ₀,
    hG_per.intervalIntegral_add_eq θ₀ 0, zero_add]
  rfl

end LieBracketIBP

/-! ### 3. Near-Identity Chain Rule, Integral Grönwall, Retraction, and Uniqueness -/

section NearIdentityAndGronwall

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_inv_sqrt_smul_le {ω B : ℝ} {v : E} (hv : ‖v‖ ≤ B) :
    ‖(Real.sqrt ω)⁻¹ • v‖ ≤ B / Real.sqrt ω := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ω)), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hv (Real.sqrt_nonneg ω)

private lemma hasFDerivAt_uncurry_oscAntideriv [CompleteSpace E] {F₁ : E → ℝ → E}
    (hF₁ : ContDiffParam 2 F₁) (x₀ : E) (τ₀ : ℝ) :
    HasFDerivAt (uncurry (oscAntideriv F₁))
      ((fderiv ℝ (fun w ↦ oscAntideriv F₁ w τ₀) x₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (ContinuousLinearMap.snd ℝ E ℝ).smulRight (F₁ x₀ τ₀)) (x₀, τ₀) := by
  have hU₁ : ContDiffParam 2 (oscAntideriv F₁) := hF₁.intervalIntegral_zero
  have hslice :=
    (((hU₁.contDiff τ₀).differentiable (by decide) x₀).hasFDerivAt).comp (x₀, τ₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ) (p := (x₀, τ₀)))
  let R : E × ℝ → E := fun p ↦ ∫ s in τ₀..p.2, F₁ p.1 s
  have hR_deriv : HasFDerivAt R
      ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (F₁ x₀ τ₀)) (x₀, τ₀) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hF₁.continuous.continuousAt c hc
    filter_upwards [ball_mem_nhds (x₀, τ₀) hδ] with p hp
    rw [show R (x₀, τ₀) = 0 by simp [R], sub_zero,
      show ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (F₁ x₀ τ₀)) (p - (x₀, τ₀)) =
        ∫ s in τ₀..p.2, F₁ x₀ τ₀ by simp [intervalIntegral.integral_const],
      ← intervalIntegral.integral_sub ((hF₁.continuous_time p.1).intervalIntegrable τ₀ p.2)
        intervalIntegrable_const]
    have hbound : ∀ s ∈ uIoc τ₀ p.2, ‖F₁ p.1 s - F₁ x₀ τ₀‖ ≤ c := fun s hs ↦ by
      have hs_u := uIoc_subset_uIcc hs
      have hds : |s - τ₀| ≤ |p.2 - τ₀| := by
        rcases le_total τ₀ p.2 with hle | hle
        · rw [uIcc_of_le hle] at hs_u
          rw [abs_of_nonneg (sub_nonneg.mpr hs_u.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs_u.2]
        · rw [uIcc_of_ge hle] at hs_u
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_u.2), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs_u.1]
      have hps : dist (p.1, s) (x₀, τ₀) < δ := by
        rw [Prod.dist_eq]; exact (max_le_max le_rfl (by simpa [Real.dist_eq] using hds)).trans_lt hp
      have hlt := hd hps; rw [dist_eq_norm] at hlt; exact hlt.le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (p - (x₀, τ₀))) hc.le)
  have heq : uncurry (oscAntideriv F₁) = ((fun w ↦ oscAntideriv F₁ w τ₀) ∘ Prod.fst) + R := by
    ext ⟨x, τ⟩; exact (intervalIntegral.integral_add_adjacent_intervals
      ((hF₁.continuous_time x).intervalIntegrable 0 τ₀)
      ((hF₁.continuous_time x).intervalIntegrable τ₀ τ)).symm
  rw [heq]; exact hslice.add hR_deriv

private lemma hasDerivWithinAt_nearId [CompleteSpace E] {F₁ F₂ : E → ℝ → E}
    (hF₁ : ContDiffParam 2 F₁) {ω : ℝ} (hω : 0 < ω) {I : Set ℝ} {x : ℝ → E} {t : ℝ}
    (hx : HasDerivWithinAt x (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) I t) :
    HasDerivWithinAt (fun s ↦ x s - (Real.sqrt ω)⁻¹ • oscAntideriv F₁ (x s) (ω * s))
      (oscEffectiveField F₁ F₂ (x t) (ω * t) -
        (Real.sqrt ω)⁻¹ • fderiv ℝ (fun w ↦ oscAntideriv F₁ w (ω * t)) (x t) (F₂ (x t) (ω * t)))
      I t := by
  have hωt : HasDerivWithinAt (fun s : ℝ ↦ ω * s) ω I t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ω).hasDerivWithinAt (s := I)
  have hcomp := (hasFDerivAt_uncurry_oscAntideriv hF₁ (x t) (ω * t)).comp_hasDerivWithinAt_of_eq t
    (HasDerivWithinAt.prodMk hx hωt) rfl
  refine (hx.sub (hcomp.const_smul (Real.sqrt ω)⁻¹)).congr_deriv ?_
  have hsq : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  have hω_inv : (Real.sqrt ω)⁻¹ * ω = Real.sqrt ω := by
    nth_rw 2 [← Real.mul_self_sqrt hω.le]; field_simp [hsq]
  change Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t) -
      (Real.sqrt ω)⁻¹ • (fderiv ℝ (fun w ↦ oscAntideriv F₁ w (ω * t)) (x t)
        (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) + ω • F₁ (x t) (ω * t)) =
    F₂ (x t) (ω * t) - fderiv ℝ (fun w ↦ oscAntideriv F₁ w (ω * t)) (x t) (F₁ (x t) (ω * t)) -
      (Real.sqrt ω)⁻¹ • fderiv ℝ (fun w ↦ oscAntideriv F₁ w (ω * t)) (x t) (F₂ (x t) (ω * t))
  rw [map_add, map_smul, smul_add, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hsq, hω_inv,
    one_smul]
  abel

private lemma le_mul_exp_of_le_add_mul_integral {u : ℝ → ℝ} {a b δ K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hu_cont : ContinuousOn u (Icc a b))
    (hu_le : ∀ t ∈ Icc a b, u t ≤ δ + K * ∫ s in a..t, u s) :
    ∀ t ∈ Icc a b, u t ≤ δ * Real.exp (K * (t - a)) := by
  let u_ext : ℝ → ℝ := fun s ↦ u (projIcc a b hab s)
  have hu_ext_cont : Continuous u_ext :=
    hu_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  let W : ℝ → ℝ := fun t ↦ δ + K * ∫ s in a..t, u_ext s
  have hW_deriv (r : ℝ) : HasDerivAt W (K * u_ext r) r := by
    simpa only [add_zero] using
      (((hu_ext_cont.integral_hasStrictDerivAt a r).hasDerivAt).const_mul K).const_add δ
  have hW_eq (t : ℝ) (ht : t ∈ Icc a b) : W t = δ + K * ∫ s in a..t, u s :=
    congrArg (fun v ↦ δ + K * v) (intervalIntegral.integral_congr fun s hs ↦ by
      simp [u_ext, projIcc_of_mem hab (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs)])
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := W) (f' := fun r ↦ K * u_ext r)
    (δ := δ) (K := K) (ε := 0) (a := a) (b := b)
    (fun r _ ↦ (hW_deriv r).continuousAt.continuousWithinAt)
    (fun r _ _ hr ↦ (hW_deriv r).hasDerivWithinAt.liminf_right_slope_le hr) (by simp [W])
    (fun r hr ↦ by
      have hr_icc := Ico_subset_Icc_self hr
      rw [show u_ext r = u r by simp [u_ext, projIcc_of_mem hab hr_icc], add_zero, hW_eq r hr_icc]
      exact mul_le_mul_of_nonneg_left (hu_le r hr_icc) hK)
  exact fun t ht ↦ (by rw [hW_eq t ht]; exact hu_le t ht : u t ≤ W t).trans
    ((hgr t ht).trans_eq (gronwallBound_ε0 δ K (t - a)))

private noncomputable def retractClosedBall (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma retractClosedBall_mem {R : ℝ} (hR : 0 ≤ R) (x : E) :
    retractClosedBall R x ∈ closedBall (0 : E) R := by
  dsimp [retractClosedBall]; split_ifs with hx
  · simpa [mem_closedBall_zero_iff] using hx
  · have hx_pos : 0 < ‖x‖ := hR.trans_lt (not_le.mp hx)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']

private lemma retractClosedBall_of_mem {R : ℝ} {x : E} (hx : x ∈ closedBall (0 : E) R) :
    retractClosedBall R x = x := ite_eq_left (mem_closedBall_zero_iff.mp hx)

private lemma norm_retractClosedBall_sub_le {R : ℝ} (hR : 0 < R) (x y : E) :
    ‖retractClosedBall R x - retractClosedBall R y‖ ≤ 2 * ‖x - y‖ := by
  have hcross {u v : E} (hu : ‖u‖ ≤ R) (hv : R < ‖v‖) : ‖u - (R / ‖v‖) • v‖ ≤ 2 * ‖u - v‖ := by
    have hv_pos : 0 < ‖v‖ := hR.trans hv
    have h1 : 0 ≤ 1 - R / ‖v‖ := sub_nonneg.mpr ((div_le_one hv_pos).mpr hv.le)
    have h2 : ‖(1 - R / ‖v‖) • v‖ = ‖v‖ - R := by
      rw [norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ _ hv_pos.ne']
    have h3 : ‖v‖ - R ≤ ‖u - v‖ := by
      have := norm_sub_norm_le v u; rw [norm_sub_rev] at this; linarith
    rw [show u - (R / ‖v‖) • v = (u - v) + (1 - R / ‖v‖) • v by rw [sub_smul, one_smul]; abel]
    linarith [norm_add_le (u - v) ((1 - R / ‖v‖) • v)]
  dsimp [retractClosedBall]
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R <;> simp only [hx, hy, ↓reduceIte]
  · linarith [norm_nonneg (x - y)]
  · exact hcross hx (not_le.mp hy)
  · rw [norm_sub_rev]; simpa only [norm_sub_rev] using hcross hy (not_le.mp hx)
  · have hx_gt := not_le.mp hx; have hy_gt := not_le.mp hy
    have hx_pos : 0 < ‖x‖ := hR.trans hx_gt; have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
    have h1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hR hx_pos).le]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr hx_gt.le)
    have h2 : ‖(R / ‖x‖ - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      have hn : ‖(R / ‖x‖ - R / ‖y‖) • y‖ = (R / ‖x‖) * |‖x‖ - ‖y‖| := by
        rw [norm_smul, Real.norm_eq_abs,
          show R / ‖x‖ - R / ‖y‖ = (R / ‖x‖) * (‖y‖ - ‖x‖) / ‖y‖ by
            field_simp [hx_pos.ne', hy_pos.ne'],
          abs_div, abs_mul, abs_of_pos (div_pos hR hx_pos), abs_of_pos hy_pos,
          div_mul_cancel₀ _ hy_pos.ne', abs_sub_comm]
      rw [hn]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hx_pos).mpr hx_gt.le)).trans
        (abs_norm_sub_norm_le x y)
    rw [show (R / ‖x‖) • x - (R / ‖y‖) • y = (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y by
      rw [smul_sub, sub_smul]; abel]
    linarith [norm_add_le ((R / ‖x‖) • (x - y)) ((R / ‖x‖ - R / ‖y‖) • y)]

private lemma continuous_retractClosedBall {R : ℝ} (hR : 0 < R) :
    Continuous (retractClosedBall R : E → E) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
    simpa only [NNReal.coe_ofNat, dist_eq_norm] using norm_retractClosedBall_sub_le hR x y
  ).continuous

end NearIdentityAndGronwall

section UniquenessAndGluing

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (ht : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma icc_left_mem_nhdsWithin_Icc_of_lt {a b c t : ℝ} (ht : t < b) :
    Icc a b ∈ 𝓝[Icc a c] t :=
  mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩

private lemma icc_right_mem_nhdsWithin_Icc_of_gt {a b c t : ℝ} (ht : b < t) :
    Icc b c ∈ 𝓝[Icc a c] t :=
  mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds ht)) fun _ hs ↦ ⟨hs.2.le, hs.1.2⟩

private lemma IsSecondOrderOscSolIn.glue {X : Set E} {F₁ F₂ : E → ℝ → E} {ω a b c : ℝ} {x₀ : E}
    {x₁ x₂ : ℝ → E} (hab : a ≤ b) (hbc : b ≤ c)
    (hx₁ : IsSecondOrderOscSolIn X F₁ F₂ ω (Icc a b) a x₀ x₁)
    (hx₂ : IsSecondOrderOscSolIn X F₁ F₂ ω (Icc b c) b (x₁ b) x₂) :
    IsSecondOrderOscSolIn X F₁ F₂ ω (Icc a c) a x₀ (fun t ↦ if t ≤ b then x₁ t else x₂ t) := by
  let g : ℝ → E := fun t ↦ if t ≤ b then x₁ t else x₂ t
  have hg₁ : EqOn g x₁ (Icc a b) := fun _ ht ↦ ite_eq_left ht.2
  have hg₂ : EqOn g x₂ (Icc b c) := fun t ht ↦
    ht.1.eq_or_lt.elim (fun h ↦ by simp [g, ← h, hx₂.1]) (fun h ↦ ite_eq_right (not_le.mpr h))
  have hd₁ : ∀ t ∈ Icc a b,
      HasDerivWithinAt g (Real.sqrt ω • F₁ (g t) (ω * t) + F₂ (g t) (ω * t)) (Icc a b) t :=
    fun t ht ↦ by rw [hg₁ ht]; exact (hx₁.2 t ht).2.congr hg₁ (hg₁ ht)
  have hd₂ : ∀ t ∈ Icc b c,
      HasDerivWithinAt g (Real.sqrt ω • F₁ (g t) (ω * t) + F₂ (g t) (ω * t)) (Icc b c) t :=
    fun t ht ↦ by rw [hg₂ ht]; exact (hx₂.2 t ht).2.congr hg₂ (hg₂ ht)
  refine ⟨by simp [hab, hx₁.1], fun t ht ↦ ⟨?_, ?_⟩⟩
  · by_cases hle : t ≤ b
    · simp only [ite_eq_left hle]; exact (hx₁.2 t ⟨ht.1, hle⟩).1
    · simp only [ite_eq_right hle]; exact (hx₂.2 t ⟨(not_le.mp hle).le, ht.2⟩).1
  · rcases lt_trichotomy t b with hlt | rfl | hgt
    · exact (hd₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (icc_left_mem_nhdsWithin_Icc_of_lt hlt)
    · rw [← Icc_union_Icc_eq_Icc hab hbc]
      exact (hd₁ t ⟨hab, le_rfl⟩).union (hd₂ t ⟨le_rfl, hbc⟩)
    · exact (hd₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (icc_right_mem_nhdsWithin_Icc_of_gt hgt)

/-- **Compact-interval uniqueness for `Papers.arxiv_2203_16808.IsSecondOrderOscSolIn`** on a
proper real normed space:
any two oscillatory trajectories on `[a, b]` with `x₁ a = x₀ = x₂ a` coincide on `[a, b]`. -/
theorem IsSecondOrderOscSolIn.eqOn_Icc [ProperSpace E] {X : Set E} {T : ℝ} {F₁ F₂ : E → ℝ → E}
    (hT : 0 < T) (hF₁ : ContDiffParam 1 F₁) (hF₂ : ContDiffParam 1 F₂)
    (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ) (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ)
    {ω a b : ℝ} {x₀ : E} {x₁ x₂ : ℝ → E}
    (hx₁ : IsSecondOrderOscSolIn X F₁ F₂ ω (Icc a b) a x₀ x₁)
    (hx₂ : IsSecondOrderOscSolIn X F₁ F₂ ω (Icc a b) a x₀ x₂) : EqOn x₁ x₂ (Icc a b) := by
  let K : Set E := (x₁ '' Icc a b) ∪ (x₂ '' Icc a b)
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hx₁.continuousOn).union
    (isCompact_Icc.image_of_continuousOn hx₂.continuousOn)
  obtain ⟨L₁, _, hL₁⟩ := hF₁.periodic_exists_lipschitzOn le_rfl hT hF₁_per hK
  obtain ⟨L₂, _, hL₂⟩ := hF₂.periodic_exists_lipschitzOn le_rfl hT hF₂_per hK
  have hd_r {y : ℝ → E} (hy : IsSecondOrderOscSolIn X F₁ F₂ ω (Icc a b) a x₀ y) {s : ℝ}
      (hs : s ∈ Ico a b) :
      HasDerivWithinAt y (Real.sqrt ω • F₁ (y s) (ω * s) + F₂ (y s) (ω * s)) (Ici s) s :=
    (((hy.2 s (Ico_subset_Icc_self hs)).2).mono
      (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici_of_lt hs.2)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun s ↦ x₁ s - x₂ s) (f' := fun s ↦ (Real.sqrt ω • F₁ (x₁ s) (ω * s) + F₂ (x₁ s) (ω * s))
      - (Real.sqrt ω • F₁ (x₂ s) (ω * s) + F₂ (x₂ s) (ω * s)))
    (K := Real.sqrt ω * L₁ + L₂) (hx₁.continuousOn.sub hx₂.continuousOn)
    (fun s hs ↦ (hd_r hx₁ hs).sub (hd_r hx₂ hs)) (by simp [hx₁.1, hx₂.1]) fun s hs ↦ by
      have hs_icc := Ico_subset_Icc_self hs
      have hm₁ : x₁ s ∈ K := Or.inl ⟨s, hs_icc, rfl⟩
      have hm₂ : x₂ s ∈ K := Or.inr ⟨s, hs_icc, rfl⟩
      have h1 : Real.sqrt ω * ‖F₁ (x₁ s) (ω * s) - F₁ (x₂ s) (ω * s)‖ ≤
          Real.sqrt ω * L₁ * ‖x₁ s - x₂ s‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hL₁ (ω * s) _ hm₁ _ hm₂) (Real.sqrt_nonneg ω)
      rw [show (Real.sqrt ω • F₁ (x₁ s) (ω * s) + F₂ (x₁ s) (ω * s)) -
          (Real.sqrt ω • F₁ (x₂ s) (ω * s) + F₂ (x₂ s) (ω * s)) =
          Real.sqrt ω • (F₁ (x₁ s) (ω * s) - F₁ (x₂ s) (ω * s)) +
            (F₂ (x₁ s) (ω * s) - F₂ (x₂ s) (ω * s)) by rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ω), add_mul]
      exact add_le_add h1 (hL₂ (ω * s) _ hm₁ _ hm₂)
  exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)

/-- **Forward ray uniqueness for `Papers.arxiv_2203_16808.IsSecondOrderOscSolIn`** on `[t₀, ∞)`.
-/
theorem IsSecondOrderOscSolIn.eqOn_Ici [ProperSpace E] {X : Set E} {T : ℝ} {F₁ F₂ : E → ℝ → E}
    (hT : 0 < T) (hF₁ : ContDiffParam 1 F₁) (hF₂ : ContDiffParam 1 F₂)
    (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ) (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ)
    {ω t₀ : ℝ} {x₀ : E} {x₁ x₂ : ℝ → E}
    (hx₁ : IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x₁)
    (hx₂ : IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x₂) : EqOn x₁ x₂ (Ici t₀) := fun _ ht ↦
  IsSecondOrderOscSolIn.eqOn_Icc hT hF₁ hF₂ hF₁_per hF₂_per
    (hx₁.restrict Icc_subset_Ici_self) (hx₂.restrict Icc_subset_Ici_self) ⟨ht, le_rfl⟩

end UniquenessAndGluing

/-! ### 4. Trajectory Approximation and Global Compact Trapping -/

section AveragingEstimates

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hf'_cont : ContinuousOn f' (Icc a b)) : ∫ s in a..b, f' s = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs ↦ (hderiv s hs).continuousWithinAt)
    (fun s hs ↦ (hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hf'_cont.intervalIntegrable_of_Icc hab)

private lemma avg_bound_and_lip {G : E → ℝ → E} {T B_G L_G : ℝ} {K : Set E}
    (hG : ContDiffParam 1 G) (hT : 0 < T) (hG_bdd : ∀ x ∈ K, ∀ τ : ℝ, ‖G x τ‖ ≤ B_G)
    (hG_lip : ∀ τ : ℝ, ∀ x ∈ K, ∀ z ∈ K, ‖G x τ - G z τ‖ ≤ L_G * ‖x - z‖) :
    let barG : E → E := fun x ↦ T⁻¹ • ∫ τ in (0 : ℝ)..T, G x τ
    Continuous barG ∧ (∀ x ∈ K, ‖barG x‖ ≤ B_G) ∧
      (∀ x ∈ K, ∀ z ∈ K, ‖barG x - barG z‖ ≤ L_G * ‖x - z‖) := by
  intro barG
  refine ⟨(hG.intervalIntegral_zero.contDiff T).continuous.const_smul T⁻¹,
    fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩
  · dsimp [barG]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (C := B_G) fun τ _ ↦ hG_bdd x hx τ
    rw [sub_zero, abs_of_pos hT] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT.le)).trans_eq (by field_simp [hT.ne'])
  · dsimp [barG]; rw [← smul_sub, ← intervalIntegral.integral_sub
      ((hG.continuous_time x).intervalIntegrable 0 T)
      ((hG.continuous_time z).intervalIntegrable 0 T), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
      (C := L_G * ‖x - z‖) fun τ _ ↦ hG_lip τ x hx z hz
    rw [sub_zero, abs_of_pos hT] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT.le)).trans_eq (by field_simp [hT.ne'])

private lemma norm_oscillatory_integral_le {G : E → ℝ → E} {T B_G L_G M_y ω t₀ t : ℝ} {K : Set E}
    {y : ℝ → E} (hG : ContDiffParam 1 G) (hT : 0 < T) (hG_per : ∀ x τ, G x (τ + T) = G x τ)
    (hB_G0 : 0 ≤ B_G) (hL_G0 : 0 ≤ L_G) (hM_y0 : 0 ≤ M_y) (hω : 0 < ω) (ht : t₀ ≤ t)
    (hG_bdd : ∀ x ∈ K, ∀ τ : ℝ, ‖G x τ‖ ≤ B_G)
    (hG_lip : ∀ τ : ℝ, ∀ x ∈ K, ∀ z ∈ K, ‖G x τ - G z τ‖ ≤ L_G * ‖x - z‖)
    (hy_cont : ContinuousOn y (Icc t₀ t)) (hy_mem : ∀ s ∈ Icc t₀ t, y s ∈ K)
    (hy_lip : ∀ s₁ ∈ Icc t₀ t, ∀ s₂ ∈ Icc t₀ t, ‖y s₁ - y s₂‖ ≤ M_y * |s₁ - s₂|) :
    ‖∫ s in t₀..t, (G (y s) (ω * s) - (T⁻¹ • ∫ τ in (0 : ℝ)..T, G (y s) τ))‖ ≤
      (2 * L_G * M_y * (t - t₀) * T + 2 * B_G * T) / ω := by
  let barG : E → E := fun x ↦ T⁻¹ • ∫ τ in (0 : ℝ)..T, G x τ
  obtain ⟨hbarG_cont, hbarG_bdd, hbarG_lip⟩ := avg_bound_and_lip hG hT hG_bdd hG_lip
  let P : ℝ := T / ω; have hP_pos : 0 < P := div_pos hT hω
  have hzero_period (x : E) (a : ℝ) : ∫ s in a..(a + P), (G x (ω * s) - barG x) = 0 := by
    have hcx : Continuous (fun s ↦ G x (ω * s)) :=
      (hG.continuous_time x).comp (continuous_const.mul continuous_id)
    have hper : Function.Periodic (G x) T := fun τ ↦ hG_per x τ
    rw [intervalIntegral.integral_sub (hcx.intervalIntegrable a (a + P)) intervalIntegrable_const,
      intervalIntegral.integral_comp_mul_left (fun τ ↦ G x τ) hω.ne', mul_add,
      mul_div_cancel₀ T hω.ne', hper.intervalIntegral_add_eq (ω * a) 0, zero_add,
      intervalIntegral.integral_const]
    dsimp [barG, P]
    rw [add_sub_cancel_left, smul_smul, show (T / ω) * T⁻¹ = ω⁻¹ by field_simp [hT.ne'], sub_self]
  let φ : ℝ → E := fun s ↦ G (y s) (ω * s) - barG (y s)
  have hφ_cont : ContinuousOn φ (Icc t₀ t) :=
    (hG.continuousOn_eval hy_cont ω).sub (hbarG_cont.comp_continuousOn hy_cont)
  have hstep_bound {a : ℝ} (ha0 : t₀ ≤ a) (haP : a + P ≤ t) :
      ‖∫ s in a..(a + P), φ s‖ ≤ (2 * L_G * M_y * P) * P := by
    have hcx : Continuous (fun s ↦ G (y a) (ω * s) - barG (y a)) :=
      ((hG.continuous_time (y a)).comp (continuous_const.mul continuous_id)).sub continuous_const
    have hsub : Icc a (a + P) ⊆ Icc t₀ t := fun _ hs ↦ ⟨ha0.trans hs.1, hs.2.trans haP⟩
    rw [← sub_zero (∫ s in a..(a + P), φ s), ← hzero_period (y a) a,
      ← intervalIntegral.integral_sub
        ((hφ_cont.mono hsub).intervalIntegrable_of_Icc (le_add_of_nonneg_right hP_pos.le))
        (hcx.intervalIntegrable a (a + P))]
    have hle : ‖∫ s in a..(a + P), (φ s - (G (y a) (ω * s) - barG (y a)))‖ ≤
        (2 * L_G * M_y * P) * |a + P - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        have hs_aP : s ∈ Icc a (a + P) := by
          simpa only [uIcc_of_le (le_add_of_nonneg_right hP_pos.le)] using uIoc_subset_uIcc hs
        have hs_t := hsub hs_aP
        have ha_t : a ∈ Icc t₀ t := ⟨ha0, (le_add_of_nonneg_right hP_pos.le).trans haP⟩
        have hyd : ‖y s - y a‖ ≤ M_y * P := (hy_lip s hs_t a ha_t).trans
          (mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg (sub_nonneg.mpr hs_aP.1)]; linarith [hs_aP.2]) hM_y0)
        have hrew : φ s - (G (y a) (ω * s) - barG (y a)) =
            (G (y s) (ω * s) - G (y a) (ω * s)) - (barG (y s) - barG (y a)) := by dsimp [φ]; abel
        rw [hrew]
        have h1 := hG_lip (ω * s) (y s) (hy_mem s hs_t) (y a) (hy_mem a ha_t)
        have h2 := hbarG_lip (y s) (hy_mem s hs_t) (y a) (hy_mem a ha_t)
        linarith [norm_sub_le (G (y s) (ω * s) - G (y a) (ω * s)) (barG (y s) - barG (y a)),
          mul_le_mul_of_nonneg_left hyd hL_G0]
    simpa only [add_sub_cancel_left, abs_of_pos hP_pos] using hle
  let sk : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * P
  have hsk_ind : ∀ n : ℕ, sk n ≤ t →
      ‖∫ s in t₀..(sk n), φ s‖ ≤ (n : ℝ) * ((2 * L_G * M_y * P) * P) := by
    intro n; induction n with
    | zero => intro _; simp [sk]
    | succ n ih =>
      intro hn1
      have hn0 : t₀ ≤ sk n := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hP_pos.le)
      have hsucc : sk (n + 1) = sk n + P := by dsimp [sk]; push_cast; ring
      have hn_le : sk n ≤ t := by linarith [hP_pos]
      have hsub_n : Icc (sk n) (sk (n + 1)) ⊆ Icc t₀ t :=
        fun _ hs ↦ ⟨hn0.trans hs.1, hs.2.trans hn1⟩
      have hle_succ : sk n ≤ sk (n + 1) := by rw [hsucc]; linarith
      have hstep_n : ‖∫ s in (sk n)..(sk (n + 1)), φ s‖ ≤ (2 * L_G * M_y * P) * P := by
        rw [hsucc] at hn1 ⊢; exact hstep_bound hn0 hn1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hφ_cont.mono (Icc_subset_Icc_right hn_le)).intervalIntegrable_of_Icc hn0)
        ((hφ_cont.mono hsub_n).intervalIntegrable_of_Icc hle_succ)]
      exact (norm_add_le _ _).trans ((add_le_add (ih hn_le) hstep_n).trans_eq
        (by push_cast; ring))
  let N : ℕ := ⌊(t - t₀) / P⌋₊
  have hN_le : (N : ℝ) * P ≤ t - t₀ := by
    have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hP_pos.le))
      hP_pos.le
    rwa [div_mul_cancel₀ _ hP_pos.ne'] at this
  have hskN_le : sk N ≤ t := by dsimp [sk]; linarith
  have hskN_ge : t₀ ≤ sk N := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) hP_pos.le)
  have hrem_lt : t - sk N ≤ P := by
    have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t - t₀) / P)) hP_pos
    rw [div_mul_cancel₀ _ hP_pos.ne'] at hlt; dsimp [sk]; linarith
  have hrem_bound : ‖∫ s in (sk N)..t, φ s‖ ≤ 2 * B_G * P := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := sk N) (b := t)
      (C := 2 * B_G) fun s hs ↦ by
        rw [uIoc_of_le hskN_le] at hs
        have hs_icc : s ∈ Icc t₀ t := ⟨hskN_ge.trans hs.1.le, hs.2⟩
        linarith [norm_sub_le (G (y s) (ω * s)) (barG (y s)),
          hG_bdd (y s) (hy_mem s hs_icc) (ω * s), hbarG_bdd (y s) (hy_mem s hs_icc)]
    rw [abs_of_nonneg (sub_nonneg.mpr hskN_le)] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hrem_lt (by positivity))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hφ_cont.mono (Icc_subset_Icc_right hskN_le)).intervalIntegrable_of_Icc hskN_ge)
    ((hφ_cont.mono (Icc_subset_Icc_left hskN_ge)).intervalIntegrable_of_Icc hskN_le)]
  calc ‖(∫ s in t₀..(sk N), φ s) + ∫ s in (sk N)..t, φ s‖
      ≤ (N : ℝ) * ((2 * L_G * M_y * P) * P) + 2 * B_G * P :=
        (norm_add_le _ _).trans (add_le_add (hsk_ind N hskN_le) hrem_bound)
    _ = ((N : ℝ) * P) * (2 * L_G * M_y * P) + 2 * B_G * P := by ring
    _ ≤ (t - t₀) * (2 * L_G * M_y * P) + 2 * B_G * P :=
        add_le_add (mul_le_mul_of_nonneg_right hN_le (by positivity)) le_rfl
    _ = (2 * L_G * M_y * (t - t₀) * T + 2 * B_G * T) / ω := by
        dsimp [P]; field_simp [hω.ne']

private lemma norm_sub_le_of_confined_tube {X K_tube : Set E} {T t_f : ℝ} {F₁ F₂ : E → ℝ → E}
    (hT : 0 < T) (ht_f : 0 < t_f) (hF₁ : ContDiffParam 2 F₁) (hF₂ : ContDiffParam 1 F₂)
    (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ) (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ)
    (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0)
    {B_U₁ B_R B_G L_G : ℝ} (hBU0 : 0 ≤ B_U₁) (hBR0 : 0 ≤ B_R) (hBG0 : 0 ≤ B_G) (hLG0 : 0 ≤ L_G)
    (hBU : ∀ x ∈ K_tube, ∀ τ : ℝ, ‖oscAntideriv F₁ x τ‖ ≤ B_U₁)
    (hBR : ∀ x ∈ K_tube, ∀ τ : ℝ, ‖fderiv ℝ (fun w ↦ oscAntideriv F₁ w τ) x (F₂ x τ)‖ ≤ B_R)
    (hBG : ∀ x ∈ K_tube, ∀ τ : ℝ, ‖oscEffectiveField F₁ F₂ x τ‖ ≤ B_G)
    (hLG : ∀ τ : ℝ, ∀ x ∈ K_tube, ∀ y ∈ K_tube,
      ‖oscEffectiveField F₁ F₂ x τ - oscEffectiveField F₁ F₂ y τ‖ ≤ L_G * ‖x - y‖)
    {ω t₀ t₁ : ℝ} (hω1 : 1 ≤ ω) (ht₀₁ : t₀ ≤ t₁) (ht₁_tf : t₁ ≤ t₀ + t_f)
    {x₀ : E} {x x_bar : ℝ → E} (hx_init : x t₀ = x₀) (hx_tube : ∀ s ∈ Icc t₀ t₁, x s ∈ K_tube)
    (hx_deriv : ∀ s ∈ Icc t₀ t₁,
      HasDerivWithinAt x (Real.sqrt ω • F₁ (x s) (ω * s) + F₂ (x s) (ω * s)) (Icc t₀ t₁) s)
    (hxbar : IsAutForwardSolOn (secondOrderAvgField T F₁ F₂) X t₀ x₀ x_bar)
    (hxbar_tube : ∀ s ∈ Icc t₀ t₁, x_bar s ∈ K_tube) :
    ∀ t ∈ Icc t₀ t₁, ‖x t - x_bar t‖ ≤
      ((B_U₁ + B_R * t_f + (2 * L_G * B_G * t_f * T + 2 * B_G * T) + L_G * B_U₁ * t_f) *
        Real.exp (L_G * t_f) + B_U₁) / Real.sqrt ω := by
  have hω : 0 < ω := zero_lt_one.trans_le hω1
  have hsq_pos : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hsq_le_ω : Real.sqrt ω ≤ ω :=
    (one_mul (Real.sqrt ω)).symm.trans_le ((mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hω1)
      hsq_pos.le).trans_eq (Real.mul_self_sqrt hω.le))
  let G := oscEffectiveField F₁ F₂; let U₁ := oscAntideriv F₁
  let barG := secondOrderAvgField T F₁ F₂
  have hG : ContDiffParam 1 G := contDiffParam_oscEffectiveField hF₁ hF₂
  have hU₁ : ContDiffParam 2 U₁ := hF₁.intervalIntegral_zero
  have hG_per := oscEffectiveField_periodic (hF₁.of_le (Nat.zero_le 2)) hF₁_per hF₂_per hmean
  have hbarG_eq : barG = fun w ↦ T⁻¹ • ∫ τ in (0 : ℝ)..T, G w τ :=
    funext fun w ↦ secondOrderAvgField_eq_integral_sub_fderiv hF₁ hF₂ hmean w
  obtain ⟨hbarG_cont', hbarG_bdd', _⟩ := avg_bound_and_lip hG hT hBG hLG
  have hbarG_cont : Continuous barG := hbarG_eq ▸ hbarG_cont'
  have hbarG_bdd : ∀ w ∈ K_tube, ‖barG w‖ ≤ B_G := hbarG_eq ▸ hbarG_bdd'
  have hx_cont : ContinuousOn x (Icc t₀ t₁) := fun s hs ↦ (hx_deriv s hs).continuousWithinAt
  have hxbar_cont : ContinuousOn x_bar (Icc t₀ t₁) := hxbar.continuousOn.mono Icc_subset_Ici_self
  have hxbar_lip : ∀ s₁ ∈ Icc t₀ t₁, ∀ s₂ ∈ Icc t₀ t₁, ‖x_bar s₁ - x_bar s₂‖ ≤ B_G * |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ ↦ by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc t₀ t₁) (fun r hr ↦ (hxbar.hasDerivWithinAt hr.1).mono Icc_subset_Ici_self)
        (fun r hr ↦ hbarG_bdd (x_bar r) (hxbar_tube r hr)) (convex_Icc t₀ t₁) hs₂ hs₁
  let η : ℝ → E := fun s ↦ x s - (Real.sqrt ω)⁻¹ • U₁ (x s) (ω * s)
  let u : ℝ → ℝ := fun s ↦ ‖η s - x_bar s‖
  have hu_cont : ContinuousOn u (Icc t₀ t₁) := continuous_norm.comp_continuousOn <|
    (hx_cont.sub ((hU₁.continuousOn_eval hx_cont ω).const_smul (Real.sqrt ω)⁻¹)).sub hxbar_cont
  let R_term : E → ℝ → E := fun w τ ↦ fderiv ℝ (fun z ↦ U₁ z τ) w (F₂ w τ)
  have hR_param : ContDiffParam 1 R_term := hU₁.fderiv_right.clm_apply hF₂
  let C_num : ℝ := B_U₁ + B_R * t_f + (2 * L_G * B_G * t_f * T + 2 * B_G * T) + L_G * B_U₁ * t_f
  have hu_ineq : ∀ t ∈ Icc t₀ t₁, u t ≤ C_num / Real.sqrt ω + L_G * ∫ s in t₀..t, u s := by
    intro t ht
    have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
    have htf_le : t - t₀ ≤ t_f := by linarith [ht.2, ht₁_tf]
    let d₁ : ℝ → E := fun s ↦ G (x s) (ω * s) - G (x_bar s) (ω * s)
    let d₂ : ℝ → E := fun s ↦ G (x_bar s) (ω * s) - barG (x_bar s)
    let d₃ : ℝ → E := fun s ↦ (Real.sqrt ω)⁻¹ • R_term (x s) (ω * s)
    have hd₁_c : ContinuousOn d₁ (Icc t₀ t) :=
      (hG.continuousOn_eval (hx_cont.mono hsub) ω).sub
        (hG.continuousOn_eval (hxbar_cont.mono hsub) ω)
    have hd₂_c : ContinuousOn d₂ (Icc t₀ t) :=
      (hG.continuousOn_eval (hxbar_cont.mono hsub) ω).sub
        (hbarG_cont.comp_continuousOn (hxbar_cont.mono hsub))
    have hd₃_c : ContinuousOn d₃ (Icc t₀ t) :=
      (hR_param.continuousOn_eval (hx_cont.mono hsub) ω).const_smul (Real.sqrt ω)⁻¹
    have hftc : (η t - x_bar t) - (η t₀ - x_bar t₀) =
        (∫ s in t₀..t, d₁ s) + (∫ s in t₀..t, d₂ s) - ∫ s in t₀..t, d₃ s := by
      have hi₁ := hd₁_c.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hi₂ := hd₂_c.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hi₃ := hd₃_c.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hraw : ∫ s in t₀..t, (d₁ s + d₂ s - d₃ s) = (η t - x_bar t) - (η t₀ - x_bar t₀) := by
        refine integral_eq_sub_of_hasDerivWithinAt_Icc (f := fun s ↦ η s - x_bar s)
          (f' := fun s ↦ d₁ s + d₂ s - d₃ s) ht.1 (fun s hs ↦ ?_)
          ((hd₁_c.add hd₂_c).sub hd₃_c)
        refine ((hasDerivWithinAt_nearId hF₁ hω ((hx_deriv s (hsub hs)).mono hsub)).sub
          ((hxbar.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self)).congr_deriv ?_
        dsimp [d₁, d₂, d₃, G, U₁, barG, R_term]; abel
      rw [intervalIntegral.integral_sub (hi₁.add hi₂) hi₃,
        intervalIntegral.integral_add hi₁ hi₂] at hraw
      exact hraw.symm
    have hinit_norm : ‖η t₀ - x_bar t₀‖ ≤ B_U₁ / Real.sqrt ω := by
      rw [show η t₀ - x_bar t₀ = -((Real.sqrt ω)⁻¹ • U₁ x₀ (ω * t₀)) by
        dsimp [η]; rw [hx_init, hxbar.init]; abel, norm_neg]
      exact norm_inv_sqrt_smul_le (hBU x₀ (hx_init ▸ hx_tube t₀ ⟨le_rfl, ht₀₁⟩) (ω * t₀))
    have hI₃ : ‖∫ s in t₀..t, d₃ s‖ ≤ (B_R * t_f) / Real.sqrt ω := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := d₃) (a := t₀) (b := t)
        (C := B_R / Real.sqrt ω) fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs
          exact norm_inv_sqrt_smul_le (hBR _ (hx_tube s (hsub ⟨hs.1.le, hs.2⟩)) _)
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left htf_le (div_nonneg hBR0 hsq_pos.le)).trans_eq
        (by ring))
    have hI₂ : ‖∫ s in t₀..t, d₂ s‖ ≤ (2 * L_G * B_G * t_f * T + 2 * B_G * T) / Real.sqrt ω := by
      rw [show (∫ s in t₀..t, d₂ s) = ∫ s in t₀..t,
        (G (x_bar s) (ω * s) - (T⁻¹ • ∫ τ in (0 : ℝ)..T, G (x_bar s) τ)) from
        intervalIntegral.integral_congr fun s _ ↦ by simp [d₂, hbarG_eq]]
      exact (norm_oscillatory_integral_le hG hT hG_per hBG0 hLG0 hBG0 hω ht.1 hBG hLG
        (hxbar_cont.mono hsub) (fun s hs ↦ hxbar_tube s (hsub hs))
        (fun s₁ hs₁ s₂ hs₂ ↦ hxbar_lip s₁ (hsub hs₁) s₂ (hsub hs₂))).trans
          ((by gcongr : (2 * L_G * B_G * (t - t₀) * T + 2 * B_G * T) / ω ≤
            (2 * L_G * B_G * t_f * T + 2 * B_G * T) / ω).trans
            (div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_le_ω))
    have hI₁ : ‖∫ s in t₀..t, d₁ s‖ ≤
        L_G * (∫ s in t₀..t, u s) + (L_G * B_U₁ * t_f) / Real.sqrt ω := by
      have hu_int : IntervalIntegrable u volume t₀ t :=
        (hu_cont.mono hsub).intervalIntegrable_of_Icc ht.1
      let maj : ℝ → ℝ := fun s ↦ L_G * u s + L_G * B_U₁ / Real.sqrt ω
      have hle := intervalIntegral.norm_integral_le_of_norm_le (g := maj) ht.1
        (Eventually.of_forall fun s hs ↦ by
          have hs_icc := hsub ⟨hs.1.le, hs.2⟩
          have hxd : ‖x s - x_bar s‖ ≤ u s + B_U₁ / Real.sqrt ω := by
            rw [show x s - x_bar s = (η s - x_bar s) + (Real.sqrt ω)⁻¹ • U₁ (x s) (ω * s) by
              dsimp [η]; abel]
            exact (norm_add_le _ _).trans
              (add_le_add le_rfl (norm_inv_sqrt_smul_le (hBU _ (hx_tube s hs_icc) _)))
          exact (hLG (ω * s) _ (hx_tube s hs_icc) _ (hxbar_tube s hs_icc)).trans
            ((mul_le_mul_of_nonneg_left hxd hLG0).trans_eq (by dsimp [maj]; ring)))
        ((hu_int.const_mul L_G).add intervalIntegrable_const)
      dsimp [maj] at hle
      rw [intervalIntegral.integral_add (hu_int.const_mul L_G) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
      exact hle.trans ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_right htf_le (by positivity))).trans_eq (by ring))
    have htri : u t ≤ ‖η t₀ - x_bar t₀‖ + ‖∫ s in t₀..t, d₁ s‖ +
        ‖∫ s in t₀..t, d₂ s‖ + ‖∫ s in t₀..t, d₃ s‖ := by
      dsimp [u]
      rw [show η t - x_bar t = (η t₀ - x_bar t₀) +
        ((∫ s in t₀..t, d₁ s) + (∫ s in t₀..t, d₂ s) - ∫ s in t₀..t, d₃ s) by rw [← hftc]; abel]
      linarith [norm_add_le (η t₀ - x_bar t₀)
        ((∫ s in t₀..t, d₁ s) + (∫ s in t₀..t, d₂ s) - ∫ s in t₀..t, d₃ s),
        norm_sub_le ((∫ s in t₀..t, d₁ s) + ∫ s in t₀..t, d₂ s) (∫ s in t₀..t, d₃ s),
        norm_add_le (∫ s in t₀..t, d₁ s) (∫ s in t₀..t, d₂ s)]
    have hC_split : B_U₁ / Real.sqrt ω + (L_G * B_U₁ * t_f) / Real.sqrt ω +
        (2 * L_G * B_G * t_f * T + 2 * B_G * T) / Real.sqrt ω + (B_R * t_f) / Real.sqrt ω =
        C_num / Real.sqrt ω := by dsimp [C_num]; ring
    linarith
  have hu_gr := le_mul_exp_of_le_add_mul_integral ht₀₁ hLG0 hu_cont hu_ineq
  intro t ht
  have hexp_le : Real.exp (L_G * (t - t₀)) ≤ Real.exp (L_G * t_f) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, ht₁_tf]) hLG0)
  rw [show x t - x_bar t = (η t - x_bar t) + (Real.sqrt ω)⁻¹ • U₁ (x t) (ω * t) by dsimp [η]; abel]
  calc ‖(η t - x_bar t) + (Real.sqrt ω)⁻¹ • U₁ (x t) (ω * t)‖
      ≤ (C_num / Real.sqrt ω) * Real.exp (L_G * (t - t₀)) + B_U₁ / Real.sqrt ω :=
        (norm_add_le _ _).trans
          (add_le_add (hu_gr t ht) (norm_inv_sqrt_smul_le (hBU _ (hx_tube t ht) _)))
    _ ≤ (C_num / Real.sqrt ω) * Real.exp (L_G * t_f) + B_U₁ / Real.sqrt ω :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (by positivity) hsq_pos.le))
          le_rfl
    _ = (C_num * Real.exp (L_G * t_f) + B_U₁) / Real.sqrt ω := by ring

private lemma exists_retracted_osc_flow {F₁ F₂ : E → ℝ → E}
    (hF₁ : ContDiffParam 2 F₁) (hF₂ : ContDiffParam 1 F₂)
    {R_big L₁ L₂ ω t₀ t_f : ℝ} (hR_big : 0 < R_big) (hL₁0 : 0 ≤ L₁) (hL₂0 : 0 ≤ L₂)
    (ht_f : 0 < t_f)
    (hL₁ : ∀ τ : ℝ, ∀ x ∈ closedBall (0 : E) R_big, ∀ y ∈ closedBall (0 : E) R_big,
      ‖F₁ x τ - F₁ y τ‖ ≤ L₁ * ‖x - y‖)
    (hL₂ : ∀ τ : ℝ, ∀ x ∈ closedBall (0 : E) R_big, ∀ y ∈ closedBall (0 : E) R_big,
      ‖F₂ x τ - F₂ y τ‖ ≤ L₂ * ‖x - y‖) (x₀ : E) :
    ∃ x_cand : ℝ → E, x_cand t₀ = x₀ ∧ ContinuousOn x_cand (Icc t₀ (t₀ + t_f)) ∧
      ∀ t₁ ∈ Icc t₀ (t₀ + t_f), (∀ s ∈ Icc t₀ t₁, x_cand s ∈ closedBall (0 : E) R_big) →
        ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt x_cand
          (Real.sqrt ω • F₁ (x_cand s) (ω * s) + F₂ (x_cand s) (ω * s)) (Icc t₀ t₁) s := by
  let V : ℝ → E → E := fun s x ↦ Real.sqrt ω • F₁ x (ω * s) + F₂ x (ω * s)
  let V_cut : ℝ → E → E := fun s x ↦ V s (retractClosedBall R_big x)
  have hV_cont : Continuous (uncurry V) :=
    ((hF₁.continuous.comp (continuous_snd.prodMk (continuous_const.mul continuous_fst))).const_smul
      (Real.sqrt ω)).add
      (hF₂.continuous.comp (continuous_snd.prodMk (continuous_const.mul continuous_fst)))
  have hV_cut_cont : ContinuousOn (uncurry V_cut) (Icc t₀ (t₀ + t_f) ×ˢ univ) :=
    (hV_cont.comp (continuous_fst.prodMk
      ((continuous_retractClosedBall hR_big).comp continuous_snd))).continuousOn
  let K_lip : ℝ := 2 * (Real.sqrt ω * L₁ + L₂)
  have hV_cut_lip : ∀ s ∈ Icc t₀ (t₀ + t_f), ∀ x y, ‖V_cut s x - V_cut s y‖ ≤ K_lip * ‖x - y‖ :=
    fun s _ x y ↦ by
      let rx := retractClosedBall R_big x; let ry := retractClosedBall R_big y
      have hrx := retractClosedBall_mem hR_big.le x; have hry := retractClosedBall_mem hR_big.le y
      calc ‖V s rx - V s ry‖
          ≤ Real.sqrt ω * (L₁ * ‖rx - ry‖) + L₂ * ‖rx - ry‖ := by
            rw [show V s rx - V s ry = Real.sqrt ω • (F₁ rx (ω * s) - F₁ ry (ω * s)) +
              (F₂ rx (ω * s) - F₂ ry (ω * s)) by dsimp [V]; rw [smul_sub]; abel]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ω)]
            exact add_le_add (mul_le_mul_of_nonneg_left (hL₁ (ω * s) rx hrx ry hry)
              (Real.sqrt_nonneg ω)) (hL₂ (ω * s) rx hrx ry hry)
        _ ≤ K_lip * ‖x - y‖ := by
            rw [show Real.sqrt ω * (L₁ * ‖rx - ry‖) + L₂ * ‖rx - ry‖ =
              (Real.sqrt ω * L₁ + L₂) * ‖rx - ry‖ by ring,
              show K_lip * ‖x - y‖ = (Real.sqrt ω * L₁ + L₂) * (2 * ‖x - y‖) by dsimp [K_lip]; ring]
            exact mul_le_mul_of_nonneg_left (norm_retractClosedBall_sub_le hR_big x y)
              (by positivity)
  have ht₀_mem : t₀ ∈ Icc t₀ (t₀ + t_f) := ⟨le_rfl, le_add_of_nonneg_right ht_f.le⟩
  refine ⟨nonautFlow V_cut t₀ (t₀ + t_f) t₀ x₀, nonautFlow_init V_cut ht₀_mem x₀,
    continuousOn_nonautFlow ht₀_mem hV_cut_cont hV_cut_lip x₀, fun t₁ ht₁ htube s hs ↦ ?_⟩
  simpa only [V_cut, V, retractClosedBall_of_mem (htube s hs)] using
    (hasDerivWithinAt_nonautFlow ht₀_mem hV_cut_cont hV_cut_lip x₀
      ⟨hs.1, hs.2.trans ht₁.2⟩).mono (Icc_subset_Icc_right ht₁.2)

end AveragingEstimates

section MainTheorems

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Second-Order Periodic Averaging Trajectory Approximation on a Closed Invariant Set**:
for `x'(t) = √ω • F₁(x(t), ω * t) + F₂(x(t), ω * t)` on a closed locally invariant subset `X ⊆ E`
of a proper real normed space (`F₁ ∈ C^{2,0}` zero-mean `T`-periodic, `F₂ ∈ C^{1,0}` `T`-periodic),
if compact `S ⊆ X` is GUAS on `X` for `Papers.arxiv_2203_16808.secondOrderAvgField T F₁ F₂`, then
for every bounded
`B_x ⊆ E`, `t_f > 0`, and `D > 0`, there exists `ω_star > 0` such that for all `ω > ω_star`,
`t₀ ∈ ℝ`, and `x₀ ∈ X ∩ B_x`, a unique solution `x_tilde` exists on `[t₀, t₀ + t_f]` in `X` and
satisfies `‖x_tilde t - x_bar t‖ < D`. -/
theorem secondOrderAvg_trajectory_approx_on {X S : Set E} {T : ℝ} {F₁ F₂ : E → ℝ → E}
    (hX : IsClosed X) (hS_comp : IsCompact S) (hT : 0 < T) (hF₁ : ContDiffParam 2 F₁)
    (hF₂ : ContDiffParam 1 F₂) (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ)
    (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ) (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0)
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, x a ∈ X → (∀ t ∈ Icc a b,
      HasDerivWithinAt x (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hguas : IsAutGUASOn (secondOrderAvgField T F₁ F₂) X S) {B_x : Set E}
    (hB_x : Bornology.IsBounded B_x) {t_f D : ℝ} (ht_f : 0 < t_f) (hD : 0 < D) :
    ∃ ω_star > (0 : ℝ), ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ B_x,
      (∃ x_tilde : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde) ∧
      (∀ x₁ x₂ : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x₁ →
        IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x₂ →
        EqOn x₁ x₂ (Icc t₀ (t₀ + t_f))) ∧
      (∀ x_tilde x_bar : ℝ → E,
        IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde →
        IsAutForwardSolOn (secondOrderAvgField T F₁ F₂) X t₀ x₀ x_bar →
        ∀ t ∈ Icc t₀ (t₀ + t_f), ‖x_tilde t - x_bar t‖ < D) := by
  obtain ⟨⟨s₀, hs₀⟩, _, hwell, _, hbdd, _⟩ := isAutGUASOn_iff.mp hguas
  obtain ⟨r₀, hr₀⟩ := hB_x.subset_closedBall s₀
  let δ₀ : ℝ := max r₀ 0 + 1
  have hB_sub_thick : B_x ⊆ thickening δ₀ S := fun x hx ↦ Metric.mem_thickening_iff.mpr
    ⟨s₀, hs₀, (mem_closedBall.mp (hr₀ hx)).trans_lt (by dsimp [δ₀]; linarith [le_max_left r₀ 0])⟩
  obtain ⟨ε₀, _, hε₀_prop⟩ := hbdd δ₀ (by dsimp [δ₀]; positivity)
  let K₀ : Set E := X ∩ cthickening ε₀ S
  have hK₀_comp : IsCompact K₀ :=
    (hS_comp.cthickening).of_isClosed_subset (hX.inter isClosed_cthickening) inter_subset_right
  obtain ⟨R₀_raw, hR₀_raw⟩ := hK₀_comp.isBounded.subset_closedBall (0 : E)
  let R₀ : ℝ := max R₀_raw 0; let R_big : ℝ := R₀ + D + 1
  have hR_big_pos : 0 < R_big := by dsimp [R_big, R₀]; positivity
  let K_tube : Set E := closedBall (0 : E) R_big
  have hK_tube_comp : IsCompact K_tube := isCompact_closedBall 0 R_big
  have hK₀_norm : ∀ y ∈ K₀, ‖y‖ ≤ R₀ := fun y hy ↦
    (mem_closedBall_zero_iff.mp (hR₀_raw hy)).trans (le_max_left R₀_raw 0)
  have hK₀_sub : K₀ ⊆ K_tube := fun y hy ↦
    mem_closedBall_zero_iff.mpr ((hK₀_norm y hy).trans (by dsimp [R_big]; linarith))
  have hU₁ : ContDiffParam 2 (oscAntideriv F₁) := hF₁.intervalIntegral_zero
  have hU₁_per := oscAntideriv_periodic (hF₁.of_le (Nat.zero_le 2)) hF₁_per hmean
  have hG : ContDiffParam 1 (oscEffectiveField F₁ F₂) := contDiffParam_oscEffectiveField hF₁ hF₂
  have hG_per := oscEffectiveField_periodic (hF₁.of_le (Nat.zero_le 2)) hF₁_per hF₂_per hmean
  have hR_per : ∀ x τ, fderiv ℝ (fun w ↦ oscAntideriv F₁ w (τ + T)) x (F₂ x (τ + T)) =
      fderiv ℝ (fun w ↦ oscAntideriv F₁ w τ) x (F₂ x τ) := fun x τ ↦ by
    rw [show (fun w ↦ oscAntideriv F₁ w (τ + T)) = fun w ↦ oscAntideriv F₁ w τ from
      funext fun w ↦ hU₁_per w τ, hF₂_per]
  obtain ⟨B_U₁, hBU0, hBU⟩ := hU₁.periodic_exists_norm_le hT hU₁_per hK_tube_comp
  obtain ⟨B_R, hBR0, hBR⟩ := (hU₁.fderiv_right.clm_apply hF₂).periodic_exists_norm_le
    hT hR_per hK_tube_comp
  obtain ⟨B_G, hBG0, hBG⟩ := hG.periodic_exists_norm_le hT hG_per hK_tube_comp
  obtain ⟨L_G, hLG0, hLG⟩ := hG.periodic_exists_lipschitz_closedBall le_rfl hT hG_per 0 R_big
  obtain ⟨L₁, hL₁0, hL₁⟩ := (hF₁.of_le (by decide : 1 ≤ 2)).periodic_exists_lipschitz_closedBall
    le_rfl hT hF₁_per 0 R_big
  obtain ⟨L₂, hL₂0, hL₂⟩ := hF₂.periodic_exists_lipschitz_closedBall le_rfl hT hF₂_per 0 R_big
  let C_tot : ℝ :=
    (B_U₁ + B_R * t_f + (2 * L_G * B_G * t_f * T + 2 * B_G * T) + L_G * B_U₁ * t_f) *
      Real.exp (L_G * t_f) + B_U₁ + 1
  let ω_star : ℝ := max 1 ((2 * C_tot / D) ^ 2)
  refine ⟨ω_star, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ω hω t₀ x₀ hx₀ ↦ ?_⟩
  have hω1 : 1 ≤ ω := (le_max_left _ _).trans hω.le
  have hω_pos : 0 < ω := zero_lt_one.trans_le hω1
  have herr_lt_half : C_tot / Real.sqrt ω < D / 2 := by
    have hsq_gt : 2 * C_tot / D < Real.sqrt ω := by
      simpa only [Real.sqrt_sq (by dsimp [C_tot]; positivity : 0 ≤ 2 * C_tot / D)] using
        Real.sqrt_lt_sqrt (by positivity) ((le_max_right _ _).trans_lt hω)
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hω_pos)]; linarith [(div_lt_iff₀ hD).mp hsq_gt]
  obtain ⟨⟨x_bar₀, hx_bar₀⟩, hbar_uniq⟩ := hwell t₀ x₀ hx₀.1
  have hxbar₀_K₀ : ∀ s ≥ t₀, x_bar₀ s ∈ K₀ := fun s hs ↦
    ⟨hx_bar₀.mem hs, thickening_subset_cthickening ε₀ S
      (hε₀_prop t₀ x₀ ⟨hx₀.1, hB_sub_thick hx₀.2⟩ x_bar₀ hx_bar₀ s hs)⟩
  obtain ⟨x_cand, hcand_init, hcand_cont, hcand_ode⟩ :=
    exists_retracted_osc_flow hF₁ hF₂ hR_big_pos hL₁0 hL₂0 ht_f hL₁ hL₂ x₀ (ω := ω) (t₀ := t₀)
  have hcand_approx : ∀ t ∈ Icc t₀ (t₀ + t_f), ‖x_cand t - x_bar₀ t‖ < D := by
    by_contra hnot; push Not at hnot
    let E_bad : Set ℝ := {t ∈ Icc t₀ (t₀ + t_f) | D ≤ ‖x_cand t - x_bar₀ t‖}
    have hbad_bdd : BddBelow E_bad := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    have hbad_closed : IsClosed E_bad := (continuous_norm.comp_continuousOn
      (hcand_cont.sub (hx_bar₀.continuousOn.mono Icc_subset_Ici_self))
      ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sInf E_bad
    have ht₁_mem : t₁ ∈ E_bad := hbad_closed.csInf_mem hnot hbad_bdd
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
      have := (heq ▸ ht₁_mem).2
      rw [hcand_init, hx_bar₀.init, sub_self, norm_zero] at this; linarith
    have hcand_tube : ∀ s ∈ Icc t₀ t₁, x_cand s ∈ K_tube := by
      have hico : ∀ s ∈ Ico t₀ t₁, x_cand s ∈ K_tube := fun s hs ↦ by
        have hs_lt : ‖x_cand s - x_bar₀ s‖ < D := by
          by_contra hge
          exact notMem_of_lt_csInf hs.2 hbad_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hge⟩
        exact mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add _ _).trans
          (by have := hK₀_norm _ (hxbar₀_K₀ s hs.1); dsimp [R_big]; linarith))
      have hcl_set : IsClosed {r ∈ Icc t₀ (t₀ + t_f) | x_cand r ∈ K_tube} :=
        hcand_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall
      have hsub_ico : Ico t₀ t₁ ⊆ {r ∈ Icc t₀ (t₀ + t_f) | x_cand r ∈ K_tube} :=
        fun r hr ↦ ⟨⟨hr.1, hr.2.le.trans ht₁_mem.1.2⟩, hico r hr⟩
      have hcl_sub := closure_minimal hsub_ico hcl_set
      exact fun s hs ↦ (hcl_sub (by rwa [closure_Ico ht₀_lt_t₁.ne])).2
    have hbound := norm_sub_le_of_confined_tube hT ht_f hF₁ hF₂ hF₁_per hF₂_per hmean
      hBU0 hBR0 hBG0 hLG0 hBU hBR hBG hLG hω1 ht₀_lt_t₁.le ht₁_mem.1.2 hcand_init hcand_tube
      (hcand_ode t₁ ht₁_mem.1 hcand_tube) hx_bar₀ (fun s hs ↦ hK₀_sub (hxbar₀_K₀ s hs.1))
      t₁ ⟨ht₀_lt_t₁.le, le_rfl⟩
    have hle_C : ((B_U₁ + B_R * t_f + (2 * L_G * B_G * t_f * T + 2 * B_G * T) +
        L_G * B_U₁ * t_f) * Real.exp (L_G * t_f) + B_U₁) / Real.sqrt ω ≤ C_tot / Real.sqrt ω :=
      div_le_div_of_nonneg_right (by dsimp [C_tot]; linarith) (Real.sqrt_nonneg ω)
    linarith [ht₁_mem.2]
  have hcand_true_all := hcand_ode (t₀ + t_f) ⟨le_add_of_nonneg_right ht_f.le, le_rfl⟩ fun t ht ↦
    mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add (x_cand t) (x_bar₀ t)).trans (by
      have := hcand_approx t ht; have := hK₀_norm _ (hxbar₀_K₀ t ht.1); dsimp [R_big]; linarith))
  have hcand_sol : IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_cand :=
    ⟨hcand_init, fun t ht ↦ ⟨hX_inv ω hω_pos t₀ (t₀ + t_f) (lt_add_of_pos_right t₀ ht_f) x_cand
      (hcand_init.symm ▸ hx₀.1) hcand_true_all t ht, hcand_true_all t ht⟩⟩
  have huniq : ∀ x₁ x₂ : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x₁ →
      IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x₂ →
      EqOn x₁ x₂ (Icc t₀ (t₀ + t_f)) := fun _ _ h₁ h₂ ↦
    IsSecondOrderOscSolIn.eqOn_Icc hT (hF₁.of_le (by decide)) hF₂ hF₁_per hF₂_per h₁ h₂
  refine ⟨⟨x_cand, hcand_sol⟩, huniq, fun x_tilde x_bar hxt hxb t ht ↦ ?_⟩
  rw [huniq x_tilde x_cand hxt hcand_sol ht, hbar_uniq x_bar x_bar₀ hxb hx_bar₀ ht.1]
  exact hcand_approx t ht

/-- **Second-Order Periodic Averaging Trajectory Approximation on `E`** (`X = Set.univ`
specialization of `Papers.arxiv_2203_16808.secondOrderAvg_trajectory_approx_on`). -/
theorem secondOrderAvg_trajectory_approx {S : Set E} {T : ℝ} {F₁ F₂ : E → ℝ → E}
    (hS_comp : IsCompact S) (hT : 0 < T) (hF₁ : ContDiffParam 2 F₁) (hF₂ : ContDiffParam 1 F₂)
    (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ) (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ)
    (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0)
    (hguas : IsAutGUASOn (secondOrderAvgField T F₁ F₂) univ S) {B_x : Set E}
    (hB_x : Bornology.IsBounded B_x) {t_f D : ℝ} (ht_f : 0 < t_f) (hD : 0 < D) :
    ∃ ω_star > (0 : ℝ), ∀ ω > ω_star, ∀ t₀ : ℝ, ∀ x₀ ∈ B_x,
      (∃ x_tilde : ℝ → E, IsSecondOrderOscSolOn F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde) ∧
      (∀ x₁ x₂ : ℝ → E, IsSecondOrderOscSolOn F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x₁ →
        IsSecondOrderOscSolOn F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x₂ →
        EqOn x₁ x₂ (Icc t₀ (t₀ + t_f))) ∧
      (∀ x_tilde x_bar : ℝ → E,
        IsSecondOrderOscSolOn F₁ F₂ ω (Icc t₀ (t₀ + t_f)) t₀ x₀ x_tilde →
        IsAutForwardSolOn (secondOrderAvgField T F₁ F₂) univ t₀ x₀ x_bar →
        ∀ t ∈ Icc t₀ (t₀ + t_f), ‖x_tilde t - x_bar t‖ < D) := by
  obtain ⟨ω_star, hω_star, hprop⟩ := secondOrderAvg_trajectory_approx_on isClosed_univ hS_comp hT
    hF₁ hF₂ hF₁_per hF₂_per hmean (fun _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _) hguas hB_x ht_f hD
  exact ⟨ω_star, hω_star, fun ω hω t₀ x₀ hx₀ ↦ hprop ω hω t₀ x₀ ⟨mem_univ x₀, hx₀⟩⟩

/-- **Uniform Global Compact Trapping for Second-Order Periodic Averaging on `X`**: under the
hypotheses of `Papers.arxiv_2203_16808.secondOrderAvg_trajectory_approx_on`, for every bounded
initial set `B_x ⊆ E`,
there exist `ω₁ > 0` and a compact set `N_x ⊆ X` such that for all `ω > ω₁`, `t₀ ∈ ℝ`, and
`x₀ ∈ X ∩ B_x`, a unique global forward trajectory `x_tilde` on `[t₀, ∞)` exists in `X` and
remains inside `N_x` for all `t ≥ t₀`. -/
theorem secondOrderAvg_global_bounded_on {X S : Set E} {T : ℝ} {F₁ F₂ : E → ℝ → E}
    (hX : IsClosed X) (hS_comp : IsCompact S) (hT : 0 < T) (hF₁ : ContDiffParam 2 F₁)
    (hF₂ : ContDiffParam 1 F₂) (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ)
    (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ) (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0)
    (hX_inv : ∀ ω > (0 : ℝ), ∀ a b : ℝ, a < b → ∀ x : ℝ → E, x a ∈ X → (∀ t ∈ Icc a b,
      HasDerivWithinAt x (Real.sqrt ω • F₁ (x t) (ω * t) + F₂ (x t) (ω * t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, x t ∈ X)
    (hguas : IsAutGUASOn (secondOrderAvgField T F₁ F₂) X S) {B_x : Set E}
    (hB_x : Bornology.IsBounded B_x) :
    ∃ ω₁ > (0 : ℝ), ∃ N_x : Set E, IsCompact N_x ∧ N_x ⊆ X ∧
      ∀ ω > ω₁, ∀ t₀ : ℝ, ∀ x₀ ∈ X ∩ B_x,
        (∃ x_tilde : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x_tilde) ∧
        (∀ x₁ x₂ : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x₁ →
          IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x₂ → EqOn x₁ x₂ (Ici t₀)) ∧
        (∀ x_tilde : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x_tilde →
          ∀ t ∈ Ici t₀, x_tilde t ∈ N_x) := by
  classical
  obtain ⟨⟨s₀, hs₀⟩, _, hwell, _, hbdd, hattr⟩ := isAutGUASOn_iff.mp hguas
  obtain ⟨r₀, hr₀⟩ := hB_x.subset_closedBall s₀
  let δ₀ : ℝ := max r₀ 1 + 1
  have h1_lt_δ₀ : 1 < δ₀ := by dsimp [δ₀]; linarith [le_max_right r₀ 1]
  have hδ₀_pos : 0 < δ₀ := zero_lt_one.trans h1_lt_δ₀
  have hB_sub : B_x ⊆ thickening δ₀ S := fun x hx ↦ Metric.mem_thickening_iff.mpr
    ⟨s₀, hs₀, (mem_closedBall.mp (hr₀ hx)).trans_lt (by dsimp [δ₀]; linarith [le_max_left r₀ 1])⟩
  have hthick_bdd : Bornology.IsBounded (thickening δ₀ S) := by
    obtain ⟨rS, hrS⟩ := hS_comp.isBounded.subset_closedBall s₀
    refine (Metric.isBounded_iff_subset_closedBall s₀).mpr ⟨max rS 0 + δ₀, fun y hy ↦ ?_⟩
    obtain ⟨s, hsS, hys⟩ := Metric.mem_thickening_iff.mp hy
    exact mem_closedBall.mpr ((dist_triangle y s s₀).trans
      ((add_le_add hys.le ((mem_closedBall.mp (hrS hsS)).trans (le_max_left _ _))).trans_eq
        (add_comm _ _)))
  obtain ⟨ε_bdd, _, hε_bdd_prop⟩ := hbdd δ₀ hδ₀_pos
  obtain ⟨T_attr, hT_attr_pos, hT_attr_prop⟩ := hattr (1 / 2) (by norm_num) δ₀ hδ₀_pos
  obtain ⟨ω₁, hω₁_pos, happrox⟩ := secondOrderAvg_trajectory_approx_on hX hS_comp hT hF₁ hF₂
    hF₁_per hF₂_per hmean hX_inv hguas hthick_bdd hT_attr_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  let N_x : Set E := X ∩ cthickening (ε_bdd + 1) S
  have hNx_comp : IsCompact N_x :=
    (hS_comp.cthickening).of_isClosed_subset (hX.inter isClosed_cthickening) inter_subset_right
  refine ⟨ω₁, hω₁_pos, N_x, hNx_comp, inter_subset_left, fun ω hω t₀ x₀ hx₀ ↦ ?_⟩
  have hone_step : ∀ (t_s : ℝ) {z₀ : E}, z₀ ∈ X ∩ thickening δ₀ S →
      ∃ z_seg : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t_s (t_s + T_attr)) t_s z₀ z_seg ∧
        (∀ t ∈ Icc t_s (t_s + T_attr), z_seg t ∈ N_x) ∧
        z_seg (t_s + T_attr) ∈ X ∩ thickening δ₀ S := by
    intro t_s z₀ hz₀
    obtain ⟨⟨z_seg, hz_seg⟩, _, herr⟩ := happrox ω hω t_s z₀ hz₀
    obtain ⟨⟨z_bar, hz_bar⟩, _⟩ := hwell t_s z₀ hz₀.1
    refine ⟨z_seg, hz_seg, fun t ht ↦ ⟨(hz_seg.2 t ht).1, ?_⟩,
      ⟨(hz_seg.2 _ ⟨le_add_of_nonneg_right hT_attr_pos.le, le_rfl⟩).1, ?_⟩⟩
    · obtain ⟨s, hsS, hds⟩ := Metric.mem_thickening_iff.mp
        (hε_bdd_prop t_s z₀ hz₀ z_bar hz_bar t ht.1)
      have hclose := herr z_seg z_bar hz_seg hz_bar t ht
      refine thickening_subset_cthickening (ε_bdd + 1) S
        (Metric.mem_thickening_iff.mpr ⟨s, hsS, ?_⟩)
      exact (dist_triangle (z_seg t) (z_bar t) s).trans_lt (by rw [dist_eq_norm]; linarith)
    · obtain ⟨s, hsS, hds⟩ := Metric.mem_thickening_iff.mp
        (hT_attr_prop t_s z₀ hz₀ z_bar hz_bar (t_s + T_attr) le_rfl)
      have hclose := herr z_seg z_bar hz_seg hz_bar (t_s + T_attr)
        ⟨le_add_of_nonneg_right hT_attr_pos.le, le_rfl⟩
      exact Metric.mem_thickening_iff.mpr ⟨s, hsS,
        (dist_triangle _ (z_bar (t_s + T_attr)) s).trans_lt (by rw [dist_eq_norm]; linarith)⟩
  let bN : ℕ → ℝ := fun n ↦ t₀ + ((n + 1 : ℕ) : ℝ) * T_attr
  have hex_N : ∀ n : ℕ, ∃ x_n : ℝ → E,
      IsSecondOrderOscSolIn X F₁ F₂ ω (Icc t₀ (bN n)) t₀ x₀ x_n ∧
      (∀ t ∈ Icc t₀ (bN n), x_n t ∈ N_x) ∧ x_n (bN n) ∈ X ∩ thickening δ₀ S := by
    intro n; induction n with
    | zero =>
      simpa only [show bN 0 = t₀ + T_attr by simp [bN]] using hone_step t₀ ⟨hx₀.1, hB_sub hx₀.2⟩
    | succ n ih =>
      obtain ⟨x_n, hxn_sol, hxn_Nx, hxn_end⟩ := ih
      obtain ⟨z_seg, hz_sol, hz_Nx, hz_end⟩ := hone_step (bN n) hxn_end
      have hb_succ : bN (n + 1) = bN n + T_attr := by dsimp [bN]; push_cast; ring
      rw [← hb_succ] at hz_sol hz_Nx hz_end
      refine ⟨fun t ↦ if t ≤ bN n then x_n t else z_seg t,
        hxn_sol.glue (le_add_of_nonneg_right (by positivity))
          (by rw [hb_succ]; linarith [hT_attr_pos]) hz_sol, fun t ht ↦ ?_, ?_⟩
      · by_cases hle : t ≤ bN n
        · simpa only [ite_eq_left hle] using hxn_Nx t ⟨ht.1, hle⟩
        · simpa only [ite_eq_right hle] using hz_Nx t ⟨(not_le.mp hle).le, ht.2⟩
      · have hnot : ¬ bN (n + 1) ≤ bN n := not_le.mpr (by rw [hb_succ]; linarith [hT_attr_pos])
        simpa only [ite_eq_right hnot] using hz_end
  choose xN hxN_sol hxN_Nx _ using hex_N
  have hagree : ∀ {m n : ℕ}, m ≤ n → EqOn (xN m) (xN n) (Icc t₀ (bN m)) := fun {m n} hmn ↦ by
    have hmn1 : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    exact IsSecondOrderOscSolIn.eqOn_Icc hT (hF₁.of_le (by decide)) hF₂ hF₁_per hF₂_per (hxN_sol m)
      ((hxN_sol n).restrict (Icc_subset_Icc_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmn1 hT_attr_pos.le))))
  let idx : ℝ → ℕ := fun t ↦ ⌊max (t - t₀) 0 / T_attr⌋₊
  let x_tilde : ℝ → E := fun t ↦ xN (idx t) t
  have hlt_bidx (t : ℝ) : t < bN (idx t) := by
    have h1 := mul_lt_mul_of_pos_right
      (Nat.lt_floor_add_one (max (t - t₀) 0 / T_attr)) hT_attr_pos
    rw [div_mul_cancel₀ _ hT_attr_pos.ne'] at h1
    dsimp [bN, idx]; push_cast; linarith [le_max_left (t - t₀) 0]
  have hx_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc t₀ (bN n) → x_tilde t = xN n t := fun n t ht ↦
    (le_total (idx t) n).elim
      (fun h ↦ hagree h ⟨ht.1, (hlt_bidx t).le⟩) (fun h ↦ (hagree h ht).symm)
  have hx_sol : IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x_tilde := by
    refine ⟨by rw [hx_eq (idx t₀) ⟨le_rfl, (hlt_bidx t₀).le⟩, (hxN_sol (idx t₀)).1],
      fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [hx_eq (idx t) ⟨ht, (hlt_bidx t).le⟩]
      exact ((hxN_sol (idx t)).2 t ⟨ht, (hlt_bidx t).le⟩).1
    · have hmem : t ∈ Icc t₀ (bN (idx t)) := ⟨ht, (hlt_bidx t).le⟩
      have hxt : x_tilde t = xN (idx t) t := hx_eq (idx t) hmem
      rw [hxt]
      exact (((hxN_sol (idx t)).2 t hmem).2.congr (fun _ hs ↦ hx_eq (idx t) hs)
        hxt).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_Ici_of_lt (hlt_bidx t))
  have huniq : ∀ x₁ x₂ : ℝ → E, IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x₁ →
      IsSecondOrderOscSolIn X F₁ F₂ ω (Ici t₀) t₀ x₀ x₂ → EqOn x₁ x₂ (Ici t₀) := fun _ _ h₁ h₂ ↦
    IsSecondOrderOscSolIn.eqOn_Ici hT (hF₁.of_le (by decide)) hF₂ hF₁_per hF₂_per h₁ h₂
  refine ⟨⟨x_tilde, hx_sol⟩, huniq, fun y hy t ht ↦ ?_⟩
  rw [huniq y x_tilde hy hx_sol ht, hx_eq (idx t) ⟨ht, (hlt_bidx t).le⟩]
  exact hxN_Nx (idx t) t ⟨ht, (hlt_bidx t).le⟩

/-- **Uniform Global Compact Trapping for Second-Order Periodic Averaging on `E`**
(`X = Set.univ` specialization of `Papers.arxiv_2203_16808.secondOrderAvg_global_bounded_on`). -/
theorem secondOrderAvg_global_bounded {S : Set E} {T : ℝ} {F₁ F₂ : E → ℝ → E}
    (hS_comp : IsCompact S) (hT : 0 < T) (hF₁ : ContDiffParam 2 F₁) (hF₂ : ContDiffParam 1 F₂)
    (hF₁_per : ∀ x τ, F₁ x (τ + T) = F₁ x τ) (hF₂_per : ∀ x τ, F₂ x (τ + T) = F₂ x τ)
    (hmean : ∀ x : E, ∫ s in (0 : ℝ)..T, F₁ x s = 0)
    (hguas : IsAutGUASOn (secondOrderAvgField T F₁ F₂) univ S) {B_x : Set E}
    (hB_x : Bornology.IsBounded B_x) :
    ∃ ω₁ > (0 : ℝ), ∃ N_x : Set E, IsCompact N_x ∧
      ∀ ω > ω₁, ∀ t₀ : ℝ, ∀ x₀ ∈ B_x,
        (∃ x_tilde : ℝ → E, IsSecondOrderOscSolOn F₁ F₂ ω (Ici t₀) t₀ x₀ x_tilde) ∧
        (∀ x₁ x₂ : ℝ → E, IsSecondOrderOscSolOn F₁ F₂ ω (Ici t₀) t₀ x₀ x₁ →
          IsSecondOrderOscSolOn F₁ F₂ ω (Ici t₀) t₀ x₀ x₂ → EqOn x₁ x₂ (Ici t₀)) ∧
        (∀ x_tilde : ℝ → E, IsSecondOrderOscSolOn F₁ F₂ ω (Ici t₀) t₀ x₀ x_tilde →
          ∀ t ∈ Ici t₀, x_tilde t ∈ N_x) := by
  obtain ⟨ω₁, hω₁, N_x, hNx_comp, _, hprop⟩ := secondOrderAvg_global_bounded_on isClosed_univ
    hS_comp hT hF₁ hF₂ hF₁_per hF₂_per hmean (fun _ _ _ _ _ _ _ _ _ _ ↦ mem_univ _) hguas hB_x
  exact ⟨ω₁, hω₁, N_x, hNx_comp, fun ω hω t₀ x₀ hx₀ ↦ hprop ω hω t₀ x₀ ⟨mem_univ x₀, hx₀⟩⟩

end MainTheorems

end Papers.arxiv_2203_16808
