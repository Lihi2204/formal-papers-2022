module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.Equivalences
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.TorusSobolev.FriedrichsCommutator
import PaperLib.Analysis.TorusSobolev.SpectralMollifier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Characteristic ODE, Lagrangian Jacobian, and Momentum Sign Preservation (`thm3.1`, `cor3.1`)

This module proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Global Lipschitz bounds, Picard–Lindelöf existence, uniqueness, and extension of the
   characteristic flow $\gamma_t = c \, u(t, \gamma)^p$, $\gamma(0, x) = x$.
2. Spatial differentiability `(3.0.2)`–`(3.0.3)` with positive Jacobian
   $\gamma_x(t, x) = \exp\!\big(\int_0^t p c \, (u^{p-1} u_x)(\tau, \gamma(\tau, x))\,d\tau\big)$
   and the increasing diffeomorphism property of $x \mapsto \gamma(t, x)$ on $\mathbb{R}$.
3. The momentum transport identity
   $m(t, \gamma(t, x)) \, \gamma_x(t, x)^{b/(pc)} = m_0(x)$ via spectral mollification and the
   Friedrichs commutator estimate.
4. Theorem 3.1 (`thm3_1`, `thm3_1_global`: sign preservation of the momentum $m = u - u_{xx}$)
   and Corollary 3.1 (`cor3_1`, `cor3_1_strict`: sign preservation and strict
   positivity/negativity of $u = \Lambda^{-2} m$ via the periodic Helmholtz kernel).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff Interval NNReal Real

/-! ### 1. Characteristic Velocity Field and Bounds -/

section VelocityField

/-- Continuity of a strong `(1.0.1)` solution on its time domain `J`. -/
theorem IsStrongSolutionOn.continuousOn {b c : ℝ} {p : ℕ} {J : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u) :
    ContinuousOn u J :=
  ((isStrongSolutionOn_iff b c p J u).mp hu).1

/-- Characteristic velocity field $V(\tau, y) = c \, u(\tau, y)^p$ in the flow ODE. -/
def charVel (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) (τ y : ℝ) : ℝ :=
  c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y ^ p

theorem charVel_def (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) :
    charVel c p u = fun τ y ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y ^ p := by
  rfl

@[simp]
theorem charVel_apply (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) (τ y : ℝ) :
    charVel c p u τ y = c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y ^ p := by rfl

/-- Spatial derivative $\partial_y V(\tau, y) = p c \, u(\tau, y)^{p-1} u_x(\tau, y)$. -/
def charVelDeriv (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) (τ y : ℝ) : ℝ :=
  (p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y ^ (p - 1) *
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)) y

theorem charVelDeriv_def (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) :
    charVelDeriv c p u = fun τ y ↦
      (p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y ^ (p - 1) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)) y := by
  rfl

@[simp]
theorem charVelDeriv_apply (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) (τ y : ℝ) :
    charVelDeriv c p u τ y =
      (p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y ^ (p - 1) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u τ)) y := by
  rfl

/-- Spatial differentiability of `charVel c p u τ`. -/
theorem hasDerivAt_charVel (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) (τ y : ℝ) :
    HasDerivAt (charVel c p u τ) (charVelDeriv c p u τ y) y := by
  have hu := (PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 2) (u τ) y).pow p
  rw [charVel_def]; convert hu.const_mul c using 1; rw [charVelDeriv_apply]; ring

/-- Spatial `1`-periodicity of `charVelDeriv c p u τ`. -/
theorem periodic_charVelDeriv (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) (τ : ℝ) :
    Function.Periodic (charVelDeriv c p u τ) 1 := fun y ↦ by
  simp only [charVelDeriv_apply, PeriodicSobolev.periodic_evalLift _ (u τ) y,
    PeriodicSobolev.periodic_evalLift _ (PeriodicSobolev.derivL 2 (u τ)) y]

private lemma continuousOn_evalLift_prod {m : ℕ} (hm : 1 ≤ m) {s : Set ℝ}
    {w : ℝ → PeriodicSobolev 1 1 m} (hw : ContinuousOn w s) :
    ContinuousOn (fun q : ℝ × ℝ ↦ PeriodicSobolev.evalLift hm (w q.1) q.2) (s ×ˢ univ) := by
  obtain ⟨C, hCpos, hC⟩ := PeriodicSobolev.exists_norm_evalLift_le hm
  rw [Metric.continuousOn_iff]; rintro ⟨τ₀, y₀⟩ ⟨hτ₀, _⟩ ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hw τ₀ hτ₀) (ε / (2 * C)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuous_iff.mp
    (PeriodicSobolev.continuous_evalLift hm (w τ₀)) y₀ (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨τ, y⟩ hq hdist ↦ ?_⟩
  have hb₁ : |PeriodicSobolev.evalLift hm (w τ) y -
      PeriodicSobolev.evalLift hm (w τ₀) y| < ε / 2 := by
    rw [← PeriodicSobolev.evalLift_sub]
    calc |PeriodicSobolev.evalLift hm (w τ - w τ₀) y| ≤ C * dist (w τ) (w τ₀) := by
          rw [dist_eq_norm]; exact hC _ y
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left
          (h₁ hq.1 (((le_max_left _ _).trans_lt hdist).trans_le (min_le_left _ _))) hCpos
      _ = ε / 2 := by field_simp [hCpos.ne']
  have hb₂ := h₂ y (((le_max_right _ _).trans_lt hdist).trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hb₂ ⊢
  exact (abs_sub_le _ (PeriodicSobolev.evalLift hm (w τ₀) y) _).trans_lt (by linarith)

private lemma continuousOn_charVel_along (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {s₁ s₂ : Set ℝ} (hsub : s₂ ⊆ s₁) (hu : ContinuousOn u s₁) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ s₂) : ContinuousOn (fun r ↦ charVel c p u r (γ r)) s₂ := by
  have h : ContinuousOn (Function.uncurry (charVel c p u)) (s₁ ×ˢ univ) := by
    rw [show Function.uncurry (charVel c p u) = fun q : ℝ × ℝ ↦
        c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u q.1) q.2 ^ p from by ext ⟨_, _⟩; rfl]
    exact continuousOn_const.mul ((continuousOn_evalLift_prod _ hu).pow p)
  exact h.comp (continuousOn_id.prodMk hγ) fun _ hr ↦ ⟨hsub hr, mem_univ _⟩

private lemma continuousOn_charVelDeriv_prod (c : ℝ) (p : ℕ)
    {u : ℝ → PeriodicSobolev 1 1 3} {s : Set ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (Function.uncurry (charVelDeriv c p u)) (s ×ˢ univ) := by
  rw [show Function.uncurry (charVelDeriv c p u) = fun q : ℝ × ℝ ↦
      (p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u q.1) q.2 ^ (p - 1) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u q.1)) q.2
      from by ext ⟨_, _⟩; rfl]
  exact (continuousOn_const.mul ((continuousOn_evalLift_prod _ hu).pow (p - 1))).mul
    (continuousOn_evalLift_prod _ ((PeriodicSobolev.derivL 2).continuous.comp_continuousOn hu))

private lemma continuousOn_charVelDeriv_along (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {s₁ s₂ : Set ℝ} (hsub : s₂ ⊆ s₁) (hu : ContinuousOn u s₁) {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ s₂) : ContinuousOn (fun r ↦ charVelDeriv c p u r (γ r)) s₂ :=
  (continuousOn_charVelDeriv_prod c p hu).comp (continuousOn_id.prodMk hγ) fun _ hr ↦
    ⟨hsub hr, mem_univ _⟩

private lemma exists_charVel_norm_and_deriv_bounds (c : ℝ) (p : ℕ)
    {u : ℝ → PeriodicSobolev 1 1 3} {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) :
    ∃ L K : ℝ≥0, ∀ τ ∈ Icc 0 t₁, ∀ y : ℝ,
      ‖charVel c p u τ y‖ ≤ L ∧ |charVelDeriv c p u τ y| ≤ K := by
  obtain ⟨τ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht₁⟩ hu.norm
  obtain ⟨C₃, hC₃, hB₃⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 3)
  obtain ⟨C₂, hC₂, hB₂⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
  let M : ℝ := ‖u τ₀‖
  refine ⟨⟨|c| * (C₃ * M) ^ p, by positivity⟩,
    ⟨(p : ℝ) * |c| * (C₃ * M) ^ (p - 1) * (C₂ * M), by positivity⟩, fun τ hτ y ↦ ?_⟩
  have hu_le : |PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u τ) y| ≤ C₃ * M :=
    (hB₃ (u τ) y).trans (mul_le_mul_of_nonneg_left (hmax hτ) hC₃.le)
  have hdu_le : |PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
      (PeriodicSobolev.derivL 2 (u τ)) y| ≤ C₂ * M :=
    (hB₂ _ y).trans (mul_le_mul_of_nonneg_left
      ((PeriodicSobolev.norm_derivL_le 2 (u τ)).trans (hmax hτ)) hC₂.le)
  refine ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs, charVel_apply, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_le p) (abs_nonneg _)
  · rw [charVelDeriv_apply, abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_le _) (by positivity))
      hdu_le (abs_nonneg _) (by positivity)

private lemma exists_charVel_bounds (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) :
    ∃ L K : ℝ≥0, ∀ τ ∈ Icc 0 t₁,
      (∀ y : ℝ, ‖charVel c p u τ y‖ ≤ L) ∧ LipschitzWith K (charVel c p u τ) := by
  obtain ⟨L, K, hLK⟩ := exists_charVel_norm_and_deriv_bounds c p ht₁ hu
  refine ⟨L, K, fun τ hτ ↦ ⟨fun y ↦ (hLK τ hτ y).1,
    lipschitzWith_iff_norm_sub_le.mpr fun y₁ y₂ ↦
      convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ (hasDerivAt_charVel c p u τ y).differentiableAt)
        (fun y _ ↦ by
          rw [(hasDerivAt_charVel c p u τ y).deriv, Real.norm_eq_abs]; exact (hLK τ hτ y).2)
        (mem_univ y₁) (mem_univ y₂)⟩⟩

private lemma uniformContinuous_charVelDeriv (c : ℝ) (p : ℕ)
    {u : ℝ → PeriodicSobolev 1 1 3} {t₁ : ℝ} (hu : ContinuousOn u (Icc 0 t₁)) :
    ∀ ε > 0, ∃ δ > 0, ∀ τ ∈ Icc 0 t₁, ∀ y₁ y₂ : ℝ,
      |y₁ - y₂| < δ → |charVelDeriv c p u τ y₁ - charVelDeriv c p u τ y₂| < ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := (0 : ℝ)) (b := t₁)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 2))).uniformContinuousOn_of_continuous
      ((continuousOn_charVelDeriv_prod c p hu).mono (prod_mono_right (subset_univ _)))) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun τ hτ y₁ y₂ hy ↦ ?_⟩
  let k : ℤ := Int.floor y₁
  have hy₁₂ := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))
  have hper (z : ℝ) : charVelDeriv c p u τ (z - k) = charVelDeriv c p u τ z := by
    simpa only [mul_one] using (periodic_charVelDeriv c p u τ).sub_int_mul_eq k
  have hdist : dist (τ, y₁ - k) (τ, y₂ - k) < δ₀ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, show (y₁ - k) - (y₂ - k) = y₁ - y₂ by ring,
      max_eq_right (abs_nonneg _)]
    exact lt_of_lt_of_le hy (min_le_left _ _)
  have hres := huc (τ, y₁ - k)
    ⟨hτ, ⟨by linarith [Int.floor_le y₁], by linarith [Int.lt_floor_add_one y₁]⟩⟩ (τ, y₂ - k)
    ⟨hτ, ⟨by linarith [Int.floor_le y₁, hy₁₂.2],
      by linarith [Int.lt_floor_add_one y₁, hy₁₂.1]⟩⟩ hdist
  rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hper y₁, hper y₂,
    Real.dist_eq] at hres

end VelocityField

/-! ### 2. Characteristic Flow Existence, Uniqueness, and Gronwall Bounds -/

section CharacteristicFlow

private lemma exists_charFlowOnIcc (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (x : ℝ) :
    ∃ γ : ℝ → ℝ, γ 0 = x ∧
      ∀ τ ∈ Icc 0 t₁, HasDerivWithinAt γ (charVel c p u τ (γ τ)) (Icc 0 t₁) τ := by
  obtain ⟨L, K, hLK⟩ := exists_charVel_bounds c p ht₁ hu
  have hpl : IsPicardLindelof (charVel c p u) ⟨0, left_mem_Icc.mpr ht₁⟩ x
      (L * Real.toNNReal t₁) 0 L K :=
    { lipschitzOnWith := fun τ hτ ↦ (hLK τ hτ).2.lipschitzOnWith
      continuousOn := fun _ _ ↦ continuousOn_charVel_along c p subset_rfl hu continuousOn_const
      norm_le := fun τ hτ _ _ ↦ (hLK τ hτ).1 _
      mul_max_le := by simp [max_eq_left ht₁, Real.coe_toNNReal t₁ ht₁] }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Canonical characteristic flow $\gamma(\tau, x)$ on `[0, t₁]` solving
$\partial_\tau \gamma = c \, u(\tau, \gamma)^p$, $\gamma(0, x) = x$. -/
def charFlowOnIcc (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (τ x : ℝ) : ℝ :=
  Classical.choose (exists_charFlowOnIcc c p ht₁ hu x) τ

@[simp]
theorem charFlowOnIcc_zero (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (x : ℝ) :
    charFlowOnIcc c p u ht₁ hu 0 x = x :=
  (Classical.choose_spec (exists_charFlowOnIcc c p ht₁ hu x)).1

theorem hasDerivWithinAt_charFlowOnIcc (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁)
    (x : ℝ) :
    HasDerivWithinAt (fun s ↦ charFlowOnIcc c p u ht₁ hu s x)
      (charVel c p u τ (charFlowOnIcc c p u ht₁ hu τ x)) (Icc 0 t₁) τ :=
  (Classical.choose_spec (exists_charFlowOnIcc c p ht₁ hu x)).2 τ hτ

theorem continuousOn_charFlowOnIcc_time (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (x : ℝ) :
    ContinuousOn (fun τ ↦ charFlowOnIcc c p u ht₁ hu τ x) (Icc 0 t₁) :=
  fun _ hτ ↦ (hasDerivWithinAt_charFlowOnIcc c p ht₁ hu hτ x).continuousWithinAt

theorem hasDerivAt_charFlowOnIcc (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Ioo 0 t₁)
    (x : ℝ) :
    HasDerivAt (fun s ↦ charFlowOnIcc c p u ht₁ hu s x)
      (charVel c p u τ (charFlowOnIcc c p u ht₁ hu τ x)) τ :=
  (hasDerivWithinAt_charFlowOnIcc c p ht₁ hu (Ioo_subset_Icc_self hτ) x).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

private lemma hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' a b t : ℝ}
    (hf : HasDerivWithinAt f f' (Icc a b) t) (ht : t ∈ Ico a b) :
    HasDerivWithinAt f f' (Ici t) t :=
  hf.mono_of_mem_nhdsWithin (mem_of_superset
    (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩)

theorem charFlowOnIcc_eq_of_ode (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {x : ℝ} {γ : ℝ → ℝ}
    (hγ0 : γ 0 = x)
    (hγ' : ∀ τ ∈ Icc 0 t₁, HasDerivWithinAt γ (charVel c p u τ (γ τ)) (Icc 0 t₁) τ) :
    EqOn γ (fun τ ↦ charFlowOnIcc c p u ht₁ hu τ x) (Icc 0 t₁) := by
  obtain ⟨_, K, hLK⟩ := exists_charVel_bounds c p ht₁ hu
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ univ)
    (fun τ hτ ↦ (hLK τ (Ico_subset_Icc_self hτ)).2.lipschitzOnWith)
    (fun τ hτ ↦ (hγ' τ hτ).continuousWithinAt)
    (fun τ hτ ↦ hasDerivWithinAt_Ici_of_Icc (hγ' τ (Ico_subset_Icc_self hτ)) hτ)
    (fun _ _ ↦ trivial) (continuousOn_charFlowOnIcc_time c p ht₁ hu x)
    (fun τ hτ ↦ hasDerivWithinAt_Ici_of_Icc
      (hasDerivWithinAt_charFlowOnIcc c p ht₁ hu (Ico_subset_Icc_self hτ) x) hτ)
    (fun _ _ ↦ trivial) (by rw [hγ0, charFlowOnIcc_zero])

theorem charFlowOnIcc_eq_of_le (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hu₂ : ContinuousOn u (Icc 0 t₂))
    {τ : ℝ} (hτ : τ ∈ Icc 0 t₁) (x : ℝ) :
    charFlowOnIcc c p u ht₁ (hu₂.mono (Icc_subset_Icc_right ht₁₂)) τ x =
      charFlowOnIcc c p u (ht₁.trans ht₁₂) hu₂ τ x :=
  (charFlowOnIcc_eq_of_ode c p ht₁ (hu₂.mono (Icc_subset_Icc_right ht₁₂))
    (charFlowOnIcc_zero c p (ht₁.trans ht₁₂) hu₂ x)
    (fun _ hs ↦ (hasDerivWithinAt_charFlowOnIcc c p (ht₁.trans ht₁₂) hu₂
      (Icc_subset_Icc_right ht₁₂ hs) x).mono (Icc_subset_Icc_right ht₁₂)) hτ).symm

/-- Canonical characteristic flow on an arbitrary time set `J : Set ℝ` containing `[0, τ]`. -/
def charFlow (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) {J : Set ℝ}
    (hu : ContinuousOn u J) (τ x : ℝ) : ℝ := by
  classical
  exact if h : 0 ≤ τ ∧ Icc 0 τ ⊆ J then charFlowOnIcc c p u h.1 (hu.mono h.2) τ x else x

theorem charFlow_eq_charFlowOnIcc (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {J : Set ℝ} (hu : ContinuousOn u J) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hsub : Icc 0 t₁ ⊆ J)
    {τ : ℝ} (hτ : τ ∈ Icc 0 t₁) (x : ℝ) :
    charFlow c p u hu τ x = charFlowOnIcc c p u ht₁ (hu.mono hsub) τ x := by
  classical
  rw [charFlow]; split_ifs with h
  · exact charFlowOnIcc_eq_of_le c p hτ.1 hτ.2 (hu.mono hsub) (right_mem_Icc.mpr hτ.1) x
  · exact absurd ⟨hτ.1, (Icc_subset_Icc_right hτ.2).trans hsub⟩ h

@[simp]
theorem charFlow_zero (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3} {J : Set ℝ}
    (hu : ContinuousOn u J) (x : ℝ) : charFlow c p u hu 0 x = x := by
  classical
  rw [charFlow]
  split_ifs
  · exact charFlowOnIcc_zero c p _ _ x
  · rfl

theorem hasDerivWithinAt_charFlow (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {J : Set ℝ} (hu : ContinuousOn u J) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hsub : Icc 0 t₁ ⊆ J)
    {τ : ℝ} (hτ : τ ∈ Icc 0 t₁) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ charFlow c p u hu s x)
      (charVel c p u τ (charFlow c p u hu τ x)) (Icc 0 t₁) τ := by
  rw [charFlow_eq_charFlowOnIcc c p hu ht₁ hsub hτ x]
  exact (hasDerivWithinAt_charFlowOnIcc c p ht₁ (hu.mono hsub) hτ x).congr
    (fun s hs ↦ charFlow_eq_charFlowOnIcc c p hu ht₁ hsub hs x)
    (charFlow_eq_charFlowOnIcc c p hu ht₁ hsub hτ x)

theorem hasDerivAt_charFlow (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {J : Set ℝ} (hu : ContinuousOn u J) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hsub : Icc 0 t₁ ⊆ J)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 t₁) (x : ℝ) :
    HasDerivAt (fun s ↦ charFlow c p u hu s x)
      (charVel c p u τ (charFlow c p u hu τ x)) τ :=
  (hasDerivWithinAt_charFlow c p hu ht₁ hsub (Ioo_subset_Icc_self hτ) x).hasDerivAt
    (Icc_mem_nhds hτ.1 hτ.2)

private lemma charFlowOnIcc_integral_eq (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁)
    (x : ℝ) :
    charFlowOnIcc c p u ht₁ hu τ x =
      x + ∫ s in (0 : ℝ)..τ, charVel c p u s (charFlowOnIcc c p u ht₁ hu s x) := by
  have hγ := (continuousOn_charFlowOnIcc_time c p ht₁ hu x).mono (Icc_subset_Icc_right hτ.2)
  have hint := (continuousOn_charVel_along c p (Icc_subset_Icc_right hτ.2) hu
    hγ).intervalIntegrable_of_Icc (μ := volume) hτ.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hγ
    (fun s hs ↦ hasDerivAt_charFlowOnIcc c p ht₁ hu ⟨hs.1, hs.2.trans_le hτ.2⟩ x) hint
  rw [charFlowOnIcc_zero] at hftc; linarith

theorem abs_charFlowOnIcc_sub_le (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc 0 t₁, ∀ x : ℝ,
      |charFlowOnIcc c p u ht₁ hu τ x - x| ≤ L * τ := by
  obtain ⟨L, _, hLK⟩ := exists_charVel_bounds c p ht₁ hu
  refine ⟨L, L.2, fun τ hτ x ↦ ?_⟩
  rw [charFlowOnIcc_integral_eq c p ht₁ hu hτ x, add_sub_cancel_left]
  have hcont := continuousOn_charVel_along c p (Icc_subset_Icc_right hτ.2) hu
    ((continuousOn_charFlowOnIcc_time c p ht₁ hu x).mono (Icc_subset_Icc_right hτ.2))
  calc |∫ s in (0 : ℝ)..τ, charVel c p u s (charFlowOnIcc c p u ht₁ hu s x)|
      ≤ ∫ s in (0 : ℝ)..τ, |charVel c p u s (charFlowOnIcc c p u ht₁ hu s x)| :=
        intervalIntegral.abs_integral_le_integral_abs hτ.1
    _ ≤ ∫ _ in (0 : ℝ)..τ, (L : ℝ) := intervalIntegral.integral_mono_on hτ.1
        (hcont.abs.intervalIntegrable_of_Icc (μ := volume) hτ.1) intervalIntegrable_const
        fun s hs ↦ (hLK s (Icc_subset_Icc_right hτ.2 hs)).1 _
    _ = (L : ℝ) * τ := by simp [sub_zero, mul_comm]

private lemma abs_charFlowOnIcc_sub_charFlowOnIcc_le (c : ℝ) (p : ℕ)
    {u : ℝ → PeriodicSobolev 1 1 3} {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x₁ x₂ : ℝ, ∀ τ ∈ Icc 0 t₁,
      |charFlowOnIcc c p u ht₁ hu τ x₁ - charFlowOnIcc c p u ht₁ hu τ x₂| ≤
        |x₁ - x₂| * Real.exp (K * τ) := by
  obtain ⟨_, K, hLK⟩ := exists_charVel_bounds c p ht₁ hu
  refine ⟨K, K.2, fun x₁ x₂ τ hτ ↦ ?_⟩
  let γ₁ := fun s ↦ charFlowOnIcc c p u ht₁ hu s x₁
  let γ₂ := fun s ↦ charFlowOnIcc c p u ht₁ hu s x₂
  let φ := fun s ↦ |γ₁ s - γ₂ s|
  have hφ : ContinuousOn φ (Icc 0 t₁) :=
    ((continuousOn_charFlowOnIcc_time c p ht₁ hu x₁).sub
      (continuousOn_charFlowOnIcc_time c p ht₁ hu x₂)).abs
  have hgr : ∀ s ∈ Icc 0 t₁, φ s ≤ |x₁ - x₂| + (K : ℝ) * ∫ r in (0 : ℝ)..s, φ r := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t₁ := Icc_subset_Icc_right hs.2
    have hi₁ := (continuousOn_charVel_along c p hsub hu
      ((continuousOn_charFlowOnIcc_time c p ht₁ hu x₁).mono hsub)).intervalIntegrable_of_Icc
      (μ := volume) hs.1
    have hi₂ := (continuousOn_charVel_along c p hsub hu
      ((continuousOn_charFlowOnIcc_time c p ht₁ hu x₂).mono hsub)).intervalIntegrable_of_Icc
      (μ := volume) hs.1
    have hdiff : γ₁ s - γ₂ s = (x₁ - x₂) +
        ∫ r in (0 : ℝ)..s, (charVel c p u r (γ₁ r) - charVel c p u r (γ₂ r)) := by
      dsimp only [γ₁, γ₂]
      rw [charFlowOnIcc_integral_eq c p ht₁ hu hs x₁,
        charFlowOnIcc_integral_eq c p ht₁ hu hs x₂,
        intervalIntegral.integral_sub (μ := volume) hi₁ hi₂]
      ring
    calc φ s
        = |(x₁ - x₂) + ∫ r in (0 : ℝ)..s, (charVel c p u r (γ₁ r) - charVel c p u r (γ₂ r))| :=
          congrArg abs hdiff
      _ ≤ |x₁ - x₂| + |∫ r in (0 : ℝ)..s, (charVel c p u r (γ₁ r) - charVel c p u r (γ₂ r))| :=
          abs_add_le _ _
      _ ≤ |x₁ - x₂| + ∫ r in (0 : ℝ)..s, |charVel c p u r (γ₁ r) - charVel c p u r (γ₂ r)| :=
          add_le_add le_rfl
            (intervalIntegral.abs_integral_le_integral_abs
              (f := fun r ↦ charVel c p u r (γ₁ r) - charVel c p u r (γ₂ r)) hs.1)
      _ ≤ |x₁ - x₂| + (K : ℝ) * ∫ r in (0 : ℝ)..s, φ r := by
          rw [← intervalIntegral.integral_const_mul]
          refine add_le_add le_rfl (intervalIntegral.integral_mono_on hs.1 (hi₁.sub hi₂).abs
            (((hφ.mono hsub).const_mul _).intervalIntegrable_of_Icc (μ := volume) hs.1)
            fun r hr ↦ ?_)
          simpa [Real.dist_eq] using (hLK r (hsub hr)).2.dist_le_mul (γ₁ r) (γ₂ r)
  exact (TauCeti.le_mul_exp_of_le_add_mul_integral hφ K.2 hgr τ hτ).trans_eq (by simp)

end CharacteristicFlow

/-! ### 3. Spatial Jacobian and Diffeomorphism Property (`(3.0.2)`–`(3.0.3)`) -/

section JacobianAndDiffeomorphism

/-- Spatial Jacobian `(3.0.3)` along characteristics:
$Q(\tau, x) = \exp\!\big(\int_0^\tau p c \, u^{p-1} u_x(s, \gamma(s, x))\,ds\big) > 0$. -/
def charJacobian (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (τ x : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..τ, charVelDeriv c p u s (charFlowOnIcc c p u ht₁ hu s x))

theorem charJacobian_pos (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (τ x : ℝ) :
    0 < charJacobian c p u ht₁ hu τ x := Real.exp_pos _

@[simp]
theorem charJacobian_zero (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (x : ℝ) :
    charJacobian c p u ht₁ hu 0 x = 1 := by simp [charJacobian]

theorem continuousOn_charJacobian_time (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) (x : ℝ) :
    ContinuousOn (fun τ ↦ charJacobian c p u ht₁ hu τ x) (Icc 0 t₁) := by
  have hint : IntegrableOn (fun s ↦ charVelDeriv c p u s (charFlowOnIcc c p u ht₁ hu s x))
      (Icc 0 t₁) volume :=
    (continuousOn_charVelDeriv_along c p subset_rfl hu
      (continuousOn_charFlowOnIcc_time c p ht₁ hu x)).integrableOn_Icc
  rw [← uIcc_of_le ht₁] at hint
  exact (uIcc_of_le ht₁ ▸
    intervalIntegral.continuousOn_primitive_interval (μ := volume) hint).rexp

private lemma hasDerivWithinAt_charJacobian (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁)
    (x : ℝ) :
    HasDerivWithinAt (fun s ↦ charJacobian c p u ht₁ hu s x)
      (charVelDeriv c p u τ (charFlowOnIcc c p u ht₁ hu τ x) *
        charJacobian c p u ht₁ hu τ x) (Icc 0 t₁) τ := by
  let g : ℝ → ℝ := fun s ↦ charVelDeriv c p u s (charFlowOnIcc c p u ht₁ hu s x)
  have hg : ContinuousOn g (Icc 0 t₁) :=
    continuousOn_charVelDeriv_along c p subset_rfl hu
      (continuousOn_charFlowOnIcc_time c p ht₁ hu x)
  have : Fact (τ ∈ Icc 0 t₁) := ⟨hτ⟩
  have hder := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 t₁)
    ((hg.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc (μ := volume) hτ.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg τ hτ)
  rw [show (fun s ↦ charJacobian c p u ht₁ hu s x) = fun s ↦ Real.exp (∫ r in (0 : ℝ)..s, g r)
    from rfl]
  convert hder.exp using 1
  dsimp only [charJacobian, g]; ring

private lemma charJacobian_integral_eq (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁)
    (x : ℝ) :
    charJacobian c p u ht₁ hu τ x =
      1 + ∫ s in (0 : ℝ)..τ, charVelDeriv c p u s (charFlowOnIcc c p u ht₁ hu s x) *
        charJacobian c p u ht₁ hu s x := by
  let Q : ℝ → ℝ := fun s ↦ charJacobian c p u ht₁ hu s x
  have hQ := (continuousOn_charJacobian_time c p ht₁ hu x).mono (Icc_subset_Icc_right hτ.2)
  have hder := ((continuousOn_charVelDeriv_along c p (Icc_subset_Icc_right hτ.2) hu
    ((continuousOn_charFlowOnIcc_time c p ht₁ hu x).mono (Icc_subset_Icc_right hτ.2))).mul
    hQ).intervalIntegrable_of_Icc (μ := volume) hτ.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hQ
    (fun s hs ↦ (hasDerivWithinAt_charJacobian c p ht₁ hu
      ⟨hs.1.le, hs.2.le.trans hτ.2⟩ x).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hτ.2))) hder
  change ∫ s in (0 : ℝ)..τ, _ = Q τ - Q 0 at hftc
  dsimp only [Q] at hftc ⊢; rw [charJacobian_zero] at hftc; linarith

private lemma charVel_taylor_le (c : ℝ) (p : ℕ) (u : ℝ → PeriodicSobolev 1 1 3) (r : ℝ)
    {δ η : ℝ} (huc : ∀ y₁ y₂ : ℝ,
      |y₁ - y₂| < δ → |charVelDeriv c p u r y₁ - charVelDeriv c p u r y₂| < η)
    {y₀ y₁ : ℝ} (hy : |y₁ - y₀| < δ) :
    |charVel c p u r y₁ - charVel c p u r y₀ - charVelDeriv c p u r y₀ * (y₁ - y₀)| ≤
      η * |y₁ - y₀| := by
  let ψ : ℝ → ℝ := fun y ↦ charVel c p u r y - charVelDeriv c p u r y₀ * y
  have hd (y : ℝ) : HasDerivAt ψ (charVelDeriv c p u r y - charVelDeriv c p u r y₀) y :=
    ((hasDerivAt_charVel c p u r y).sub
      ((hasDerivAt_id y).const_mul (charVelDeriv c p u r y₀))).congr_deriv (by simp)
  have h := (convex_uIcc y₀ y₁).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hd y).differentiableAt) (fun y hm ↦ by
      rw [(hd y).deriv, Real.norm_eq_abs]
      have hle : |y - y₀| ≤ |y₁ - y₀| := by
        rcases le_total y₀ y₁ with hle | hle
        · rw [uIcc_of_le hle] at hm
          rw [abs_of_nonneg (sub_nonneg.mpr hm.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hm.2]
        · rw [uIcc_of_ge hle] at hm
          rw [abs_of_nonpos (sub_nonpos.mpr hm.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hm.1]
      exact (huc y y₀ (hle.trans_lt hy)).le) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show ψ y₁ - ψ y₀ =
    charVel c p u r y₁ - charVel c p u r y₀ - charVelDeriv c p u r y₀ * (y₁ - y₀) by
      dsimp only [ψ]; ring] at h
  exact h

theorem hasDerivAt_charFlowOnIcc_space (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁)
    (x : ℝ) :
    HasDerivAt (fun y ↦ charFlowOnIcc c p u ht₁ hu τ y)
      (charJacobian c p u ht₁ hu τ x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨_, K₀_nn, hbounds⟩ := exists_charVel_norm_and_deriv_bounds c p ht₁ hu
  obtain ⟨K₁, _, hflow_lip⟩ := abs_charFlowOnIcc_sub_charFlowOnIcc_le c p ht₁ hu
  let E_b : ℝ := Real.exp (max (K₀_nn : ℝ) K₁ * t₁)
  have hEb : 0 < E_b := Real.exp_pos _
  let η : ℝ := ε / ((t₁ + 1) * E_b * Real.exp ((K₀_nn : ℝ) * t₁))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, huc⟩ := uniformContinuous_charVelDeriv c p hu η hη
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ₁ / (E_b + 1))] with h hh
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
  let γh := fun s ↦ charFlowOnIcc c p u ht₁ hu s (x + h)
  let γ₀ := fun s ↦ charFlowOnIcc c p u ht₁ hu s x
  let Q := fun s ↦ charJacobian c p u ht₁ hu s x
  let err := fun s ↦ γh s - γ₀ s - h * Q s
  let φ := fun s ↦ |err s|
  have hγ_lip : ∀ s ∈ Icc 0 t₁, |γh s - γ₀ s| ≤ |h| * E_b := fun s hs ↦
    (hflow_lip (x + h) x s hs).trans (by
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul (le_max_right _ _) hs.2 hs.1 (le_trans K₀_nn.2 (le_max_left _ _))))
        (abs_nonneg _))
  have hφ : ContinuousOn φ (Icc 0 t₁) :=
    (((continuousOn_charFlowOnIcc_time c p ht₁ hu (x + h)).sub
      (continuousOn_charFlowOnIcc_time c p ht₁ hu x)).sub
      (continuousOn_const.mul (continuousOn_charJacobian_time c p ht₁ hu x))).abs
  have hgr : ∀ s ∈ Icc 0 t₁,
      φ s ≤ (t₁ * η * E_b * |h|) + (K₀_nn : ℝ) * ∫ r in (0 : ℝ)..s, φ r := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t₁ := Icc_subset_Icc_right hs.2
    have hVc₁ := continuousOn_charVel_along c p hsub hu
      ((continuousOn_charFlowOnIcc_time c p ht₁ hu (x + h)).mono hsub)
    have hVc₂ := continuousOn_charVel_along c p hsub hu
      ((continuousOn_charFlowOnIcc_time c p ht₁ hu x).mono hsub)
    have hVd0 := continuousOn_charVelDeriv_along c p hsub hu
      ((continuousOn_charFlowOnIcc_time c p ht₁ hu x).mono hsub)
    have hQ_s := (continuousOn_charJacobian_time c p ht₁ hu x).mono hsub
    have hi₁ := hVc₁.intervalIntegrable_of_Icc (μ := volume) hs.1
    have hi₂ := hVc₂.intervalIntegrable_of_Icc (μ := volume) hs.1
    have hVdQ : IntervalIntegrable (fun r ↦ charVelDeriv c p u r (γ₀ r) * Q r) volume 0 s :=
      (hVd0.mul hQ_s).intervalIntegrable_of_Icc (μ := volume) hs.1
    have herr_eq : err s = ∫ r in (0 : ℝ)..s,
        ((charVel c p u r (γh r) - charVel c p u r (γ₀ r) -
            charVelDeriv c p u r (γ₀ r) * (γh r - γ₀ r)) +
          charVelDeriv c p u r (γ₀ r) * err r) := by
      have hc := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := s) (μ := volume)
        (f := fun r ↦ (charVel c p u r (γh r) - charVel c p u r (γ₀ r) -
            charVelDeriv c p u r (γ₀ r) * (γh r - γ₀ r)) + charVelDeriv c p u r (γ₀ r) * err r)
        (g := fun r ↦ (charVel c p u r (γh r) - charVel c p u r (γ₀ r)) -
            h * (charVelDeriv c p u r (γ₀ r) * Q r)) fun r _ ↦ by dsimp only [err]; ring
      rw [hc, intervalIntegral.integral_sub (μ := volume) (hi₁.sub hi₂) (hVdQ.const_mul h),
        intervalIntegral.integral_sub (μ := volume) hi₁ hi₂, intervalIntegral.integral_const_mul]
      dsimp only [err, γh, γ₀, Q]
      rw [charFlowOnIcc_integral_eq c p ht₁ hu hs (x + h),
        charFlowOnIcc_integral_eq c p ht₁ hu hs x, charJacobian_integral_eq c p ht₁ hu hs x]
      ring
    have hmvt : ∀ r ∈ Icc 0 s, |charVel c p u r (γh r) - charVel c p u r (γ₀ r) -
        charVelDeriv c p u r (γ₀ r) * (γh r - γ₀ r)| ≤ η * E_b * |h| := fun r hr ↦ by
      have hy_dist : |γh r - γ₀ r| < δ₁ := (hγ_lip r (hsub hr)).trans_lt (by
        have hlt : |h| * E_b < (δ₁ / (E_b + 1)) * E_b := by gcongr
        exact hlt.trans_le (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith))
      exact ((charVel_taylor_le c p u r (huc r (hsub hr)) hy_dist).trans
        (mul_le_mul_of_nonneg_left (hγ_lip r (hsub hr)) hη.le)).trans_eq (by ring)
    have hγ_sub := ((continuousOn_charFlowOnIcc_time c p ht₁ hu (x + h)).mono hsub).sub
      ((continuousOn_charFlowOnIcc_time c p ht₁ hu x).mono hsub)
    have hint_lhs : IntervalIntegrable (fun r ↦ (charVel c p u r (γh r) - charVel c p u r (γ₀ r) -
        charVelDeriv c p u r (γ₀ r) * (γh r - γ₀ r)) + charVelDeriv c p u r (γ₀ r) * err r)
        volume 0 s :=
      (((hVc₁.sub hVc₂).sub (hVd0.mul hγ_sub)).add
        (hVd0.mul (hγ_sub.sub (continuousOn_const.mul hQ_s)))).intervalIntegrable_of_Icc
        (μ := volume) hs.1
    have hint_rhs : IntervalIntegrable (fun r ↦ η * E_b * |h| + (K₀_nn : ℝ) * φ r) volume 0 s :=
      (continuousOn_const.add (continuousOn_const.mul (hφ.mono hsub))).intervalIntegrable_of_Icc
        (μ := volume) hs.1
    calc φ s ≤ ∫ r in (0 : ℝ)..s, |(charVel c p u r (γh r) - charVel c p u r (γ₀ r) -
          charVelDeriv c p u r (γ₀ r) * (γh r - γ₀ r)) +
          charVelDeriv c p u r (γ₀ r) * err r| := by
          dsimp only [φ]; rw [herr_eq]; exact intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ r in (0 : ℝ)..s, (η * E_b * |h| + (K₀_nn : ℝ) * φ r) := by
          refine intervalIntegral.integral_mono_on hs.1 hint_lhs.abs hint_rhs fun r hr ↦ ?_
          refine (abs_add_le _ _).trans (add_le_add (hmvt r hr) ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hbounds r (hsub hr) (γ₀ r)).2 (abs_nonneg _)
      _ = s * (η * E_b * |h|) + (K₀_nn : ℝ) * ∫ r in (0 : ℝ)..s, φ r := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (((hφ.mono hsub).const_mul _).intervalIntegrable_of_Icc (μ := volume) hs.1),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
            smul_eq_mul]
      _ ≤ (t₁ * η * E_b * |h|) + (K₀_nn : ℝ) * ∫ r in (0 : ℝ)..s, φ r := by
          have := mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ η * E_b * |h|); linarith
  have hfin := TauCeti.le_mul_exp_of_le_add_mul_integral hφ K₀_nn.2 hgr τ hτ
  simp only [sub_zero, Real.norm_eq_abs] at hfin ⊢
  calc |err τ| ≤ t₁ * η * E_b * |h| * Real.exp ((K₀_nn : ℝ) * τ) := hfin
    _ = t₁ * Real.exp ((K₀_nn : ℝ) * τ) * (η * E_b * |h|) := by ring
    _ ≤ (t₁ + 1) * Real.exp ((K₀_nn : ℝ) * t₁) * (η * E_b * |h|) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 K₀_nn.2))
          (Real.exp_pos _).le (by positivity)
    _ = ε * |h| := by dsimp only [η]; field_simp [hEb.ne']

theorem strictMono_charFlowOnIcc (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁) :
    StrictMono (fun x ↦ charFlowOnIcc c p u ht₁ hu τ x) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_charFlowOnIcc_space c p ht₁ hu hτ x).deriv]
    exact charJacobian_pos c p ht₁ hu τ x

theorem surjective_charFlowOnIcc (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁) :
    Function.Surjective (fun x ↦ charFlowOnIcc c p u ht₁ hu τ x) := by
  intro y
  obtain ⟨L, hL0, hL⟩ := abs_charFlowOnIcc_sub_le c p ht₁ hu
  have hcont : Continuous (fun x ↦ charFlowOnIcc c p u ht₁ hu τ x) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_charFlowOnIcc_space c p ht₁ hu hτ x).continuousAt
  exact ⟨_, (intermediate_value_Icc (by linarith [mul_nonneg hL0 hτ.1] :
      y - L * τ - 1 ≤ y + L * τ + 1) hcont.continuousOn
    ⟨by linarith [(abs_le.mp (hL τ hτ (y - L * τ - 1))).2],
     by linarith [(abs_le.mp (hL τ hτ (y + L * τ + 1))).1]⟩).choose_spec.2⟩

theorem bijective_charFlowOnIcc (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hu : ContinuousOn u (Icc 0 t₁)) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁) :
    Function.Bijective (fun x ↦ charFlowOnIcc c p u ht₁ hu τ x) :=
  ⟨(strictMono_charFlowOnIcc c p ht₁ hu hτ).injective, surjective_charFlowOnIcc c p ht₁ hu hτ⟩

theorem strictMono_charFlow (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {J : Set ℝ} (hu : ContinuousOn u J) {τ : ℝ} (hτ0 : 0 ≤ τ) (hsub : Icc 0 τ ⊆ J) :
    StrictMono (fun x ↦ charFlow c p u hu τ x) := by
  simpa only [charFlow_eq_charFlowOnIcc c p hu hτ0 hsub (right_mem_Icc.mpr hτ0)] using
    strictMono_charFlowOnIcc c p hτ0 (hu.mono hsub) (right_mem_Icc.mpr hτ0)

theorem surjective_charFlow (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {J : Set ℝ} (hu : ContinuousOn u J) {τ : ℝ} (hτ0 : 0 ≤ τ) (hsub : Icc 0 τ ⊆ J) :
    Function.Surjective (fun x ↦ charFlow c p u hu τ x) := by
  simpa only [charFlow_eq_charFlowOnIcc c p hu hτ0 hsub (right_mem_Icc.mpr hτ0)] using
    surjective_charFlowOnIcc c p hτ0 (hu.mono hsub) (right_mem_Icc.mpr hτ0)

theorem bijective_charFlow (c : ℝ) (p : ℕ) {u : ℝ → PeriodicSobolev 1 1 3}
    {J : Set ℝ} (hu : ContinuousOn u J) {τ : ℝ} (hτ0 : 0 ≤ τ) (hsub : Icc 0 τ ⊆ J) :
    Function.Bijective (fun x ↦ charFlow c p u hu τ x) :=
  ⟨(strictMono_charFlow c p hu hτ0 hsub).injective, surjective_charFlow c p hu hτ0 hsub⟩

end JacobianAndDiffeomorphism

/-! ### 4. Momentum Transport Identity Along Characteristics -/

section MomentumTransport

private lemma hasDerivWithinAt_evalLift_comp {w : ℝ → PeriodicSobolev 1 1 2}
    {w' : PeriodicSobolev 1 1 2} {γ : ℝ → ℝ} {γ' : ℝ} {s : Set ℝ} {τ₀ : ℝ}
    (hw : HasDerivWithinAt w w' s τ₀) (hγ : HasDerivWithinAt γ γ' s τ₀) :
    HasDerivWithinAt (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ) (γ τ))
      (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀) +
        deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ₀)) (γ τ₀) * γ')
      s τ₀ := by
  rw [hasDerivWithinAt_iff_isLittleO]
  obtain ⟨C, _, hC⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 2)
  have ho₁ : (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
      (w τ - w τ₀ - (τ - τ₀) • w') (γ τ)) =o[𝓝[s] τ₀] fun τ ↦ τ - τ₀ :=
    (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun τ ↦ by
      rw [Real.norm_eq_abs]; exact hC _ _)).trans_isLittleO hw.isLittleO
  have hct := ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) w').continuousAt
    (x := γ τ₀)).tendsto
  have hcont_w' : Tendsto (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ) -
      PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀)) (𝓝[s] τ₀) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hct.comp hγ.continuousWithinAt).sub_const
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀))
  have ho₂ : (fun τ ↦ (τ - τ₀) * (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ) -
      PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w' (γ τ₀))) =o[𝓝[s] τ₀] fun τ ↦ τ - τ₀ := by
    simpa only [mul_one] using (Asymptotics.isBigO_refl (fun τ ↦ τ - τ₀) (𝓝[s] τ₀)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).mpr hcont_w')
  have hcomp : HasDerivWithinAt (fun τ ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ₀) (γ τ))
      (deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (w τ₀)) (γ τ₀) * γ') s τ₀ := by
    have hd := PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 1) (w τ₀) (γ τ₀)
    rw [← hd.deriv] at hd; exact hd.comp_hasDerivWithinAt τ₀ hγ
  refine ((ho₁.add ho₂).add hcomp.isLittleO).congr_left fun τ ↦ ?_
  rw [PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_smul]
  simp only [smul_eq_mul]; ring

private lemma evalLift_mollifyL_eq {ε : ℝ} (hε : 0 < ε) (v : PeriodicSobolev 1 1 1) (y : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.mollifyL ε 1 2 v) y =
      realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v) y := by
  rw [PeriodicSobolev.evalLift_apply,
    PeriodicSobolev.realSobolevRep_toRealFracSobolev_mollifyL hε 1 (by omega : 1 ≤ 2) v y,
    PeriodicSobolev.realPeriodicMollify_periodicLift_eq_of_realSobolevRep ε (by omega : 1 ≤ 1) v y]
  congr 1; ext z; exact (PeriodicSobolev.evalLift_apply (by omega : 1 ≤ 1) v z).symm

private lemma evalLift_mollifyL_derivL_zero {ε : ℝ} (hε : 0 < ε) (w : PeriodicSobolev 1 1 1)
    (y : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.mollifyL ε 0 2 (PeriodicSobolev.derivL 0 w)) y =
      realPeriodicMollifyDeriv ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) w) y := by
  rw [PeriodicSobolev.evalLift_apply,
    PeriodicSobolev.realSobolevRep_toRealFracSobolev_mollifyL hε 0 (by omega : 1 ≤ 2) _ y,
    ← PeriodicSobolev.deriv_realPeriodicMollify_periodicLift hε (m := 0) w y]
  have hfun : realPeriodicMollify ε (periodicLift w.val) =
      realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) w) := funext fun z ↦ by
    rw [PeriodicSobolev.realPeriodicMollify_periodicLift_eq_of_realSobolevRep ε
      (by omega : 1 ≤ 1) w z]
    congr 1; ext t; exact (PeriodicSobolev.evalLift_apply (by omega : 1 ≤ 1) w t).symm
  rw [hfun, deriv_realPeriodicMollify ε
    (PeriodicSobolev.continuous_evalLift _ w).locallyIntegrable y]

private lemma deriv_evalLift_mollifyL_one {ε : ℝ} (hε : 0 < ε) (v : PeriodicSobolev 1 1 1)
    (y : ℝ) :
    deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.mollifyL ε 1 2 v)) y =
      realPeriodicMollifyDeriv ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v) y := by
  rw [show PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.mollifyL ε 1 2 v) =
      realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) v) from
    funext (evalLift_mollifyL_eq hε v)]
  exact deriv_realPeriodicMollify ε (PeriodicSobolev.continuous_evalLift _ v).locallyIntegrable y

private lemma tendsto_evalLift_mollifyL (w : PeriodicSobolev 1 1 1) (y : ℝ) :
    Tendsto (fun ε ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.mollifyL ε 1 2 w) y)
      (𝓝[>] 0) (𝓝 (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) w y)) := by
  have heq : (fun ε ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
      (PeriodicSobolev.mollifyL ε 1 2 w) y) =
      fun ε ↦ PeriodicSobolev.evalCLM (by omega : 1 ≤ 1) y (PeriodicSobolev.mollifyL ε 1 1 w) :=
    funext fun ε ↦ by
      rw [PeriodicSobolev.evalCLM_apply, ← PeriodicSobolev.toLower_mollifyL ε 1
        (by omega : 1 ≤ 2), PeriodicSobolev.evalLift_toLower]
  rw [heq, ← PeriodicSobolev.evalCLM_apply (by omega : 1 ≤ 1) y w]
  exact ((PeriodicSobolev.evalCLM (by omega : 1 ≤ 1) y).continuous.tendsto w).comp
    (PeriodicSobolev.tendsto_mollifyL 1 w)

private lemma tendsto_realPeriodicMollify_nhdsWithin {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f 1) (y : ℝ) :
    Tendsto (fun ε ↦ realPeriodicMollify ε f y) (𝓝[>] 0) (𝓝 (f y)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  obtain ⟨ε₀, hε₀, hu⟩ := tendsto_realPeriodicMollify_uniform hc hp δ hδ
  refine ⟨ε₀, hε₀, fun ε hε hdist ↦ ?_⟩
  rw [mem_Ioi] at hε; rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
  rw [Real.dist_eq]; exact hu ε ⟨hε, hdist⟩ y

private lemma tendsto_realPeriodicMollifyDeriv_mul_comm_nhdsWithin {a f : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hap : Function.Periodic a 1) (hf : Continuous f)
    (hfp : Function.Periodic f 1) (y : ℝ) :
    Tendsto (fun ε ↦ realPeriodicMollifyDeriv ε (fun z ↦ a z * f z) y -
        a y * realPeriodicMollifyDeriv ε f y - deriv a y * realPeriodicMollify ε f y)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  obtain ⟨ε₀, hε₀, hu⟩ := tendsto_realPeriodicMollifyDeriv_mul_comm_uniform ha hap hf hfp δ hδ
  refine ⟨ε₀, hε₀, fun ε hε hdist ↦ ?_⟩
  rw [mem_Ioi] at hε; rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
  rw [Real.dist_eq, sub_zero]; exact hu ε ⟨hε, hdist⟩ y

private lemma tendsto_realPeriodicMollify_mul_sub_nhdsWithin {a f : ℝ → ℝ}
    (hap : Function.Periodic a 1) (hf : Continuous f) (hfp : Function.Periodic f 1)
    (haf : Continuous (fun z ↦ a z * f z)) (y : ℝ) :
    Tendsto (fun ε ↦ realPeriodicMollify ε (fun z ↦ a z * f z) y - a y * realPeriodicMollify ε f y)
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [sub_self] using (tendsto_realPeriodicMollify_nhdsWithin haf
    (fun z ↦ by rw [hap z, hfp z]) y).sub
    ((tendsto_realPeriodicMollify_nhdsWithin hf hfp y).const_mul (a y))

private lemma abs_mollify_mul_sub_le {ε K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    {a g : ℝ → ℝ} (ha_bd : ∀ z, |a z| ≤ K) (hg_c : Continuous g) (hg_bd : ∀ z, |g z| ≤ M)
    (hag_c : Continuous (fun z ↦ a z * g z)) (y : ℝ) :
    |realPeriodicMollify ε (fun z ↦ a z * g z) y - a y * realPeriodicMollify ε g y| ≤
      2 * (K * M) := by
  have h1 := abs_realPeriodicMollify_le ε hag_c.aestronglyMeasurable (mul_nonneg hK hM)
    (fun z ↦ by rw [abs_mul]; exact mul_le_mul (ha_bd z) (hg_bd z) (abs_nonneg _) hK) y
  have h2 : |a y * realPeriodicMollify ε g y| ≤ K * M := by
    rw [abs_mul]
    exact mul_le_mul (ha_bd y) (abs_realPeriodicMollify_le ε hg_c.aestronglyMeasurable hM hg_bd y)
      (abs_nonneg _) hK
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact (add_le_add h1 h2).trans_eq (by ring))

private lemma mollify_pde_eval {ε : ℝ} (hε : 0 < ε) (b c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hc : c ≠ 0) (u : PeriodicSobolev 1 1 3) (ut : PeriodicSobolev 1 1 2)
    (hpde : PeriodicSobolev.helmholtzL 0 ut +
      zeroOrderMulCont (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
        (continuous_const.mul ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p))
        (fun x ↦ by dsimp only; rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x])
        (PeriodicSobolev.derivL 0 (momentum u)) +
      b • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
              (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p - 1))
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)))
          (momentum u)) = 0) (y : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.mollifyL ε 0 2 (PeriodicSobolev.helmholtzL 0 ut)) y +
      (c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u y ^ p) *
        deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
          (PeriodicSobolev.mollifyL ε 1 2 (momentum u))) y +
      (b / ((p : ℝ) * c)) *
        ((p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u y ^ (p - 1) *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) y) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
          (PeriodicSobolev.mollifyL ε 1 2 (momentum u)) y =
    -(realPeriodicMollifyDeriv ε (fun z ↦ (c * PeriodicSobolev.evalLift (by omega : 1 ≤
      3) u z ^ p) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u) z) y -
      (c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u y ^ p) *
        realPeriodicMollifyDeriv ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u)) y -
      ((p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u y ^ (p - 1) *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) y) *
        realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u)) y) +
    (1 - b / ((p : ℝ) * c)) *
      (realPeriodicMollify ε (fun z ↦
        ((p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u z ^ (p - 1) *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) z) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u) z) y -
      ((p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u y ^ (p - 1) *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) y) *
        realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum u)) y) := by
  let m := momentum u
  let A : PeriodicSobolev 1 1 2 :=
    c • PeriodicSobolev.mulPow (by omega : 1 ≤ 2) (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u) p
  have hA_eval (z : ℝ) : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A z =
      c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u z ^ p := by
    dsimp only [A]
    rw [PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mulPow,
      PeriodicSobolev.evalLift_toLower]
  have hdA_eval (z : ℝ) :
      PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) z =
        (p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u z ^ (p - 1) *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) z := by
    have h1 : HasDerivAt (fun w ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u w ^ p)
        (c * ((p : ℝ) * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u z ^ (p - 1) *
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) z)) z :=
      ((PeriodicSobolev.hasDerivAt_evalLift (by omega : 1 ≤ 2) u z).pow p).const_mul c
    rw [← PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1) A z,
      show PeriodicSobolev.evalLift (by omega : 1 ≤ 2) A = fun w ↦
        c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u w ^ p from funext hA_eval, h1.deriv]
    ring
  have hpnz : ((p : ℝ) * c) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc
  have hleib := derivL_mul_eq_zeroOrderMulCont A m
  rw [zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)] at hleib
  simp_rw [PeriodicSobolev.toLower_refl] at hleib
  have ha_c : Continuous (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p) :=
    continuous_const.mul ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p)
  have ha_p : Function.Periodic
      (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p) 1 :=
    fun x ↦ by dsimp only; rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x]
  have hZ : zeroOrderMulCont (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
      ha_c ha_p (PeriodicSobolev.derivL 0 m) =
      PeriodicSobolev.derivL 0 (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) m) -
        PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) m) := by
    rw [zeroOrderMulCont_congr ha_c ha_p (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) A)
      (PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 2) A) (fun x ↦ (hA_eval x).symm) _]
    exact eq_sub_of_add_eq' hleib.symm
  have hR_eq :
      b • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
              (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p - 1))
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))) m) =
        (b / ((p : ℝ) * c)) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) m) := by
    rw [← map_smul, ← map_smul]; congr 1
    apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1); ext z
    simp only [PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mul,
      PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_toLower, hdA_eval]
    field_simp [hpnz]
  have hH_eq : PeriodicSobolev.helmholtzL 0 ut =
      -PeriodicSobolev.derivL 0 (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) m) +
        (1 - b / ((p : ℝ) * c)) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) m) := by
    have hpde' := eq_neg_of_add_eq_zero_left (by rw [add_assoc] at hpde; exact hpde)
    change PeriodicSobolev.helmholtzL 0 ut = -(_ + _) at hpde'
    rw [hZ, hR_eq] at hpde'
    have hsm : (1 - b / ((p : ℝ) * c)) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) m) =
        PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) m) -
        (b / ((p : ℝ) * c)) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) m) := by
      rw [← map_smul, ← map_smul, ← map_sub]
      congr 1
      apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1); ext z
      simp only [PeriodicSobolev.evalLift_sub, PeriodicSobolev.evalLift_smul]
      ring
    rw [hpde', hsm]; abel
  have hmol := congrArg (PeriodicSobolev.mollifyL ε 0 2) hH_eq
  rw [map_add, map_neg, map_smul (PeriodicSobolev.mollifyL ε 0 2),
    PeriodicSobolev.mollifyL_toLower ε 2 (by omega : 0 ≤ 1)] at hmol
  have heval := congrArg (fun w ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) w y) hmol
  rw [PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_neg, PeriodicSobolev.evalLift_smul,
    evalLift_mollifyL_derivL_zero hε, evalLift_mollifyL_eq hε] at heval
  have hAm_eval : PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
      (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.toLower (by omega : 1 ≤ 2) A) m) =
      fun z ↦ (c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u z ^ p) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) m z := funext fun z ↦ by
    rw [PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_toLower, hA_eval]
  have hdAm_eval : PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
      (PeriodicSobolev.mul (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 A) m) =
      fun z ↦ ((p : ℝ) * c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u z ^ (p - 1) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) z) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) m z := funext fun z ↦ by
    rw [PeriodicSobolev.evalLift_mul, hdA_eval]
  rw [hAm_eval, hdAm_eval] at heval; dsimp only [m] at heval ⊢
  rw [heval, deriv_evalLift_mollifyL_one hε, evalLift_mollifyL_eq hε]; ring

private lemma abs_mollifyDeriv_comm_rem_le {C_K K M ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hCK_bd : ∫ z in (-ε)..ε, |z * deriv (periodicMollifyKernel ε) z| ≤ C_K)
    {a a' g : ℝ → ℝ} (ha : ∀ y, HasDerivAt a (a' y) y) (ha' : ∀ y, |a' y| ≤ K)
    (hg_cont : Continuous g) (hg_bd : ∀ y, |g y| ≤ M) (y : ℝ) :
    |realPeriodicMollifyDeriv ε (fun z ↦ a z * g z) y - a y * realPeriodicMollifyDeriv ε g y -
        a' y * realPeriodicMollify ε g y| ≤ (C_K + 1) * K * M := by
  have hKd : Continuous (deriv (periodicMollifyKernel ε)) :=
    ((contDiff_periodicMollifyKernel ε).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_deriv
      le_rfl
  have ha_cont : Continuous a := continuous_iff_continuousAt.mpr fun z ↦ (ha z).continuousAt
  have ha_lip : ∀ z, |a (y - z) - a y| ≤ K * |z| := fun z ↦ by
    simpa [Real.norm_eq_abs, show y - z - y = -z by ring, abs_neg] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ (ha w).differentiableAt)
        (fun w _ ↦ by rw [(ha w).deriv, Real.norm_eq_abs]; exact ha' w)
        (mem_univ y) (mem_univ (y - z))
  have hhi : (-ε : ℝ) ≤ ε := by linarith
  have hi₁ : IntervalIntegrable
      (fun z ↦ deriv (periodicMollifyKernel ε) z * (a (y - z) * g (y - z))) volume (-ε) ε :=
    (hKd.mul ((ha_cont.comp (continuous_const.sub continuous_id)).mul
      (hg_cont.comp (continuous_const.sub continuous_id)))).intervalIntegrable (-ε) ε
  have hi₂ : IntervalIntegrable
      (fun z ↦ a y * (deriv (periodicMollifyKernel ε) z * g (y - z))) volume (-ε) ε :=
    (continuous_const.mul
      (hKd.mul (hg_cont.comp (continuous_const.sub continuous_id)))).intervalIntegrable (-ε) ε
  have hdiff : realPeriodicMollifyDeriv ε (fun z ↦ a z * g z) y -
    a y * realPeriodicMollifyDeriv ε g y =
      ∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * ((a (y - z) - a y) * g (y - z)) := by
    simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi₁ hi₂]
    exact intervalIntegral.integral_congr fun z _ ↦ by ring
  have hterm1 : |realPeriodicMollifyDeriv ε (fun z ↦ a z * g z) y -
      a y * realPeriodicMollifyDeriv ε g y| ≤ K * M * C_K := by
    rw [hdiff]
    have hi_abs := ((hi₁.sub hi₂).congr fun z _ ↦ show
      deriv (periodicMollifyKernel ε) z * (a (y - z) * g (y - z)) -
          a y * (deriv (periodicMollifyKernel ε) z * g (y - z)) =
        deriv (periodicMollifyKernel ε) z * ((a (y - z) - a y) * g (y - z)) by ring).abs
    calc |∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * ((a (y - z) - a y) * g (y - z))|
        ≤ ∫ z in (-ε)..ε, |deriv (periodicMollifyKernel ε) z * ((a (y - z) - a y) * g (y - z))| :=
          intervalIntegral.abs_integral_le_integral_abs hhi
      _ ≤ ∫ z in (-ε)..ε, K * M * |z * deriv (periodicMollifyKernel ε) z| := by
          refine intervalIntegral.integral_mono_on hhi hi_abs
            ((continuous_const.mul (continuous_id.mul hKd).abs).intervalIntegrable (-ε) ε)
            fun z _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul z, mul_comm |z|]
          calc |deriv (periodicMollifyKernel ε) z| * (|a (y - z) - a y| * |g (y - z)|)
              ≤ |deriv (periodicMollifyKernel ε) z| * (K * |z| * M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (ha_lip z) (hg_bd _) (abs_nonneg _)
                  (mul_nonneg hK (abs_nonneg _))) (abs_nonneg _)
            _ = K * M * (|deriv (periodicMollifyKernel ε) z| * |z|) := by ring
      _ = K * M * ∫ z in (-ε)..ε, |z * deriv (periodicMollifyKernel ε) z| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ K * M * C_K := mul_le_mul_of_nonneg_left hCK_bd (mul_nonneg hK hM)
  have hterm2 : |a' y * realPeriodicMollify ε g y| ≤ K * M := by
    rw [abs_mul]
    exact mul_le_mul (ha' y) (abs_realPeriodicMollify_le ε hg_cont.aestronglyMeasurable hM hg_bd y)
      (abs_nonneg _) hK
  exact (abs_sub _ _).trans (by linarith)

/-- Restriction of a strong `(1.0.1)` solution to a subset of its time domain. -/
theorem IsStrongSolutionOn.mono {b c : ℝ} {p : ℕ} {J₁ J₂ : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J₂ u) (hsub : J₁ ⊆ J₂) :
    IsStrongSolutionOn b c p J₁ u := by
  rw [isStrongSolutionOn_iff] at hu ⊢
  rcases hu with ⟨hc, ut, hut_c, hut_d, hpde⟩
  exact ⟨hc.mono hsub, ut, hut_c.mono hsub,
    fun t ht ↦ (hut_d t (hsub ht)).mono hsub, fun t ht ↦ hpde t (hsub ht)⟩

/-- Exact Lagrangian momentum transport `(template.tex:293)` on `[0, t₁]`:
$m(t, \gamma(t, x)) \, Q(t, x)^{b/(pc)} = m_0(x)$. -/
theorem momentum_transport_eq {b c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c ≠ 0) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsStrongSolutionOn b c p (Icc 0 t₁) u) {t : ℝ} (ht : t ∈ Icc 0 t₁) (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t))
        (charFlowOnIcc c p u ht₁ hu.continuousOn t x) *
      (charJacobian c p u ht₁ hu.continuousOn t x) ^ (b / ((p : ℝ) * c)) =
      PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x := by
  have hmom := (isStrongSolutionOn_iff_isMomentumSolutionOn b c hp (Icc 0 t₁) u).mp hu
  rw [isMomentumSolutionOn_iff] at hmom
  rcases hmom with ⟨hu_icc, ut, hut_icc, hut_der, hpde⟩
  let γ : ℝ → ℝ := fun τ ↦ charFlowOnIcc c p u ht₁ hu.continuousOn τ x
  let Q : ℝ → ℝ := fun τ ↦ charJacobian c p u ht₁ hu.continuousOn τ x
  let m : ℝ → PeriodicSobolev 1 1 1 := fun τ ↦ momentum (u τ)
  let α : ℝ := b / ((p : ℝ) * c)
  let F : ℝ → ℝ → ℝ := fun ε τ ↦
    PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.mollifyL ε 1 2 (m τ)) (γ τ) *
      Q τ ^ α
  let G : ℝ → ℝ → ℝ := fun ε τ ↦
    (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.mollifyL ε 0 2 (PeriodicSobolev.helmholtzL 0 (ut τ))) (γ τ) +
      deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (PeriodicSobolev.mollifyL ε 1 2 (m τ)))
        (γ τ) * charVel c p u τ (γ τ) +
      α * charVelDeriv c p u τ (γ τ) *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
          (PeriodicSobolev.mollifyL ε 1 2 (m τ)) (γ τ)) * Q τ ^ α
  have hm_cont : ContinuousOn m (Icc 0 t₁) := by
    simpa only [m, momentum_def, Function.comp_def] using
      (PeriodicSobolev.helmholtzL 1).continuous.comp_continuousOn hu_icc
  have hγ_cont := continuousOn_charFlowOnIcc_time c p ht₁ hu.continuousOn x
  have hQ_cont := continuousOn_charJacobian_time c p ht₁ hu.continuousOn x
  have hF_der : ∀ ε : ℝ, ∀ τ ∈ Icc 0 t₁, HasDerivWithinAt (F ε) (G ε τ) (Icc 0 t₁) τ := by
    intro ε τ hτ
    let L := (PeriodicSobolev.mollifyL ε 0 2).comp (PeriodicSobolev.helmholtzL 0)
    have hfac : (fun s ↦ PeriodicSobolev.mollifyL ε 1 2 (m s)) =
        fun s ↦ L (PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u s)) := funext fun s ↦ by
      dsimp only [L, m, ContinuousLinearMap.comp_apply]
      rw [momentum_def, ← PeriodicSobolev.mollifyL_toLower ε 2 (by omega : 0 ≤ 1),
        toLower_helmholtzL (by omega : 0 ≤ 1)]
    have hm_der : HasDerivWithinAt (fun s ↦ PeriodicSobolev.mollifyL ε 1 2 (m s))
        (PeriodicSobolev.mollifyL ε 0 2 (PeriodicSobolev.helmholtzL 0 (ut τ))) (Icc 0 t₁) τ := by
      rw [hfac]; exact L.hasFDerivAt.comp_hasDerivWithinAt τ (hut_der τ hτ)
    have hQ_pos := charJacobian_pos c p ht₁ hu.continuousOn τ x
    have hQ_der : HasDerivWithinAt (fun s ↦ Q s ^ α)
        (α * charVelDeriv c p u τ (γ τ) * Q τ ^ α) (Icc 0 t₁) τ := by
      convert (hasDerivWithinAt_charJacobian c p ht₁ hu.continuousOn hτ x).rpow_const
        (Or.inl hQ_pos.ne') using 1
      have hpow : Q τ * Q τ ^ (α - 1) = Q τ ^ α := by
        calc Q τ * Q τ ^ (α - 1) = Q τ ^ (1 : ℝ) * Q τ ^ (α - 1) := by rw [Real.rpow_one]
          _ = Q τ ^ (1 + (α - 1)) := (Real.rpow_add hQ_pos 1 (α - 1)).symm
          _ = Q τ ^ α := by ring_nf
      rw [show charVelDeriv c p u τ (γ τ) * Q τ * α * Q τ ^ (α - 1) =
        α * charVelDeriv c p u τ (γ τ) * (Q τ * Q τ ^ (α - 1)) by ring, hpow]
    convert (hasDerivWithinAt_evalLift_comp hm_der
      (hasDerivWithinAt_charFlowOnIcc c p ht₁ hu.continuousOn hτ x)).mul hQ_der using 1
    dsimp only [G]; ring
  have hG_cont : ∀ ε : ℝ, ContinuousOn (G ε) (Icc 0 t₁) := fun ε ↦ by
    have hγ_lift {k : ℕ} (hk : 1 ≤ k) {w : ℝ → PeriodicSobolev 1 1 k}
        (hw : ContinuousOn w (Icc 0 t₁)) :
        ContinuousOn (fun τ ↦ PeriodicSobolev.evalLift hk (w τ) (γ τ)) (Icc 0 t₁) :=
      (continuousOn_evalLift_prod hk hw).comp (continuousOn_id.prodMk hγ_cont)
        fun _ h ↦ ⟨h, mem_univ _⟩
    have hm_mol := (PeriodicSobolev.mollifyL ε 1 2).continuous.comp_continuousOn hm_cont
    have ht1 := hγ_lift (by omega : 1 ≤ 2) (((PeriodicSobolev.mollifyL ε 0 2).comp
      (PeriodicSobolev.helmholtzL 0)).continuous.comp_continuousOn hut_icc)
    have ht2a : ContinuousOn (fun τ ↦ deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
        (PeriodicSobolev.mollifyL ε 1 2 (m τ))) (γ τ)) (Icc 0 t₁) := by
      rw [show (fun τ ↦ deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
          (PeriodicSobolev.mollifyL ε 1 2 (m τ))) (γ τ)) = fun τ ↦
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
            (PeriodicSobolev.derivL 1 (PeriodicSobolev.mollifyL ε 1 2 (m τ))) (γ τ) from
        funext fun τ ↦ PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1) _ _]
      exact hγ_lift (by omega : 1 ≤ 1)
        ((PeriodicSobolev.derivL 1).continuous.comp_continuousOn hm_mol)
    have ht3 := ((continuousOn_charVelDeriv_along c p subset_rfl hu_icc hγ_cont).const_mul α).mul
      (hγ_lift (by omega : 1 ≤ 2) hm_mol)
    exact ((ht1.add (ht2a.mul (continuousOn_charVel_along c p subset_rfl hu.continuousOn
      hγ_cont))).add ht3).mul (hQ_cont.rpow_const fun τ _ ↦
        Or.inl (charJacobian_pos c p ht₁ hu.continuousOn τ x).ne')
  have hint_eq (ε : ℝ) : ∫ s in (0 : ℝ)..t, G ε s = F ε t - F ε 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ ((hF_der ε s (Icc_subset_Icc_right ht.2 hs)).mono
        (Icc_subset_Icc_right ht.2)).continuousWithinAt)
      (fun s hs ↦ (hF_der ε s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (((hG_cont ε).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
        (μ := volume) ht.1)
  have hG_eq {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : τ ∈ Icc 0 t₁) :
      G ε τ =
        (-(realPeriodicMollifyDeriv ε (fun z ↦ charVel c p u τ z *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ) z) (γ τ) -
          charVel c p u τ (γ τ) *
            realPeriodicMollifyDeriv ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ) -
          charVelDeriv c p u τ (γ τ) *
            realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ)) +
        (1 - α) *
          (realPeriodicMollify ε (fun z ↦ charVelDeriv c p u τ z *
            PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ) z) (γ τ) -
          charVelDeriv c p u τ (γ τ) *
            realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ))) *
        Q τ ^ α := by
    have hmp := mollify_pde_eval hε b c hp hc (u τ) (ut τ) (hpde τ hτ) (γ τ)
    dsimp only [G, m, α]; simp only [charVel_apply, charVelDeriv_apply]
    rw [mul_comm (deriv _ (γ τ)) _, hmp]
  have hQα_cont : ContinuousOn (fun τ : ℝ ↦ |Q τ ^ α|) (Icc 0 t₁) :=
    (hQ_cont.rpow_const fun τ _ ↦ Or.inl (charJacobian_pos c p ht₁ hu.continuousOn τ x).ne').abs
  obtain ⟨τq, _, hQ_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht₁⟩ hQα_cont
  obtain ⟨C₁, hC₁, hB₁⟩ := PeriodicSobolev.exists_norm_evalLift_le (by omega : 1 ≤ 1)
  obtain ⟨τm, _, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht₁⟩ hm_cont.norm
  let M_m : ℝ := C₁ * ‖m τm‖
  have hMm_nn : 0 ≤ M_m := mul_nonneg hC₁.le (norm_nonneg _)
  have hm_bd : ∀ τ ∈ Icc 0 t₁, ∀ y : ℝ,
      |PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ) y| ≤ M_m := fun τ hτ y ↦
    (hB₁ (m τ) y).trans (mul_le_mul_of_nonneg_left (hm_max hτ) hC₁.le)
  obtain ⟨_, K₀_nn, hbounds⟩ := exists_charVel_norm_and_deriv_bounds c p ht₁ hu_icc
  obtain ⟨C_K, _, hCK_bd⟩ := exists_const_integral_abs_mul_deriv_periodicMollifyKernel
  let B : ℝ := ((C_K + 1) * (K₀_nn : ℝ) * M_m + |1 - α| * (2 * ((K₀_nn : ℝ) * M_m))) *
    |Q τq ^ α|
  have hVd_c (τ : ℝ) : Continuous
      (fun z ↦ charVelDeriv c p u τ z * PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ) z) :=
    ((continuous_const.mul ((PeriodicSobolev.continuous_evalLift _ (u τ)).pow _)).mul
      (PeriodicSobolev.continuous_evalLift _ _)).mul (PeriodicSobolev.continuous_evalLift _ _)
  have hG_bd : ∀ {ε : ℝ}, 0 < ε → ∀ τ ∈ Icc 0 t₁, |G ε τ| ≤ B := fun {ε} hε τ hτ ↦ by
    rw [hG_eq hε hτ, abs_mul]
    have hcomm := abs_mollifyDeriv_comm_rem_le hε K₀_nn.2 hMm_nn (hCK_bd hε)
      (hasDerivAt_charVel c p u τ) (fun y ↦ (hbounds τ hτ y).2)
      (PeriodicSobolev.continuous_evalLift _ (m τ)) (hm_bd τ hτ) (γ τ)
    have hrem := abs_mollify_mul_sub_le (ε := ε) K₀_nn.2 hMm_nn (fun y ↦ (hbounds τ hτ y).2)
      (PeriodicSobolev.continuous_evalLift _ (m τ)) (hm_bd τ hτ) (hVd_c τ) (γ τ)
    set t1 := realPeriodicMollifyDeriv ε (fun z ↦ charVel c p u τ z *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ) z) (γ τ) -
      charVel c p u τ (γ τ) *
        realPeriodicMollifyDeriv ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ) -
      charVelDeriv c p u τ (γ τ) *
        realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ)
    set t2 := realPeriodicMollify ε (fun z ↦ charVelDeriv c p u τ z *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ) z) (γ τ) -
      charVelDeriv c p u τ (γ τ) *
        realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ)
    have hbr : |-t1 + (1 - α) * t2| ≤ (C_K + 1) * (K₀_nn : ℝ) * M_m +
        |1 - α| * (2 * ((K₀_nn : ℝ) * M_m)) := by
      calc |-t1 + (1 - α) * t2|
          ≤ |-t1| + |(1 - α) * t2| := abs_add_le (-t1) ((1 - α) * t2)
        _ = |t1| + |1 - α| * |t2| := by rw [abs_neg, abs_mul]
        _ ≤ (C_K + 1) * (K₀_nn : ℝ) * M_m + |1 - α| * (2 * ((K₀_nn : ℝ) * M_m)) :=
            add_le_add hcomm (mul_le_mul_of_nonneg_left hrem (abs_nonneg _))
    exact mul_le_mul hbr (hQ_max hτ) (abs_nonneg _) (by positivity)
  have hG_lim : ∀ τ ∈ Icc 0 t₁, Tendsto (fun ε ↦ G ε τ) (𝓝[>] 0) (𝓝 0) := fun τ hτ ↦ by
    have ha_cd : ContDiff ℝ 1 (charVel c p u τ) := by
      rw [charVel_def]; exact contDiff_const.mul
        (((PeriodicSobolev.contDiff_evalLift (by omega : 1 ≤ 3) (u τ)).of_le (by norm_num)).pow p)
    have ha_per : Function.Periodic (charVel c p u τ) 1 := fun z ↦ by
      simp only [charVel_apply, PeriodicSobolev.periodic_evalLift _ (u τ) z]
    have hm_c := PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 1) (m τ)
    have hm_p := PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 1) (m τ)
    have hcomm_lim : Tendsto (fun ε ↦ realPeriodicMollifyDeriv ε (fun z ↦ charVel c p u τ z *
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ) z) (γ τ) -
      charVel c p u τ (γ τ) *
        realPeriodicMollifyDeriv ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ) -
      charVelDeriv c p u τ (γ τ) *
        realPeriodicMollify ε (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m τ)) (γ τ))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [(hasDerivAt_charVel c p u τ (γ τ)).deriv] using
        tendsto_realPeriodicMollifyDeriv_mul_comm_nhdsWithin ha_cd ha_per hm_c hm_p (γ τ)
    have hrem_lim := tendsto_realPeriodicMollify_mul_sub_nhdsWithin
      (periodic_charVelDeriv c p u τ) hm_c hm_p (hVd_c τ) (γ τ)
    refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ (hG_eq hε hτ).symm) ?_
    simpa only [neg_zero, mul_zero, add_zero, zero_mul] using
      ((hcomm_lim.neg.add (hrem_lim.const_mul (1 - α))).mul_const (Q τ ^ α))
  have hG_int_lim : Tendsto (fun ε ↦ ∫ s in (0 : ℝ)..t, G ε s) (𝓝[>] 0) (𝓝 0) := by
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in (0 : ℝ)..t, (0 : ℝ)) by simp]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun _ ↦ B) (eventually_mem_nhdsWithin.mono fun ε _ ↦ (uIoc_of_le ht.1 ▸
        ((hG_cont ε).mono (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_right ht.2)))).aestronglyMeasurable measurableSet_uIoc)
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs]
        exact hG_bd hε s ⟨hs.1.le, hs.2.trans ht.2⟩)
      intervalIntegrable_const (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; exact hG_lim s ⟨hs.1.le, hs.2.trans ht.2⟩)
  have hrhs_lim : Tendsto (fun ε ↦ F ε t - F ε 0) (𝓝[>] 0)
      (𝓝 (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m t) (γ t) * Q t ^ α -
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (m 0) x)) := by
    have h0 : γ 0 = x := charFlowOnIcc_zero c p ht₁ hu.continuousOn x
    have hq0 : Q 0 ^ α = 1 := by simp [Q]
    exact ((tendsto_evalLift_mollifyL (m t) (γ t)).mul_const (Q t ^ α)).sub
      (by simpa only [F, h0, hq0, mul_one] using tendsto_evalLift_mollifyL (m 0) x)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hrhs_lim.congr fun ε ↦ (hint_eq ε).symm) hG_int_lim)

/-- Exact Lagrangian momentum transport `(template.tex:293)` expressed via `charFlow`. -/
theorem momentum_transport_eq_charFlow {b c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c ≠ 0)
    {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    {t : ℝ} (ht₀ : 0 ≤ t) (hsub : Icc 0 t ⊆ J) (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t))
        (charFlow c p u hu.continuousOn t x) *
      (Real.exp (∫ s in (0 : ℝ)..t,
        charVelDeriv c p u s (charFlow c p u hu.continuousOn s x))) ^ (b / ((p : ℝ) * c)) =
      PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x := by
  have hu_icc := hu.mono hsub
  have htr := momentum_transport_eq hp hc ht₀ hu_icc (right_mem_Icc.mpr ht₀) x
  have hQ : Real.exp (∫ s in (0 : ℝ)..t,
        charVelDeriv c p u s (charFlow c p u hu.continuousOn s x)) =
      charJacobian c p u ht₀ hu_icc.continuousOn t x := by
    dsimp only [charJacobian]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht₀] at hs
    rw [charFlow_eq_charFlowOnIcc c p hu.continuousOn ht₀ hsub hs x]
  simpa only [charFlow_eq_charFlowOnIcc c p hu.continuousOn ht₀ hsub (right_mem_Icc.mpr ht₀) x,
    hQ] using htr

private lemma sign_mul_pos {a b : ℝ} (hb : 0 < b) : Real.sign (a * b) = Real.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos (mul_pos ha hb)]

/-- Pointwise sign preservation of momentum along characteristics:
$\mathrm{sign}(m(t, \gamma(t, x))) = \mathrm{sign}(m_0(x))$. -/
theorem sign_momentum_transport_eq {b c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c ≠ 0)
    {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    {t : ℝ} (ht₀ : 0 ≤ t) (hsub : Icc 0 t ⊆ J) (x : ℝ) :
    Real.sign (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t))
        (charFlow c p u hu.continuousOn t x)) =
      Real.sign (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x) := by
  have htr := momentum_transport_eq_charFlow hp hc hu ht₀ hsub x
  rw [← htr, sign_mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)]

end MomentumTransport

/-! ### 5. Momentum and Solution Sign Preservation (`thm3.1`, `cor3.1`) -/

section SignPreservation

/-- Global non-negativity of the momentum $m(t, \cdot)$ from $m_0 \ge 0$ (`thm3.1`). -/
theorem momentum_nonneg_of_isStrongSolutionOn {b c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c ≠ 0)
    {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hm₀ : ∀ x : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x)
    {t : ℝ} (ht₀ : 0 ≤ t) (hsub : Icc 0 t ⊆ J) (y : ℝ) :
    0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) y := by
  obtain ⟨x, hx⟩ := surjective_charFlow c p hu.continuousOn ht₀ hsub y
  dsimp only at hx
  have htr := momentum_transport_eq_charFlow hp hc hu ht₀ hsub x
  rw [hx] at htr
  exact nonneg_of_mul_nonneg_left (htr.symm ▸ hm₀ x) (Real.rpow_pos_of_pos (Real.exp_pos _) _)

/-- Global non-positivity of the momentum $m(t, \cdot)$ from $m_0 \le 0$ (`thm3.1`). -/
theorem momentum_nonpos_of_isStrongSolutionOn {b c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c ≠ 0)
    {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u)
    (hm₀ : ∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x ≤ 0)
    {t : ℝ} (ht₀ : 0 ≤ t) (hsub : Icc 0 t ⊆ J) (y : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) y ≤ 0 := by
  obtain ⟨x, hx⟩ := surjective_charFlow c p hu.continuousOn ht₀ hsub y
  dsimp only at hx
  have htr := momentum_transport_eq_charFlow hp hc hu ht₀ hsub x
  rw [hx] at htr
  exact nonpos_of_mul_nonpos_left (htr.symm ▸ hm₀ x) (Real.rpow_pos_of_pos (Real.exp_pos _) _)

/-- Preservation of `NonSignChanging` for the momentum $m(t, \cdot)$. -/
theorem momentum_nonSignChanging_of_isStrongSolutionOn {b c : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hc : c ≠ 0) {J : Set ℝ} {u : ℝ → PeriodicSobolev 1 1 3}
    (hu : IsStrongSolutionOn b c p J u)
    (hm₀ : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))))
    {t : ℝ} (ht₀ : 0 ≤ t) (hsub : Icc 0 t ⊆ J) :
    NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t))) := by
  rcases (nonSignChanging_iff _).mp hm₀ with hnn | hnp
  · exact (nonSignChanging_iff _).mpr
      (Or.inl (momentum_nonneg_of_isStrongSolutionOn hp hc hu hnn ht₀ hsub))
  · exact (nonSignChanging_iff _).mpr
      (Or.inr (momentum_nonpos_of_isStrongSolutionOn hp hc hu hnp ht₀ hsub))

/-- **Theorem 3.1 (`thm3.1`, `template.tex:252`)**: along any strong solution of `(1.0.1)` on
$[0, T)$ with `StandingParams b c p`, non-negativity, non-positivity, and `NonSignChanging` of the
initial momentum $m_0 = u_0 - u_0''$ are preserved for all $t \in [0, T)$. -/
theorem thm3_1 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {T : ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p (Ico 0 T) u) :
    ((∀ x : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x) →
        ∀ t ∈ Ico 0 T, ∀ x : ℝ,
          0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x) ∧
      ((∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x ≤ 0) →
        ∀ t ∈ Ico 0 T, ∀ x : ℝ,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x ≤ 0) ∧
      (NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))) →
        ∀ t ∈ Ico 0 T,
          NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)))) :=
  ⟨fun hnn _ ht ↦ momentum_nonneg_of_isStrongSolutionOn hparams.one_le_p hparams.pos_c.ne'
      hu hnn ht.1 (Icc_subset_Ico_right ht.2),
    fun hnp _ ht ↦ momentum_nonpos_of_isStrongSolutionOn hparams.one_le_p hparams.pos_c.ne'
      hu hnp ht.1 (Icc_subset_Ico_right ht.2),
    fun hns _ ht ↦ momentum_nonSignChanging_of_isStrongSolutionOn hparams.one_le_p
      hparams.pos_c.ne' hu hns ht.1 (Icc_subset_Ico_right ht.2)⟩

/-- Global version of Theorem 3.1 on `[0, ∞)`. -/
theorem thm3_1_global {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p)
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p (Ici 0) u) :
    ((∀ x : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x) →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
          0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x) ∧
      ((∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x ≤ 0) →
        ∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)) x ≤ 0) ∧
      (NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))) →
        ∀ t ∈ Ici (0 : ℝ),
          NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u t)))) :=
  ⟨fun hnn _ ht ↦ momentum_nonneg_of_isStrongSolutionOn hparams.one_le_p hparams.pos_c.ne'
      hu hnn ht fun _ hs ↦ hs.1,
    fun hnp _ ht ↦ momentum_nonpos_of_isStrongSolutionOn hparams.one_le_p hparams.pos_c.ne'
      hu hnp ht fun _ hs ↦ hs.1,
    fun hns _ ht ↦ momentum_nonSignChanging_of_isStrongSolutionOn hparams.one_le_p
      hparams.pos_c.ne' hu hns ht fun _ hs ↦ hs.1⟩

/-- Non-negativity of $w \in H^3(\mathbb{S})$ from non-negativity of $m = \Lambda^2 w$. -/
theorem u_nonneg_of_momentum_nonneg {w : PeriodicSobolev 1 1 3}
    (hm : ∀ y : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w) y) (x : ℝ) :
    0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w x := by
  have hw : w = PeriodicSobolev.helmholtzInvL 1 (momentum w) := by
    rw [momentum_def, PeriodicSobolev.helmholtzInvL_helmholtzL]
  conv_rhs => rw [hw]
  rw [PeriodicSobolev.evalLift_helmholtzInvL (by omega : 1 ≤ 1)]
  exact Fourier.unitHelmholtzConv_nonneg_of_nonneg
    ((PeriodicSobolev.continuous_evalLift _ (momentum w)).intervalIntegrable 0 1)
    (fun y _ ↦ hm y) x

/-- Non-positivity of $w \in H^3(\mathbb{S})$ from non-positivity of $m = \Lambda^2 w$. -/
theorem u_nonpos_of_momentum_nonpos {w : PeriodicSobolev 1 1 3}
    (hm : ∀ y : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w) y ≤ 0) (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w x ≤ 0 := by
  have h := u_nonneg_of_momentum_nonneg (w := -w) (fun y ↦ by
    rw [momentum_def, map_neg, ← momentum_def, PeriodicSobolev.evalLift_neg]
    exact neg_nonneg.mpr (hm y)) x
  rwa [PeriodicSobolev.evalLift_neg, neg_nonneg] at h

/-- Strict positivity of $w \in H^3(\mathbb{S})$ when $w \neq 0$ and $\Lambda^2 w \ge 0$. -/
theorem u_pos_of_momentum_nonneg_of_ne_zero {w : PeriodicSobolev 1 1 3} (hw : w ≠ 0)
    (hm : ∀ y : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w) y) (x : ℝ) :
    0 < PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w x := by
  have hm_pos : ∃ x₀ : ℝ, 0 < PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w) x₀ := by
    by_contra h; push Not at h
    have hm0 : momentum w = 0 := PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1)
      (funext fun y ↦ by rw [PeriodicSobolev.evalLift_zero]; exact le_antisymm (h y) (hm y))
    apply hw; rw [← PeriodicSobolev.helmholtzInvL_helmholtzL 1 w, ← momentum_def, hm0, map_zero]
  obtain ⟨x₀, hx₀⟩ := hm_pos
  have hw_eq : w = PeriodicSobolev.helmholtzInvL 1 (momentum w) := by
    rw [momentum_def, PeriodicSobolev.helmholtzInvL_helmholtzL]
  conv_rhs => rw [hw_eq]
  rw [PeriodicSobolev.evalLift_helmholtzInvL (by omega : 1 ≤ 1)]
  exact Fourier.unitHelmholtzConv_pos_of_nonneg
    (PeriodicSobolev.continuous_evalLift _ (momentum w))
    (PeriodicSobolev.periodic_evalLift _ (momentum w)) hm hx₀ x

/-- Strict negativity of $w \in H^3(\mathbb{S})$ when $w \neq 0$ and $\Lambda^2 w \le 0$. -/
theorem u_neg_of_momentum_nonpos_of_ne_zero {w : PeriodicSobolev 1 1 3} (hw : w ≠ 0)
    (hm : ∀ y : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum w) y ≤ 0) (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 3) w x < 0 := by
  have h := u_pos_of_momentum_nonneg_of_ne_zero (neg_ne_zero.mpr hw) (fun y ↦ by
    rw [momentum_def, map_neg, ← momentum_def, PeriodicSobolev.evalLift_neg]
    exact neg_nonneg.mpr (hm y)) x
  rwa [PeriodicSobolev.evalLift_neg, neg_pos] at h

/-- **Corollary 3.1 (`cor3.1`, weak sign preservation, `template.tex:296`)**: if $m_0 \ge 0$ or
$m_0 \le 0$ or $m_0$ does not change sign, then $u(t, \cdot)$ inherits the same global sign on
$[0, T)$. -/
theorem cor3_1 {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {T : ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p (Ico 0 T) u) :
    ((∀ x : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x) →
        ∀ t ∈ Ico 0 T, ∀ x : ℝ,
          0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x) ∧
      ((∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x ≤ 0) →
        ∀ t ∈ Ico 0 T, ∀ x : ℝ,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x ≤ 0) ∧
      (NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0))) →
        ∀ t ∈ Ico 0 T,
          NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t))) := by
  obtain ⟨hpos, hneg, hns⟩ := thm3_1 hparams hu
  refine ⟨fun hm0 t ht x ↦ u_nonneg_of_momentum_nonneg (hpos hm0 t ht) x,
    fun hm0 t ht x ↦ u_nonpos_of_momentum_nonpos (hneg hm0 t ht) x, fun hm0 t ht ↦ ?_⟩
  rcases (nonSignChanging_iff _).mp (hns hm0 t ht) with hnn | hnp
  · exact (nonSignChanging_iff _).mpr (Or.inl (u_nonneg_of_momentum_nonneg hnn))
  · exact (nonSignChanging_iff _).mpr (Or.inr (u_nonpos_of_momentum_nonpos hnp))

/-- **Corollary 3.1 (`cor3.1`, strict sign preservation, `template.tex:296`)**: for
$u_0 \not\equiv 0$ and non-sign-changing $m_0$, $u(t, x)$ and $u_0(x)$ have the same strict sign
($> 0$ or $< 0$) and $u(t) \ne 0$, $m(t) \ne 0$ for all $t \in [0, T)$. -/
theorem cor3_1_strict {b c : ℝ} {p : ℕ} (hparams : StandingParams b c p) {T : ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p (Ico 0 T) u)
    (hu0 : u 0 ≠ 0)
    (hm0 : NonSignChanging (PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)))) :
    (∀ t ∈ Ico 0 T, u t ≠ 0 ∧ momentum (u t) ≠ 0) ∧
    (∀ t ∈ Ico 0 T, ∀ x y : ℝ,
      Real.sign (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x) =
        Real.sign (PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) y)) ∧
    ((∀ x : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x) →
      (∀ x : ℝ, 0 < PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x) ∧
        (∀ t ∈ Ico 0 T, ∀ x : ℝ,
          0 < PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x)) ∧
    ((∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x ≤ 0) →
      (∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x < 0) ∧
        (∀ t ∈ Ico 0 T, ∀ x : ℝ,
          PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x < 0)) := by
  have hm0_ne : momentum (u 0) ≠ 0 := fun h0 ↦ hu0 (by
    rw [← PeriodicSobolev.helmholtzInvL_helmholtzL 1 (u 0), ← momentum_def, h0, map_zero])
  have hm_ne : ∀ t ∈ Ico 0 T, momentum (u t) ≠ 0 := fun t ht hmt ↦ by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ,
        PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hm0_ne (PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1)
        (funext fun x ↦ by rw [PeriodicSobolev.evalLift_zero]; exact h x))
    have htr := momentum_transport_eq_charFlow hparams.one_le_p hparams.pos_c.ne' hu ht.1
      (Icc_subset_Ico_right ht.2) x₀
    rw [hmt, PeriodicSobolev.evalLift_zero, zero_mul] at htr; exact hx₀ htr.symm
  have hu_ne : ∀ t ∈ Ico 0 T, u t ≠ 0 := fun t ht hut ↦
    hm_ne t ht (by rw [momentum_def, hut, map_zero])
  have hpos : (∀ x : ℝ, 0 ≤ PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x) →
      (∀ x : ℝ, 0 < PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x) ∧
        (∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 < PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x) :=
    fun hnn ↦ ⟨u_pos_of_momentum_nonneg_of_ne_zero hu0 hnn,
      fun t ht ↦ u_pos_of_momentum_nonneg_of_ne_zero (hu_ne t ht)
        ((thm3_1 hparams hu).1 hnn t ht)⟩
  have hneg : (∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 1) (momentum (u 0)) x ≤ 0) →
      (∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u 0) x < 0) ∧
        (∀ t ∈ Ico 0 T, ∀ x : ℝ, PeriodicSobolev.evalLift (by omega : 1 ≤ 3) (u t) x < 0) :=
    fun hnp ↦ ⟨u_neg_of_momentum_nonpos_of_ne_zero hu0 hnp,
      fun t ht ↦ u_neg_of_momentum_nonpos_of_ne_zero (hu_ne t ht)
        ((thm3_1 hparams hu).2.1 hnp t ht)⟩
  refine ⟨fun t ht ↦ ⟨hu_ne t ht, hm_ne t ht⟩, fun t ht x y ↦ ?_, hpos, hneg⟩
  rcases (nonSignChanging_iff _).mp hm0 with hnn | hnp
  · obtain ⟨h0, ht_pos⟩ := hpos hnn
    rw [Real.sign_of_pos (ht_pos t ht x), Real.sign_of_pos (h0 y)]
  · obtain ⟨h0, ht_neg⟩ := hneg hnp
    rw [Real.sign_of_neg (ht_neg t ht x), Real.sign_of_neg (h0 y)]

end SignPreservation

end Papers.arxiv_2202_07110
