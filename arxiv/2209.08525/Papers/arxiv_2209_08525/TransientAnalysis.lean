module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Papers.arxiv_2209_08525.SemidiscreteBlocks

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Transient Error Measures and Implicit `θ`-Method Time Integration Stability

This module formalizes under standard Lean axioms the error norms and implicit time-integration
theory from Section 3 ("Numerical experiments") of Balázs Tóth, Zsombor Molnár, and Róbert Kovács,
*Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
thermodynamics* (`arXiv:2209.08525v2`). It covers:

* Continuous and discrete maximum-norm relative error measures (`intervalMaxNorm`,
  `relMaxErrorCont`, `discreteMaxNorm`, `relMaxErrorDiscrete`).
* Implicit $\theta$-method time integration (Hughes 1987) of the semidiscrete MCV and
  Guyer--Krumhansl block systems built on `NumericalAnalysis.thetaWeight`, including strict
  quadratic positivity of step matrices, unique step solvability (`∃!`), exact single-step energy
  balance via `NumericalAnalysis.inner_sub_thetaWeight`, and unconditional discrete energy
  stability (`0 ≤ θ`).

## Main declarations

* Error norms: `intervalMaxNorm`, `relMaxErrorCont`, `discreteMaxNorm`, `relMaxErrorDiscrete`,
  `discreteMaxNorm_sample_le_intervalMaxNorm`, `discreteMaxNorm_uniformGrid_le_intervalMaxNorm`.
* Implicit $\theta$-method: `mcvThetaStep`, `mcvPosThetaStep`, `gkThetaStep`, `gkPosThetaStep`,
  `mcvStepMatrix`, `mcvPosStepMatrix`, `gkStepMatrix`, `gkPosStepMatrix`,
  `dotProduct_mcvPosStepMatrix_mulVec_pos`, `dotProduct_gkPosStepMatrix_mulVec_pos`,
  `mcvStepMatrix_mulVec_bijective`, `isUnit_mcvStepMatrix_det`, `gkStepMatrix_mulVec_bijective`,
  `isUnit_gkStepMatrix_det`, `existsUnique_mcvThetaStep`, `existsUnique_gkThetaStep`,
  `mcvDiscreteEnergy`, `gkDiscreteEnergy`, `mcvDiscreteEnergy_step_balance`,
  `gkDiscreteEnergy_step_balance`, `mcvDiscreteEnergy_telescoping_le`,
  `gkDiscreteEnergy_telescoping_le`.

## Source correspondence

* Section 3: `intervalMaxNorm`, `relMaxErrorCont`, `discreteMaxNorm`,
  `relMaxErrorDiscrete`.
* Section 3 (implicit $\theta$-method for Section 2 mixed systems): `mcvThetaStep`, `gkThetaStep`,
  `mcvStepMatrix`, `gkStepMatrix`, `existsUnique_mcvThetaStep`, `existsUnique_gkThetaStep`,
  `mcvDiscreteEnergy_step_balance`, `gkDiscreteEnergy_step_balance`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Finset MeasureTheory Set
open scoped InnerProductSpace Matrix

/-! ### Section 3: Maximum-Norm Relative Error Measures -/

section ErrorMeasures

/-- Continuous maximum norm `sup_{t ∈ [t₀, t₁]} |f t|` on a closed time interval. -/
@[expose] def intervalMaxNorm (t₀ t₁ : ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun t ↦ |f t|) '' Set.Icc t₀ t₁)
theorem intervalMaxNorm_def (t₀ t₁ : ℝ) (f : ℝ → ℝ) :
    intervalMaxNorm t₀ t₁ f = sSup ((fun t ↦ |f t|) '' Set.Icc t₀ t₁) := rfl

/-- Continuous relative error in the maximum norm over `[t₀, t₁]`. -/
@[expose] def relMaxErrorCont (t₀ t₁ : ℝ) (f f_ref : ℝ → ℝ) : ℝ :=
  intervalMaxNorm t₀ t₁ (fun t ↦ f t - f_ref t) / intervalMaxNorm t₀ t₁ f_ref
theorem relMaxErrorCont_def (t₀ t₁ : ℝ) (f f_ref : ℝ → ℝ) :
    relMaxErrorCont t₀ t₁ f f_ref =
      intervalMaxNorm t₀ t₁ (fun t ↦ f t - f_ref t) / intervalMaxNorm t₀ t₁ f_ref := rfl

private lemma intervalMaxNorm_bddAbove {t₀ t₁ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) : BddAbove ((fun t ↦ |f t|) '' Set.Icc t₀ t₁) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
private lemma intervalMaxNorm_image_nonempty {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (f : ℝ → ℝ) :
    ((fun t ↦ |f t|) '' Set.Icc t₀ t₁).Nonempty := ⟨|f t₀|, t₀, Set.left_mem_Icc.mpr ht, rfl⟩

/-- Nonnegativity of `intervalMaxNorm`. -/
theorem intervalMaxNorm_nonneg (t₀ t₁ : ℝ) (f : ℝ → ℝ) : 0 ≤ intervalMaxNorm t₀ t₁ f :=
  Real.sSup_nonneg (by rintro y ⟨t, _, rfl⟩; exact abs_nonneg _)
/-- Pointwise bound `|f t| ≤ intervalMaxNorm t₀ t₁ f` for continuous `f` on `[t₀, t₁]`. -/
theorem abs_le_intervalMaxNorm {t₀ t₁ t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) (ht_mem : t ∈ Set.Icc t₀ t₁) :
    |f t| ≤ intervalMaxNorm t₀ t₁ f := le_csSup (intervalMaxNorm_bddAbove hf) ⟨t, ht_mem, rfl⟩
/-- Strict positivity of `intervalMaxNorm` when `f` is continuous and nonzero on `[t₀, t₁]`. -/
theorem intervalMaxNorm_pos_of_ne_zero {t₀ t₁ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) (hne : ∃ t ∈ Set.Icc t₀ t₁, f t ≠ 0) :
    0 < intervalMaxNorm t₀ t₁ f := by
  obtain ⟨t, ht_mem, hft⟩ := hne
  exact lt_of_lt_of_le (abs_pos.mpr hft) (abs_le_intervalMaxNorm hf ht_mem)
/-- Vanishing of `intervalMaxNorm` characterizes identically zero continuous functions on nonempty
`[t₀, t₁]`. -/
theorem intervalMaxNorm_eq_zero_iff {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) :
    intervalMaxNorm t₀ t₁ f = 0 ↔ ∀ t ∈ Set.Icc t₀ t₁, f t = 0 := by
  constructor
  · intro h0 t ht_mem
    exact abs_eq_zero.mp (le_antisymm ((abs_le_intervalMaxNorm hf ht_mem).trans_eq h0)
      (abs_nonneg _))
  · intro hzero
    refine le_antisymm (csSup_le (intervalMaxNorm_image_nonempty ht f) ?_)
      (intervalMaxNorm_nonneg t₀ t₁ f)
    rintro y ⟨t, ht_mem, rfl⟩; simp [hzero t ht_mem]
/-- Triangle inequality (subadditivity) for `intervalMaxNorm` on nonempty `[t₀, t₁]`. -/
theorem intervalMaxNorm_add_le {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) (hg : ContinuousOn g (Set.Icc t₀ t₁)) :
    intervalMaxNorm t₀ t₁ (fun t ↦ f t + g t) ≤
      intervalMaxNorm t₀ t₁ f + intervalMaxNorm t₀ t₁ g := by
  refine csSup_le (intervalMaxNorm_image_nonempty ht _) ?_
  rintro y ⟨t, ht_mem, rfl⟩
  exact (abs_add_le (f t) (g t)).trans
    (add_le_add (abs_le_intervalMaxNorm hf ht_mem) (abs_le_intervalMaxNorm hg ht_mem))

/-- Nonnegativity of `relMaxErrorCont`. -/
theorem relMaxErrorCont_nonneg (t₀ t₁ : ℝ) (f f_ref : ℝ → ℝ) :
    0 ≤ relMaxErrorCont t₀ t₁ f f_ref :=
  div_nonneg (intervalMaxNorm_nonneg t₀ t₁ _) (intervalMaxNorm_nonneg t₀ t₁ _)
@[simp] theorem relMaxErrorCont_self (t₀ t₁ : ℝ) (f : ℝ → ℝ) :
    relMaxErrorCont t₀ t₁ f f = 0 := by
  rw [relMaxErrorCont_def]
  have h0 : intervalMaxNorm t₀ t₁ (fun _ ↦ (0 : ℝ)) = 0 := by
    refine le_antisymm ?_ (intervalMaxNorm_nonneg t₀ t₁ _)
    by_cases hne : ((fun _ : ℝ ↦ |(0 : ℝ)|) '' Set.Icc t₀ t₁).Nonempty
    · refine csSup_le hne ?_; rintro y ⟨t, _, rfl⟩; simp
    · rw [intervalMaxNorm_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  simpa [sub_self] using div_eq_zero_iff.mpr (Or.inl h0)
/-- Vanishing of `relMaxErrorCont` characterizes exact agreement with a nonzero reference. -/
theorem relMaxErrorCont_eq_zero_iff {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f f_ref : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) (href : ContinuousOn f_ref (Set.Icc t₀ t₁))
    (hne : ∃ t ∈ Set.Icc t₀ t₁, f_ref t ≠ 0) :
    relMaxErrorCont t₀ t₁ f f_ref = 0 ↔ ∀ t ∈ Set.Icc t₀ t₁, f t = f_ref t := by
  have hpos := intervalMaxNorm_pos_of_ne_zero href hne
  have hsub : ContinuousOn (fun t ↦ f t - f_ref t) (Set.Icc t₀ t₁) := hf.sub href
  rw [relMaxErrorCont_def, div_eq_zero_iff, or_iff_left hpos.ne',
    intervalMaxNorm_eq_zero_iff ht hsub]
  exact forall₂_congr fun _ _ ↦ sub_eq_zero
/-- Triangle inequality for `relMaxErrorCont` against a common reference function. -/
theorem relMaxErrorCont_triangle {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f g f_ref : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) (hg : ContinuousOn g (Set.Icc t₀ t₁))
    (href : ContinuousOn f_ref (Set.Icc t₀ t₁)) :
    relMaxErrorCont t₀ t₁ f f_ref ≤
      intervalMaxNorm t₀ t₁ (fun t ↦ f t - g t) / intervalMaxNorm t₀ t₁ f_ref +
        relMaxErrorCont t₀ t₁ g f_ref := by
  rw [relMaxErrorCont_def, relMaxErrorCont_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (intervalMaxNorm_nonneg t₀ t₁ f_ref)
  rw [show (fun t ↦ f t - f_ref t) = fun t ↦ (f t - g t) + (g t - f_ref t) from
    funext fun _ ↦ by ring]
  exact intervalMaxNorm_add_le ht (hf.sub hg) (hg.sub href)
/-- Pointwise characterization of the bound `relMaxErrorCont t₀ t₁ f f_ref ≤ ε`. -/
theorem relMaxErrorCont_le_iff {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {f f_ref : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) (href : ContinuousOn f_ref (Set.Icc t₀ t₁))
    (hne : ∃ t ∈ Set.Icc t₀ t₁, f_ref t ≠ 0) (ε : ℝ) :
    relMaxErrorCont t₀ t₁ f f_ref ≤ ε ↔
      ∀ t ∈ Set.Icc t₀ t₁, |f t - f_ref t| ≤ ε * intervalMaxNorm t₀ t₁ f_ref := by
  have hpos := intervalMaxNorm_pos_of_ne_zero href hne
  have hsub : ContinuousOn (fun t ↦ f t - f_ref t) (Set.Icc t₀ t₁) := hf.sub href
  rw [relMaxErrorCont_def, div_le_iff₀ hpos, intervalMaxNorm_def,
    csSup_le_iff (intervalMaxNorm_bddAbove hsub) (intervalMaxNorm_image_nonempty ht _)]
  exact ⟨fun h t ht_mem ↦ h _ ⟨t, ht_mem, rfl⟩,
    fun h _ hy ↦ by obtain ⟨t, ht_mem, rfl⟩ := hy; exact h t ht_mem⟩

/-- Discrete time-grid maximum norm over `nt + 1` time levels. -/
@[expose] def discreteMaxNorm (nt : ℕ) (f : Fin (nt + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |f k|)
theorem discreteMaxNorm_def (nt : ℕ) (f : Fin (nt + 1) → ℝ) :
    discreteMaxNorm nt f = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |f k|) := rfl

/-- Discrete relative error in the maximum norm over `nt + 1` time levels. -/
@[expose] def relMaxErrorDiscrete (nt : ℕ) (f f_ref : Fin (nt + 1) → ℝ) : ℝ :=
  discreteMaxNorm nt (fun k ↦ f k - f_ref k) / discreteMaxNorm nt f_ref
theorem relMaxErrorDiscrete_def (nt : ℕ) (f f_ref : Fin (nt + 1) → ℝ) :
    relMaxErrorDiscrete nt f f_ref =
      discreteMaxNorm nt (fun k ↦ f k - f_ref k) / discreteMaxNorm nt f_ref := rfl

/-- Nonnegativity of `discreteMaxNorm`. -/
theorem discreteMaxNorm_nonneg (nt : ℕ) (f : Fin (nt + 1) → ℝ) : 0 ≤ discreteMaxNorm nt f :=
  (abs_nonneg (f 0)).trans (Finset.le_sup' (fun k ↦ |f k|) (Finset.mem_univ (0 : Fin (nt + 1))))
/-- Componentwise bound `|f k| ≤ discreteMaxNorm nt f`. -/
theorem abs_le_discreteMaxNorm (nt : ℕ) (f : Fin (nt + 1) → ℝ) (k : Fin (nt + 1)) :
    |f k| ≤ discreteMaxNorm nt f := Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ k)
/-- Strict positivity of `discreteMaxNorm` when some time level is nonzero. -/
theorem discreteMaxNorm_pos_of_ne_zero (nt : ℕ) {f : Fin (nt + 1) → ℝ} (hne : ∃ k, f k ≠ 0) :
    0 < discreteMaxNorm nt f := by
  obtain ⟨k, hk⟩ := hne; exact lt_of_lt_of_le (abs_pos.mpr hk) (abs_le_discreteMaxNorm nt f k)
/-- Vanishing of `discreteMaxNorm` characterizes the identically zero grid vector. -/
theorem discreteMaxNorm_eq_zero_iff (nt : ℕ) (f : Fin (nt + 1) → ℝ) :
    discreteMaxNorm nt f = 0 ↔ ∀ k, f k = 0 := by
  constructor
  · intro h0 k; exact abs_eq_zero.mp (le_antisymm ((abs_le_discreteMaxNorm nt f k).trans_eq h0)
      (abs_nonneg _))
  · intro hzero; exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by simp [hzero k])
      (discreteMaxNorm_nonneg nt f)
/-- Triangle inequality (subadditivity) for `discreteMaxNorm`. -/
theorem discreteMaxNorm_add_le (nt : ℕ) (f g : Fin (nt + 1) → ℝ) :
    discreteMaxNorm nt (fun k ↦ f k + g k) ≤ discreteMaxNorm nt f + discreteMaxNorm nt g :=
  Finset.sup'_le _ _ fun k _ ↦ (abs_add_le (f k) (g k)).trans
    (add_le_add (abs_le_discreteMaxNorm nt f k) (abs_le_discreteMaxNorm nt g k))
/-- Nonnegativity of `relMaxErrorDiscrete`. -/
theorem relMaxErrorDiscrete_nonneg (nt : ℕ) (f f_ref : Fin (nt + 1) → ℝ) :
    0 ≤ relMaxErrorDiscrete nt f f_ref :=
  div_nonneg (discreteMaxNorm_nonneg nt _) (discreteMaxNorm_nonneg nt _)
@[simp] theorem relMaxErrorDiscrete_self (nt : ℕ) (f : Fin (nt + 1) → ℝ) :
    relMaxErrorDiscrete nt f f = 0 := by
  have h0 : discreteMaxNorm nt (fun _ ↦ (0 : ℝ)) = 0 :=
    (discreteMaxNorm_eq_zero_iff nt _).mpr fun _ ↦ rfl
  rw [relMaxErrorDiscrete_def]; simpa [sub_self] using div_eq_zero_iff.mpr (Or.inl h0)
/-- Vanishing of `relMaxErrorDiscrete` characterizes exact agreement with a nonzero reference. -/
theorem relMaxErrorDiscrete_eq_zero_iff (nt : ℕ) {f f_ref : Fin (nt + 1) → ℝ}
    (hne : ∃ k, f_ref k ≠ 0) : relMaxErrorDiscrete nt f f_ref = 0 ↔ ∀ k, f k = f_ref k := by
  have hpos := discreteMaxNorm_pos_of_ne_zero nt hne
  rw [relMaxErrorDiscrete_def, div_eq_zero_iff, or_iff_left hpos.ne', discreteMaxNorm_eq_zero_iff]
  exact forall_congr' fun _ ↦ sub_eq_zero
/-- Triangle inequality for `relMaxErrorDiscrete` against a common discrete reference. -/
theorem relMaxErrorDiscrete_triangle (nt : ℕ) (f g f_ref : Fin (nt + 1) → ℝ) :
    relMaxErrorDiscrete nt f f_ref ≤
      discreteMaxNorm nt (fun k ↦ f k - g k) / discreteMaxNorm nt f_ref +
        relMaxErrorDiscrete nt g f_ref := by
  rw [relMaxErrorDiscrete_def, relMaxErrorDiscrete_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (discreteMaxNorm_nonneg nt f_ref)
  rw [show (fun k ↦ f k - f_ref k) = fun k ↦ (f k - g k) + (g k - f_ref k) from
    funext fun _ ↦ by ring]
  exact discreteMaxNorm_add_le nt _ _
/-- Componentwise characterization of the bound `relMaxErrorDiscrete nt f f_ref ≤ ε`. -/
theorem relMaxErrorDiscrete_le_iff (nt : ℕ) {f f_ref : Fin (nt + 1) → ℝ}
    (hne : ∃ k, f_ref k ≠ 0) (ε : ℝ) :
    relMaxErrorDiscrete nt f f_ref ≤ ε ↔ ∀ k, |f k - f_ref k| ≤ ε * discreteMaxNorm nt f_ref := by
  have hpos := discreteMaxNorm_pos_of_ne_zero nt hne
  rw [relMaxErrorDiscrete_def, div_le_iff₀ hpos, discreteMaxNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- Any discrete sampling `t : Fin (nt + 1) → ℝ` inside `[t₀, t₁]` bounds the discrete max-norm
by the continuous `intervalMaxNorm` of a continuous function `f`. -/
theorem discreteMaxNorm_sample_le_intervalMaxNorm {t₀ t₁ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) (nt : ℕ) (t : Fin (nt + 1) → ℝ)
    (ht_mem : ∀ k, t k ∈ Set.Icc t₀ t₁) :
    discreteMaxNorm nt (fun k ↦ f (t k)) ≤ intervalMaxNorm t₀ t₁ f :=
  Finset.sup'_le _ _ fun k _ ↦ abs_le_intervalMaxNorm hf (ht_mem k)

/-- Uniform time-grid specialization of `discreteMaxNorm_sample_le_intervalMaxNorm`. -/
theorem discreteMaxNorm_uniformGrid_le_intervalMaxNorm {t₀ t₁ dt : ℝ} (hdt : 0 ≤ dt)
    {nt : ℕ} (hgrid : t₀ + (nt : ℝ) * dt ≤ t₁) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁)) :
    discreteMaxNorm nt (fun k ↦ f (t₀ + (k.val : ℝ) * dt)) ≤ intervalMaxNorm t₀ t₁ f := by
  refine discreteMaxNorm_sample_le_intervalMaxNorm hf nt (fun k ↦ t₀ + (k.val : ℝ) * dt) fun k ↦ ?_
  have hk_le : (k.val : ℝ) ≤ nt := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hdt),
    by linarith [mul_le_mul_of_nonneg_right hk_le hdt]⟩

end ErrorMeasures

/-! ### Section 3: Implicit `θ`-Method Time Integration, Solvability, and Stability -/

section ThetaIntegration

variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

/-- Implicit `θ`-method single time step for the MCV semidiscrete block system, in step-size-cleared
form `A (α_next - α_curr) + dt * B (thetaWeight θ α_curr α_next) = dt * rhs`. -/
@[expose] def mcvThetaStep (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Prop :=
  mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (mcvBlockMatrixB lam hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
    dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0
theorem mcvThetaStep_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next ↔
      mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (mcvBlockMatrixB lam hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 := Iff.rfl

/-- Sign-flipped positive-energy form of `mcvThetaStep`. -/
@[expose] def mcvPosThetaStep (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Prop :=
  mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (mcvDissBlockMatrixB lam hn hmesh p *ᵥ
        NumericalAnalysis.thetaWeight θ α_curr α_next) =
    dt • Sum.elim (-(mcvLoadVec lam hn hmesh p q_ell)) 0
theorem mcvPosThetaStep_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvPosThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next ↔
      mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (mcvDissBlockMatrixB lam hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • Sum.elim (-(mcvLoadVec lam hn hmesh p q_ell)) 0 := Iff.rfl

/-- Implicit `θ`-method single time step for the Guyer--Krumhansl semidiscrete block system. -/
@[expose] def gkThetaStep (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) : Prop :=
  gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (gkBlockMatrixB lam κ hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
    dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0
theorem gkThetaStep_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next ↔
      gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (gkBlockMatrixB lam κ hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 := Iff.rfl

/-- Sign-flipped positive-energy form of `gkThetaStep`. -/
@[expose] def gkPosThetaStep (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) : Prop :=
  gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
      dt • (gkDissBlockMatrixB lam κ hn hmesh p *ᵥ
        NumericalAnalysis.thetaWeight θ α_curr α_next) =
    dt • Sum.elim (-(mcvLoadVec lam hn hmesh p q_ell)) 0
theorem gkPosThetaStep_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkPosThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next ↔
      gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (gkDissBlockMatrixB lam κ hn hmesh p *ᵥ
            NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • Sum.elim (-(mcvLoadVec lam hn hmesh p q_ell)) 0 := Iff.rfl

private lemma smul_sumElim_zero {α β : Type*} (c : ℝ) (d : α → ℝ) :
    c • Sum.elim d (0 : β → ℝ) = Sum.elim (c • d) (0 : β → ℝ) := by
  ext x; rcases x with i | j <;> simp
private lemma smul_sumElim_neg_zero {α β : Type*} (c : ℝ) (d : α → ℝ) :
    c • Sum.elim (-d) (0 : β → ℝ) = Sum.elim (-(c • d)) (0 : β → ℝ) := by
  ext x; rcases x with i | j <;> simp

/-- Equivalence between `mcvThetaStep` and its sign-flipped positive-energy form `mcvPosThetaStep`.
-/
theorem mcvThetaStep_iff_pos (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next ↔
      mcvPosThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next := by
  rw [mcvThetaStep_def, mcvPosThetaStep_def, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
    smul_sumElim_zero, smul_sumElim_neg_zero]
  exact (mcv_pos_block_matrix_eq_iff_block ρ cV τ lam hn hmesh p (α_next - α_curr)
    (dt • NumericalAnalysis.thetaWeight θ α_curr α_next)
    (dt • mcvLoadVec lam hn hmesh p q_ell) 0).symm
/-- Equivalence between `gkThetaStep` and its sign-flipped positive-energy form `gkPosThetaStep`.
-/
theorem gkThetaStep_iff_pos (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next ↔
      gkPosThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next := by
  rw [gkThetaStep_def, gkPosThetaStep_def, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
    smul_sumElim_zero, smul_sumElim_neg_zero]
  exact (gk_pos_block_matrix_eq_iff_block ρ cV τ lam κ hn hmesh p (α_next - α_curr)
    (dt • NumericalAnalysis.thetaWeight θ α_curr α_next)
    (dt • mcvLoadVec lam hn hmesh p q_ell) 0).symm

private lemma block_step_iff_dividedDiff {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (z_diff z_w rhs : ι → ℝ) :
    A *ᵥ z_diff + dt • (B *ᵥ z_w) = dt • rhs ↔ A *ᵥ ((1 / dt) • z_diff) + B *ᵥ z_w = rhs := by
  have hmul : (1 / dt) • (A *ᵥ z_diff + dt • (B *ᵥ z_w)) = A *ᵥ ((1 / dt) • z_diff) + B *ᵥ z_w := by
    rw [smul_add, Matrix.mulVec_smul, smul_smul, one_div_mul_cancel hdt, one_smul]
  constructor
  · intro h; have h1 := congrArg ((1 / dt) • ·) h
    rwa [hmul, smul_smul, one_div_mul_cancel hdt, one_smul] at h1
  · intro h; have h1 := congrArg (dt • ·) h
    rwa [smul_add, Matrix.mulVec_smul, smul_smul, mul_one_div_cancel hdt, one_smul] at h1
/-- Equivalence between `mcvThetaStep` and the divided-difference form whenever `dt ≠ 0`. -/
theorem mcvThetaStep_iff_dividedDiff (ρ cV τ lam : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (θ : ℝ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next ↔
      mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
          mcvBlockMatrixB lam hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next =
        Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 :=
  (mcvThetaStep_def ..).trans (block_step_iff_dividedDiff _ _ hdt _ _ _)
/-- Equivalence between `gkThetaStep` and the divided-difference form whenever `dt ≠ 0`. -/
theorem gkThetaStep_iff_dividedDiff (ρ cV τ lam κ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (θ : ℝ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next ↔
      gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
          gkBlockMatrixB lam κ hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next =
        Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 :=
  (gkThetaStep_def ..).trans (block_step_iff_dividedDiff _ _ hdt _ _ _)
/-- Specialization of `mcvThetaStep` to backward Euler (`θ = 1`). -/
theorem mcvThetaStep_one (ρ cV τ lam dt : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvThetaStep ρ cV τ lam dt 1 hn hmesh p q_ell α_curr α_next ↔
      mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (mcvBlockMatrixB lam hn hmesh p *ᵥ α_next) =
        dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 := by
  rw [mcvThetaStep_def, NumericalAnalysis.thetaWeight_one]
/-- Specialization of `mcvThetaStep` to Crank--Nicolson (`θ = 0`). -/
theorem mcvThetaStep_zero (ρ cV τ lam dt : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvThetaStep ρ cV τ lam dt 0 hn hmesh p q_ell α_curr α_next ↔
      mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (mcvBlockMatrixB lam hn hmesh p *ᵥ ((1 / 2 : ℝ) • (α_curr + α_next))) =
        dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 := by
  rw [mcvThetaStep_def, NumericalAnalysis.thetaWeight_zero]
/-- Specialization of `gkThetaStep` to backward Euler (`θ = 1`). -/
theorem gkThetaStep_one (ρ cV τ lam κ dt : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkThetaStep ρ cV τ lam κ dt 1 hn hmesh p q_ell α_curr α_next ↔
      gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (gkBlockMatrixB lam κ hn hmesh p *ᵥ α_next) =
        dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 := by
  rw [gkThetaStep_def, NumericalAnalysis.thetaWeight_one]
/-- Specialization of `gkThetaStep` to Crank--Nicolson (`θ = 0`). -/
theorem gkThetaStep_zero (ρ cV τ lam κ dt : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkThetaStep ρ cV τ lam κ dt 0 hn hmesh p q_ell α_curr α_next ↔
      gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ (α_next - α_curr) +
          dt • (gkBlockMatrixB lam κ hn hmesh p *ᵥ ((1 / 2 : ℝ) • (α_curr + α_next))) =
        dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 := by
  rw [gkThetaStep_def, NumericalAnalysis.thetaWeight_zero]

/-- Implicit MCV step matrix `\mathcal{A}_{\mathrm{MCV}} + \Delta t \frac{1+\theta}{2}
\mathcal{B}_{\mathrm{MCV}}`. -/
@[expose] def mcvStepMatrix (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  mcvBlockMatrixA ρ cV τ lam hn hmesh p + (dt * ((1 + θ) / 2)) • mcvBlockMatrixB lam hn hmesh p
theorem mcvStepMatrix_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvStepMatrix ρ cV τ lam dt θ hn hmesh p =
      mcvBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • mcvBlockMatrixB lam hn hmesh p := rfl

/-- Sign-flipped positive-energy MCV step matrix. -/
@[expose] def mcvPosStepMatrix (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  mcvPosBlockMatrixA ρ cV τ lam hn hmesh p +
    (dt * ((1 + θ) / 2)) • mcvDissBlockMatrixB lam hn hmesh p
theorem mcvPosStepMatrix_def (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvPosStepMatrix ρ cV τ lam dt θ hn hmesh p =
      mcvPosBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • mcvDissBlockMatrixB lam hn hmesh p := rfl

/-- Implicit GK step matrix `\mathcal{A}_{\mathrm{GK}} + \Delta t \frac{1+\theta}{2}
\mathcal{B}_{\mathrm{GK}}`. -/
@[expose] def gkStepMatrix (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  gkBlockMatrixA ρ cV τ lam hn hmesh p + (dt * ((1 + θ) / 2)) • gkBlockMatrixB lam κ hn hmesh p
theorem gkStepMatrix_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkStepMatrix ρ cV τ lam κ dt θ hn hmesh p =
      gkBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • gkBlockMatrixB lam κ hn hmesh p := rfl

/-- Sign-flipped positive-energy GK step matrix. -/
@[expose] def gkPosStepMatrix (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1))
      (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  gkPosBlockMatrixA ρ cV τ lam hn hmesh p +
    (dt * ((1 + θ) / 2)) • gkDissBlockMatrixB lam κ hn hmesh p
theorem gkPosStepMatrix_def (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p =
      gkPosBlockMatrixA ρ cV τ lam hn hmesh p +
        (dt * ((1 + θ) / 2)) • gkDissBlockMatrixB lam κ hn hmesh p := rfl

private lemma block_theta_eq_iff_stepMatrix {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ)
    (dt θ : ℝ) (α_curr α_next rhs : ι → ℝ) :
    A *ᵥ (α_next - α_curr) + dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
        dt • rhs ↔
      (A + (dt * ((1 + θ) / 2)) • B) *ᵥ α_next =
        A *ᵥ α_curr - (dt * ((1 - θ) / 2)) • (B *ᵥ α_curr) + dt • rhs := by
  have hlhs : A *ᵥ (α_next - α_curr) +
      dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
      (A + (dt * ((1 + θ) / 2)) • B) *ᵥ α_next -
        (A *ᵥ α_curr - (dt * ((1 - θ) / 2)) • (B *ᵥ α_curr)) := by
    rw [Matrix.mulVec_sub, NumericalAnalysis.thetaWeight_def, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_smul, smul_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec]; abel
  rw [hlhs, sub_eq_iff_eq_add']
/-- Rearrangement of `mcvThetaStep` into a linear system for `α_next` via `mcvStepMatrix`. -/
theorem mcvThetaStep_iff_stepMatrix (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next ↔
      mcvStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ α_next =
        mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α_curr -
          (dt * ((1 - θ) / 2)) • (mcvBlockMatrixB lam hn hmesh p *ᵥ α_curr) +
          dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 :=
  (mcvThetaStep_def ..).trans (block_theta_eq_iff_stepMatrix _ _ dt θ α_curr α_next _)
/-- Rearrangement of `gkThetaStep` into a linear system for `α_next` via `gkStepMatrix`. -/
theorem gkThetaStep_iff_stepMatrix (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next ↔
      gkStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ α_next =
        gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α_curr -
          (dt * ((1 - θ) / 2)) • (gkBlockMatrixB lam κ hn hmesh p *ᵥ α_curr) +
          dt • Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0 :=
  (gkThetaStep_def ..).trans (block_theta_eq_iff_stepMatrix _ _ dt θ α_curr α_next _)

private lemma dotProduct_pos_of_posDef_add_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ z ≠ 0, 0 < z ⬝ᵥ (A *ᵥ z))
    (hB : ∀ z, 0 ≤ z ⬝ᵥ (B *ᵥ z)) {z : ι → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ ((A + c • B) *ᵥ z) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [hA z hz, mul_nonneg hc (hB z)]

/-- Strict quadratic positivity of `mcvPosStepMatrix` for `0 < ρ, cV, τ, lam, dt`, `-1 < θ`. -/
theorem dotProduct_mcvPosStepMatrix_mulVec_pos {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {z : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ (mcvPosStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ z) := by
  rw [mcvPosStepMatrix_def]
  refine dotProduct_pos_of_posDef_add_nonneg (mul_nonneg hdt.le (by linarith))
    (fun w hw ↦ by simpa only [star_trivial] using
      (posDef_mcvPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hw)
    (fun w ↦ ?_) hz
  rw [show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl, dotProduct_mcvDissBlockMatrixB_mulVec]
  simpa only [star_trivial] using
    (posDef_mcvConductivityMatrix hmesh p).posSemidef.dotProduct_mulVec_nonneg (w ∘ Sum.inr)

/-- Strict quadratic positivity of `gkPosStepMatrix` for `0 < ρ, cV, τ, lam, dt`, `-1 < θ`. -/
theorem dotProduct_gkPosStepMatrix_mulVec_pos {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {z : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    (hz : z ≠ 0) : 0 < z ⬝ᵥ (gkPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ z) := by
  rw [gkPosStepMatrix_def]
  refine dotProduct_pos_of_posDef_add_nonneg (mul_nonneg hdt.le (by linarith))
    (fun w hw ↦ by simpa only [star_trivial] using
      (posDef_gkPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hw)
    (fun w ↦ ?_) hz
  rw [show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl, dotProduct_gkDissBlockMatrixB_mulVec]
  simpa only [star_trivial] using
    (posDef_gkConductivityMatrix κ hn hmesh p).posSemidef.dotProduct_mulVec_nonneg (w ∘ Sum.inr)

private lemma mulVec_injective_of_dotProduct_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hpos : ∀ z ≠ 0, 0 < z ⬝ᵥ (M *ᵥ z)) : Function.Injective M.mulVec := by
  change Function.Injective M.mulVecLin
  rw [injective_iff_map_eq_zero]
  intro z hz; by_contra hne
  have hlt := hpos z hne; have hz' : M *ᵥ z = 0 := hz
  rw [hz', dotProduct_zero] at hlt; exact lt_irrefl 0 hlt
private lemma mulVec_bijective_of_injective {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hinj : Function.Injective M.mulVec) : Function.Bijective M.mulVec :=
  ⟨hinj, LinearMap.injective_iff_surjective.mp (show Function.Injective M.mulVecLin from hinj)⟩
private lemma isUnit_det_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hinj : Function.Injective M.mulVec) : IsUnit M.det := by
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (hinj (hv0.trans M.mulVec_zero.symm))

/-- Injectivity of `(mcvPosStepMatrix ...).mulVec` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem mcvPosStepMatrix_mulVec_injective {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Injective (mcvPosStepMatrix ρ cV τ lam dt θ hn hmesh p).mulVec :=
  mulVec_injective_of_dotProduct_pos
    (fun _ hz ↦ dotProduct_mcvPosStepMatrix_mulVec_pos hρ hcV hτ hlam hdt hθ hn hmesh p hz)
/-- Bijectivity of `(mcvPosStepMatrix ...).mulVec` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem mcvPosStepMatrix_mulVec_bijective {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Bijective (mcvPosStepMatrix ρ cV τ lam dt θ hn hmesh p).mulVec :=
  mulVec_bijective_of_injective
    (mcvPosStepMatrix_mulVec_injective hρ hcV hτ hlam hdt hθ hn hmesh p)
/-- Invertibility (`IsUnit det`) of `mcvPosStepMatrix` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`.
-/
theorem isUnit_mcvPosStepMatrix_det {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    IsUnit (mcvPosStepMatrix ρ cV τ lam dt θ hn hmesh p).det :=
  isUnit_det_of_mulVec_injective
    (mcvPosStepMatrix_mulVec_injective hρ hcV hτ hlam hdt hθ hn hmesh p)
/-- Injectivity of `(gkPosStepMatrix ...).mulVec` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem gkPosStepMatrix_mulVec_injective {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Injective (gkPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p).mulVec :=
  mulVec_injective_of_dotProduct_pos
    (fun _ hz ↦ dotProduct_gkPosStepMatrix_mulVec_pos κ hρ hcV hτ hlam hdt hθ hn hmesh p hz)
/-- Bijectivity of `(gkPosStepMatrix ...).mulVec` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem gkPosStepMatrix_mulVec_bijective {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Bijective (gkPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p).mulVec :=
  mulVec_bijective_of_injective
    (gkPosStepMatrix_mulVec_injective κ hρ hcV hτ hlam hdt hθ hn hmesh p)
/-- Invertibility (`IsUnit det`) of `gkPosStepMatrix` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem isUnit_gkPosStepMatrix_det {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    IsUnit (gkPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p).det :=
  isUnit_det_of_mulVec_injective
    (gkPosStepMatrix_mulVec_injective κ hρ hcV hτ hlam hdt hθ hn hmesh p)

/-- Block row-1 sign flip vector transformation `(t, q) ↦ (-t, q)`. -/
@[expose] def row1SignFlipVec {α β : Type*} (z : α ⊕ β → ℝ) : α ⊕ β → ℝ :=
  Sum.elim (-(z ∘ Sum.inl)) (z ∘ Sum.inr)
@[simp] theorem row1SignFlipVec_inl {α β : Type*} (z : α ⊕ β → ℝ) (i : α) :
    row1SignFlipVec z (Sum.inl i) = -z (Sum.inl i) := rfl
@[simp] theorem row1SignFlipVec_inr {α β : Type*} (z : α ⊕ β → ℝ) (j : β) :
    row1SignFlipVec z (Sum.inr j) = z (Sum.inr j) := rfl
/-- `row1SignFlipVec` is an involution. -/
theorem row1SignFlipVec_involutive {α β : Type*} :
    Function.Involutive (row1SignFlipVec (α := α) (β := β)) := fun z ↦ by
  ext x; rcases x with i | j <;> simp
/-- `row1SignFlipVec` is bijective. -/
theorem row1SignFlipVec_bijective {α β : Type*} :
    Function.Bijective (row1SignFlipVec (α := α) (β := β)) :=
  row1SignFlipVec_involutive.bijective

/-- Block row-1 sign flip matrix `fromBlocks (-1) 0 0 1`. -/
@[expose] def row1SignFlipMatrix (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks (-1) 0 0 1
/-- Action of `row1SignFlipMatrix` on block vectors equals `row1SignFlipVec`. -/
theorem row1SignFlipMatrix_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (z : α ⊕ β → ℝ) :
    row1SignFlipMatrix α β *ᵥ z = row1SignFlipVec z := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext x; rcases x with i | j <;> rfl
  conv_lhs => rw [hz, row1SignFlipMatrix, Matrix.fromBlocks_mulVec]
  ext x; rcases x with i | j <;> simp [Matrix.neg_mulVec]
/-- `row1SignFlipMatrix` squares to the identity matrix. -/
theorem row1SignFlipMatrix_mul_self (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    row1SignFlipMatrix α β * row1SignFlipMatrix α β = 1 := by
  rw [row1SignFlipMatrix, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
private lemma row1SignFlipVec_add {α β : Type*} (u v : α ⊕ β → ℝ) :
    row1SignFlipVec (u + v) = row1SignFlipVec u + row1SignFlipVec v := by
  ext x; rcases x with i | j <;> simp [Pi.add_apply]; ring
private lemma row1SignFlipVec_smul {α β : Type*} (c : ℝ) (u : α ⊕ β → ℝ) :
    row1SignFlipVec (c • u) = c • row1SignFlipVec u := by
  ext x; rcases x with i | j <;> simp [Pi.smul_apply]

/-- Sign-flip relation transforming `mcvStepMatrix *ᵥ z` into `mcvPosStepMatrix *ᵥ z`. -/
theorem row1SignFlipVec_mcvStepMatrix_mulVec (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    row1SignFlipVec (mcvStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ z) =
      mcvPosStepMatrix ρ cV τ lam dt θ hn hmesh p *ᵥ z := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext x; rcases x with i | j <;> rfl
  have hA : row1SignFlipVec (mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z) =
      mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z := by
    conv_lhs => rw [hz, mcvBlockMatrixA_def, Matrix.fromBlocks_mulVec]
    conv_rhs => rw [hz, mcvPosBlockMatrixA_def, Matrix.fromBlocks_mulVec]
    ext x; rcases x with i | j <;>
      simp [negSpecificHeatMatrix_def, Matrix.smul_mulVec, Matrix.neg_mulVec]
  have hB : row1SignFlipVec (mcvBlockMatrixB lam hn hmesh p *ᵥ z) =
      mcvDissBlockMatrixB lam hn hmesh p *ᵥ z := by
    conv_lhs => rw [hz, mcvBlockMatrixB_def, Matrix.fromBlocks_mulVec]
    conv_rhs => rw [hz, mcvDissBlockMatrixB_def, Matrix.fromBlocks_mulVec]
    ext x; rcases x with i | j <;> simp [Matrix.neg_mulVec]
  rw [mcvStepMatrix_def, mcvPosStepMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, row1SignFlipVec_add, row1SignFlipVec_smul, hA, hB]
/-- Matrix factorization `row1SignFlipMatrix * mcvStepMatrix = mcvPosStepMatrix`. -/
theorem row1SignFlipMatrix_mul_mcvStepMatrix (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    row1SignFlipMatrix _ _ * mcvStepMatrix ρ cV τ lam dt θ hn hmesh p =
      mcvPosStepMatrix ρ cV τ lam dt θ hn hmesh p := by
  ext i j
  have h := congrFun (row1SignFlipVec_mcvStepMatrix_mulVec ρ cV τ lam dt θ hn hmesh p
    (Pi.single j 1)) i
  rw [← row1SignFlipMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single,
    Matrix.mulVec_single] at h; simpa using h
/-- Sign-flip relation transforming `gkStepMatrix *ᵥ z` into `gkPosStepMatrix *ᵥ z`. -/
theorem row1SignFlipVec_gkStepMatrix_mulVec (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    row1SignFlipVec (gkStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ z) =
      gkPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p *ᵥ z := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext x; rcases x with i | j <;> rfl
  have hA : row1SignFlipVec (gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z) =
      gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z := by
    conv_lhs => rw [hz, gkBlockMatrixA_def, Matrix.fromBlocks_mulVec]
    conv_rhs => rw [hz, gkPosBlockMatrixA_def, Matrix.fromBlocks_mulVec]
    ext x; rcases x with i | j <;>
      simp [negSpecificHeatMatrix_def, Matrix.smul_mulVec, Matrix.neg_mulVec]
  have hB : row1SignFlipVec (gkBlockMatrixB lam κ hn hmesh p *ᵥ z) =
      gkDissBlockMatrixB lam κ hn hmesh p *ᵥ z := by
    conv_lhs => rw [hz, gkBlockMatrixB_def, Matrix.fromBlocks_mulVec]
    conv_rhs => rw [hz, gkDissBlockMatrixB_def, Matrix.fromBlocks_mulVec]
    ext x; rcases x with i | j <;> simp [Matrix.neg_mulVec]
  rw [gkStepMatrix_def, gkPosStepMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, row1SignFlipVec_add, row1SignFlipVec_smul, hA, hB]
/-- Matrix factorization `row1SignFlipMatrix * gkStepMatrix = gkPosStepMatrix`. -/
theorem row1SignFlipMatrix_mul_gkStepMatrix (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    row1SignFlipMatrix _ _ * gkStepMatrix ρ cV τ lam κ dt θ hn hmesh p =
      gkPosStepMatrix ρ cV τ lam κ dt θ hn hmesh p := by
  ext i j
  have h := congrFun (row1SignFlipVec_gkStepMatrix_mulVec ρ cV τ lam κ dt θ hn hmesh p
    (Pi.single j 1)) i
  rw [← row1SignFlipMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single,
    Matrix.mulVec_single] at h; simpa using h

/-- Bijectivity of `(mcvStepMatrix ...).mulVec` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem mcvStepMatrix_mulVec_bijective {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Bijective (mcvStepMatrix ρ cV τ lam dt θ hn hmesh p).mulVec :=
  mulVec_bijective_of_injective fun x y hxy ↦
    mcvPosStepMatrix_mulVec_injective hρ hcV hτ hlam hdt hθ hn hmesh p <| by
      simpa [← row1SignFlipVec_mcvStepMatrix_mulVec] using congrArg row1SignFlipVec hxy
/-- Invertibility (`IsUnit det`) of `mcvStepMatrix` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem isUnit_mcvStepMatrix_det {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    IsUnit (mcvStepMatrix ρ cV τ lam dt θ hn hmesh p).det := by
  have hmul := congrArg Matrix.det (row1SignFlipMatrix_mul_mcvStepMatrix ρ cV τ lam dt θ hn hmesh p)
  rw [Matrix.det_mul] at hmul
  exact isUnit_of_mul_isUnit_right
    (hmul.symm ▸ isUnit_mcvPosStepMatrix_det hρ hcV hτ hlam hdt hθ hn hmesh p)
/-- Bijectivity of `(gkStepMatrix ...).mulVec` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem gkStepMatrix_mulVec_bijective {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Function.Bijective (gkStepMatrix ρ cV τ lam κ dt θ hn hmesh p).mulVec :=
  mulVec_bijective_of_injective fun x y hxy ↦
    gkPosStepMatrix_mulVec_injective κ hρ hcV hτ hlam hdt hθ hn hmesh p <| by
      simpa [← row1SignFlipVec_gkStepMatrix_mulVec] using congrArg row1SignFlipVec hxy
/-- Invertibility (`IsUnit det`) of `gkStepMatrix` for `0 < ρ, cV, τ, lam, dt` and `-1 < θ`. -/
theorem isUnit_gkStepMatrix_det {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    IsUnit (gkStepMatrix ρ cV τ lam κ dt θ hn hmesh p).det := by
  have hmul := congrArg Matrix.det
    (row1SignFlipMatrix_mul_gkStepMatrix ρ cV τ lam κ dt θ hn hmesh p)
  rw [Matrix.det_mul] at hmul
  exact isUnit_of_mul_isUnit_right
    (hmul.symm ▸ isUnit_gkPosStepMatrix_det κ hρ hcV hτ hlam hdt hθ hn hmesh p)

/-- Unique solvability of the MCV implicit `θ`-method step for an arbitrary RHS `rhs`. -/
theorem existsUnique_mcvBlockThetaEq {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α_curr rhs : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    ∃! α_next, mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
      mcvBlockMatrixB lam hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next = rhs := by
  obtain ⟨α_next, hsol, huniq⟩ :=
    (mcvStepMatrix_mulVec_bijective hρ hcV hτ hlam hdt hθ hn hmesh p).existsUnique
      (mcvBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α_curr -
        (dt * ((1 - θ) / 2)) • (mcvBlockMatrixB lam hn hmesh p *ᵥ α_curr) + dt • rhs)
  refine ⟨α_next, ?_, fun α' hα' ↦ huniq α' ?_⟩
  · dsimp only; rw [← block_step_iff_dividedDiff _ _ hdt.ne',
      block_theta_eq_iff_stepMatrix _ _ dt θ α_curr α_next rhs]; exact hsol
  · dsimp only at hα'; rw [← block_step_iff_dividedDiff _ _ hdt.ne',
      block_theta_eq_iff_stepMatrix _ _ dt θ α_curr α' rhs] at hα'; exact hα'

/-- Unique solvability of `mcvThetaStep` for every boundary flux `q_ell`. -/
theorem existsUnique_mcvThetaStep {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    ∃! α_next, mcvThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next := by
  simp_rw [mcvThetaStep_iff_dividedDiff ρ cV τ lam hdt.ne' θ hn hmesh p q_ell α_curr]
  exact existsUnique_mcvBlockThetaEq hρ hcV hτ hlam hdt hθ hn hmesh p α_curr
    (Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0)

/-- Unique solvability of the GK implicit `θ`-method step for an arbitrary RHS `rhs`. -/
theorem existsUnique_gkBlockThetaEq {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α_curr rhs :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    ∃! α_next, gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ ((1 / dt) • (α_next - α_curr)) +
      gkBlockMatrixB lam κ hn hmesh p *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next = rhs := by
  obtain ⟨α_next, hsol, huniq⟩ :=
    (gkStepMatrix_mulVec_bijective κ hρ hcV hτ hlam hdt hθ hn hmesh p).existsUnique
      (gkBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α_curr -
        (dt * ((1 - θ) / 2)) • (gkBlockMatrixB lam κ hn hmesh p *ᵥ α_curr) + dt • rhs)
  refine ⟨α_next, ?_, fun α' hα' ↦ huniq α' ?_⟩
  · dsimp only; rw [← block_step_iff_dividedDiff _ _ hdt.ne',
      block_theta_eq_iff_stepMatrix _ _ dt θ α_curr α_next rhs]; exact hsol
  · dsimp only at hα'; rw [← block_step_iff_dividedDiff _ _ hdt.ne',
      block_theta_eq_iff_stepMatrix _ _ dt θ α_curr α' rhs] at hα'; exact hα'

/-- Unique solvability of `gkThetaStep` for every boundary flux `q_ell`. -/
theorem existsUnique_gkThetaStep {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : -1 < θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    (α_curr : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    ∃! α_next, gkThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next := by
  simp_rw [gkThetaStep_iff_dividedDiff ρ cV τ lam κ hdt.ne' θ hn hmesh p q_ell α_curr]
  exact existsUnique_gkBlockThetaEq κ hρ hcV hτ hlam hdt hθ hn hmesh p α_curr
    (Sum.elim (mcvLoadVec lam hn hmesh p q_ell) 0)

/-- Linear extraction of the `L^2(0, ℓ)` temperature field from an MCV state vector. -/
@[expose] def mcvTempL2 (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) →ₗ[ℝ] LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inl))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inl = z₁ ∘ Sum.inl + z₂ ∘ Sum.inl from rfl, map_add]
    simp only [← TauCeti.W1p.valueL_apply, map_add]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inl = c • (z ∘ Sum.inl) from rfl, map_smul]
    simp only [← TauCeti.W1p.valueL_apply, RingHom.id_apply, map_smul]

/-- Linear extraction of the `L^2(0, ℓ)` heat-flux field from an MCV state vector. -/
@[expose] def mcvFluxL2 (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) →ₗ[ℝ] LebesgueL2 ℓ where
  toFun z := hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) (z ∘ Sum.inr)
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inr = z₁ ∘ Sum.inr + z₂ ∘ Sum.inr from rfl, map_add]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inr = c • (z ∘ Sum.inr) from rfl, map_smul]; rfl

/-- Linear extraction of the `L^2(0, ℓ)` temperature field from a GK state vector. -/
@[expose] def gkTempL2 (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) →ₗ[ℝ]
      LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.value (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inl))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inl = z₁ ∘ Sum.inl + z₂ ∘ Sum.inl from rfl, map_add]
    simp only [← TauCeti.W1p.valueL_apply, map_add]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inl = c • (z ∘ Sum.inl) from rfl, map_smul]
    simp only [← TauCeti.W1p.valueL_apply, RingHom.id_apply, map_smul]

/-- Linear extraction of the `L^2(0, ℓ)` heat-flux field from a GK state vector. -/
@[expose] def gkFluxL2 (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) →ₗ[ℝ]
      LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inr))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inr = z₁ ∘ Sum.inr + z₂ ∘ Sum.inr from rfl, map_add]
    simp only [← TauCeti.W1p.valueL_apply, map_add]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inr = c • (z ∘ Sum.inr) from rfl, map_smul]
    simp only [← TauCeti.W1p.valueL_apply, RingHom.id_apply, map_smul]

/-- Linear extraction of the `L^2(0, ℓ)` heat-flux gradient field from a GK state vector. -/
@[expose]
def gkFluxGradL2 (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) →ₗ[ℝ]
      LebesgueL2 ℓ where
  toFun z := TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (z ∘ Sum.inr))
  map_add' z₁ z₂ := by
    rw [show (z₁ + z₂) ∘ Sum.inr = z₁ ∘ Sum.inr + z₂ ∘ Sum.inr from rfl, map_add]
    simp only [← TauCeti.W1p.gradientL_apply, map_add]
  map_smul' c z := by
    rw [show (c • z) ∘ Sum.inr = c • (z ∘ Sum.inr) from rfl, map_smul]
    simp only [← TauCeti.W1p.gradientL_apply, RingHom.id_apply, map_smul]

/-- Discrete energy `(1 / 2) * α ⬝ᵥ (mcvPosBlockMatrixA *ᵥ α)` of an MCV state vector. -/
@[expose] def mcvDiscreteEnergy (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α))
theorem mcvDiscreteEnergy_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvDiscreteEnergy ρ cV τ lam hn hmesh p α =
      (1 / 2 : ℝ) * (α ⬝ᵥ (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α)) := rfl

/-- Discrete energy `(1 / 2) * α ⬝ᵥ (gkPosBlockMatrixA *ᵥ α)` of a GK state vector. -/
@[expose] def gkDiscreteEnergy (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α ⬝ᵥ (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α))
theorem gkDiscreteEnergy_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkDiscreteEnergy ρ cV τ lam hn hmesh p α =
      (1 / 2 : ℝ) * (α ⬝ᵥ (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α)) := rfl

private lemma mcvPosBlockMatrixA_dot_eq_inner (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α₁ α₂ : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    α₁ ⬝ᵥ (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α₂) =
      lam * (ρ * cV) * ⟪mcvTempL2 hn hmesh p α₁, mcvTempL2 hn hmesh p α₂⟫_ℝ +
        τ * ⟪mcvFluxL2 hmesh p α₁, mcvFluxL2 hmesh p α₂⟫_ℝ := by
  have h1 : α₁ = Sum.elim (α₁ ∘ Sum.inl) (α₁ ∘ Sum.inr) := by ext x; rcases x with i | j <;> rfl
  have h2 : α₂ = Sum.elim (α₂ ∘ Sum.inl) (α₂ ∘ Sum.inr) := by ext x; rcases x with i | j <;> rfl
  conv_lhs => rw [h1, h2, dotProduct_mcvPosBlockMatrixA_mulVec]
  simp only [omegaL2Inner_eq_inner]; rfl
private lemma gkPosBlockMatrixA_dot_eq_inner (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α₁ α₂ : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    α₁ ⬝ᵥ (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α₂) =
      lam * (ρ * cV) * ⟪gkTempL2 hn hmesh p α₁, gkTempL2 hn hmesh p α₂⟫_ℝ +
        τ * ⟪gkFluxL2 hn hmesh p α₁, gkFluxL2 hn hmesh p α₂⟫_ℝ := by
  have h1 : α₁ = Sum.elim (α₁ ∘ Sum.inl) (α₁ ∘ Sum.inr) := by ext x; rcases x with i | j <;> rfl
  have h2 : α₂ = Sum.elim (α₂ ∘ Sum.inl) (α₂ ∘ Sum.inr) := by ext x; rcases x with i | j <;> rfl
  conv_lhs => rw [h1, h2, dotProduct_gkPosBlockMatrixA_mulVec]
  simp only [omegaL2Inner_eq_inner]; rfl
/-- Expresses `mcvDiscreteEnergy` via `omegaL2Inner` of the `L^2` temperature and flux fields. -/
theorem mcvDiscreteEnergy_eq_omegaL2Inner (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvDiscreteEnergy ρ cV τ lam hn hmesh p α = (1 / 2 : ℝ) * (lam * (ρ * cV) *
      omegaL2Inner (mcvTempL2 hn hmesh p α) (mcvTempL2 hn hmesh p α) +
      τ * omegaL2Inner (mcvFluxL2 hmesh p α) (mcvFluxL2 hmesh p α)) := by
  rw [mcvDiscreteEnergy_def, mcvPosBlockMatrixA_dot_eq_inner, omegaL2Inner_eq_inner,
    omegaL2Inner_eq_inner]
/-- Expresses `mcvDiscreteEnergy` via squared `L^2` norms of the temperature and flux fields. -/
theorem mcvDiscreteEnergy_eq_norm_sq (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvDiscreteEnergy ρ cV τ lam hn hmesh p α = (1 / 2 : ℝ) * (lam * (ρ * cV) *
      ‖mcvTempL2 hn hmesh p α‖ ^ 2 + τ * ‖mcvFluxL2 hmesh p α‖ ^ 2) := by
  rw [mcvDiscreteEnergy_def, mcvPosBlockMatrixA_dot_eq_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
/-- Expresses `gkDiscreteEnergy` via `omegaL2Inner` of the `L^2` temperature and flux fields. -/
theorem gkDiscreteEnergy_eq_omegaL2Inner (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkDiscreteEnergy ρ cV τ lam hn hmesh p α = (1 / 2 : ℝ) * (lam * (ρ * cV) *
      omegaL2Inner (gkTempL2 hn hmesh p α) (gkTempL2 hn hmesh p α) +
      τ * omegaL2Inner (gkFluxL2 hn hmesh p α) (gkFluxL2 hn hmesh p α)) := by
  rw [gkDiscreteEnergy_def, gkPosBlockMatrixA_dot_eq_inner, omegaL2Inner_eq_inner,
    omegaL2Inner_eq_inner]
/-- Expresses `gkDiscreteEnergy` via squared `L^2` norms of the temperature and flux fields. -/
theorem gkDiscreteEnergy_eq_norm_sq (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    gkDiscreteEnergy ρ cV τ lam hn hmesh p α = (1 / 2 : ℝ) * (lam * (ρ * cV) *
      ‖gkTempL2 hn hmesh p α‖ ^ 2 + τ * ‖gkFluxL2 hn hmesh p α‖ ^ 2) := by
  rw [gkDiscreteEnergy_def, gkPosBlockMatrixA_dot_eq_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
/-- Nonnegativity of `mcvDiscreteEnergy` for `0 < ρ, cV, τ, lam`. -/
theorem mcvDiscreteEnergy_nonneg {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    0 ≤ mcvDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [mcvDiscreteEnergy_def]
  have hnn : 0 ≤ α ⬝ᵥ (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α) := by
    simpa only [star_trivial] using
      (posDef_mcvPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).posSemidef.dotProduct_mulVec_nonneg α
  positivity
/-- Strict positivity of `mcvDiscreteEnergy` on nonzero MCV states for `0 < ρ, cV, τ, lam`. -/
theorem mcvDiscreteEnergy_pos {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ} (hα : α ≠ 0) :
    0 < mcvDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [mcvDiscreteEnergy_def]
  have hpos : 0 < α ⬝ᵥ (mcvPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α) := by
    simpa only [star_trivial] using
      (posDef_mcvPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hα
  linarith
/-- Nonnegativity of `gkDiscreteEnergy` for `0 < ρ, cV, τ, lam`. -/
theorem gkDiscreteEnergy_nonneg {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    0 ≤ gkDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [gkDiscreteEnergy_def]
  have hnn : 0 ≤ α ⬝ᵥ (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α) := by
    simpa only [star_trivial] using
      (posDef_gkPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).posSemidef.dotProduct_mulVec_nonneg α
  positivity
/-- Strict positivity of `gkDiscreteEnergy` on nonzero GK states for `0 < ρ, cV, τ, lam`. -/
theorem gkDiscreteEnergy_pos {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    (hα : α ≠ 0) : 0 < gkDiscreteEnergy ρ cV τ lam hn hmesh p α := by
  rw [gkDiscreteEnergy_def]
  have hpos : 0 < α ⬝ᵥ (gkPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ α) := by
    simpa only [star_trivial] using
      (posDef_gkPosBlockMatrixA hρ hcV hτ hlam hn hmesh p).dotProduct_mulVec_pos hα
  linarith

private lemma block_energy_theta_identity {ι : Type*} [Fintype ι] {ℓ : ℝ}
    (A B : Matrix ι ι ℝ) (hAsymm : A.IsSymm) (T q : (ι → ℝ) →ₗ[ℝ] LebesgueL2 ℓ)
    (ρ cV τ lam dt θ : ℝ)
    (hAdot : ∀ u v, u ⬝ᵥ (A *ᵥ v) = lam * (ρ * cV) * ⟪T u, T v⟫_ℝ + τ * ⟪q u, q v⟫_ℝ)
    {α_curr α_next rhs : ι → ℝ}
    (hpos : A *ᵥ (α_next - α_curr) + dt • (B *ᵥ NumericalAnalysis.thetaWeight θ α_curr α_next) =
      dt • rhs) :
    let α_w := NumericalAnalysis.thetaWeight θ α_curr α_next
    (1 / 2 : ℝ) * (α_next ⬝ᵥ (A *ᵥ α_next)) - (1 / 2 : ℝ) * (α_curr ⬝ᵥ (A *ᵥ α_curr)) +
        (θ / 2) * (lam * (ρ * cV) * ‖T α_next - T α_curr‖ ^ 2 + τ * ‖q α_next - q α_curr‖ ^ 2) +
        dt * (α_w ⬝ᵥ (B *ᵥ α_w)) = dt * (α_w ⬝ᵥ rhs) := by
  intro α_w
  have hdot := congrArg (fun v ↦ α_w ⬝ᵥ v) hpos
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hA_symm : α_w ⬝ᵥ (A *ᵥ (α_next - α_curr)) = (α_next - α_curr) ⬝ᵥ (A *ᵥ α_w) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hAsymm.eq]
  have hE : ∀ u, (1 / 2 : ℝ) * (u ⬝ᵥ (A *ᵥ u)) =
      (1 / 2 : ℝ) * (lam * (ρ * cV) * ‖T u‖ ^ 2 + τ * ‖q u‖ ^ 2) := fun u ↦ by
    rw [hAdot, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hA_inner : (α_next - α_curr) ⬝ᵥ (A *ᵥ α_w) =
      (1 / 2 : ℝ) * (α_next ⬝ᵥ (A *ᵥ α_next)) - (1 / 2 : ℝ) * (α_curr ⬝ᵥ (A *ᵥ α_curr)) +
        (θ / 2) * (lam * (ρ * cV) * ‖T α_next - T α_curr‖ ^ 2 +
          τ * ‖q α_next - q α_curr‖ ^ 2) := by
    rw [hAdot, map_sub, map_sub]
    dsimp only [α_w]
    rw [NumericalAnalysis.map_thetaWeight, NumericalAnalysis.map_thetaWeight,
      NumericalAnalysis.inner_sub_thetaWeight, NumericalAnalysis.inner_sub_thetaWeight,
      hE α_next, hE α_curr]; ring
  rw [hA_symm, hA_inner] at hdot; exact hdot

/-- Exact single-step discrete energy balance for the MCV `θ`-method via
`NumericalAnalysis.inner_sub_thetaWeight` on the `L^2(0, ℓ)` temperature and flux fields. -/
theorem mcvDiscreteEnergy_step_balance (ρ cV τ lam dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    {α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ}
    (hstep : mcvThetaStep ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next) :
    let α_w := NumericalAnalysis.thetaWeight θ α_curr α_next
    mcvDiscreteEnergy ρ cV τ lam hn hmesh p α_next -
        mcvDiscreteEnergy ρ cV τ lam hn hmesh p α_curr +
      (θ / 2) * (lam * (ρ * cV) *
          ‖mcvTempL2 hn hmesh p α_next - mcvTempL2 hn hmesh p α_curr‖ ^ 2 +
        τ * ‖mcvFluxL2 hmesh p α_next - mcvFluxL2 hmesh p α_curr‖ ^ 2) +
      dt * ‖mcvFluxL2 hmesh p α_w‖ ^ 2 =
    -(dt * lam * q_ell * rightTraceL (hmesh.lt_of_pos hn)
      (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (α_w ∘ Sum.inl))) := by
  intro α_w
  have hpos := (mcvThetaStep_iff_pos ρ cV τ lam dt θ hn hmesh p q_ell α_curr α_next).mp hstep
  rw [mcvPosThetaStep_def] at hpos
  have hid := block_energy_theta_identity _ _ (isSymm_mcvPosBlockMatrixA ρ cV τ lam hn hmesh p)
    (mcvTempL2 hn hmesh p) (mcvFluxL2 hmesh p) ρ cV τ lam dt θ
    (mcvPosBlockMatrixA_dot_eq_inner ρ cV τ lam hn hmesh p) hpos
  have hα_w : α_w = Sum.elim (α_w ∘ Sum.inl) (α_w ∘ Sum.inr) := by
    ext x; rcases x with i | j <;> rfl
  have hB : α_w ⬝ᵥ (mcvDissBlockMatrixB lam hn hmesh p *ᵥ α_w) = ‖mcvFluxL2 hmesh p α_w‖ ^ 2 := by
    conv_lhs => rw [hα_w, dotProduct_mcvDissBlockMatrixB_mulVec,
      dotProduct_mcvConductivityMatrix_mulVec]
    rw [omegaL2Inner_eq_inner, real_inner_self_eq_norm_sq]; rfl
  have hrhs : α_w ⬝ᵥ Sum.elim (-(mcvLoadVec lam hn hmesh p q_ell)) 0 =
      -(lam * q_ell * rightTraceL (hmesh.lt_of_pos hn)
        (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (α_w ∘ Sum.inl))) := by
    conv_lhs => rw [hα_w, sumElim_dotProduct_sumElim]
    rw [dotProduct_neg, dotProduct_mcvLoadVec, dotProduct_zero, add_zero]
  dsimp only [α_w] at hB hrhs hid
  rw [← mcvDiscreteEnergy_def, ← mcvDiscreteEnergy_def, hB, hrhs] at hid; linarith

/-- Exact single-step discrete energy balance for the GK `θ`-method via
`NumericalAnalysis.inner_sub_thetaWeight` on the `L^2(0, ℓ)` temperature, heat-flux, and
flux-gradient fields. -/
theorem gkDiscreteEnergy_step_balance (ρ cV τ lam κ dt θ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q_ell : ℝ)
    {α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    (hstep : gkThetaStep ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next) :
    let α_w := NumericalAnalysis.thetaWeight θ α_curr α_next
    gkDiscreteEnergy ρ cV τ lam hn hmesh p α_next -
        gkDiscreteEnergy ρ cV τ lam hn hmesh p α_curr +
      (θ / 2) * (lam * (ρ * cV) *
          ‖gkTempL2 hn hmesh p α_next - gkTempL2 hn hmesh p α_curr‖ ^ 2 +
        τ * ‖gkFluxL2 hn hmesh p α_next - gkFluxL2 hn hmesh p α_curr‖ ^ 2) +
      dt * (‖gkFluxL2 hn hmesh p α_w‖ ^ 2 + κ ^ 2 * ‖gkFluxGradL2 hn hmesh p α_w‖ ^ 2) =
    -(dt * lam * q_ell * rightTraceL (hmesh.lt_of_pos hn)
      (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (α_w ∘ Sum.inl))) := by
  intro α_w
  have hpos := (gkThetaStep_iff_pos ρ cV τ lam κ dt θ hn hmesh p q_ell α_curr α_next).mp hstep
  rw [gkPosThetaStep_def] at hpos
  have hid := block_energy_theta_identity _ _ (isSymm_gkPosBlockMatrixA ρ cV τ lam hn hmesh p)
    (gkTempL2 hn hmesh p) (gkFluxL2 hn hmesh p) ρ cV τ lam dt θ
    (gkPosBlockMatrixA_dot_eq_inner ρ cV τ lam hn hmesh p) hpos
  have hα_w : α_w = Sum.elim (α_w ∘ Sum.inl) (α_w ∘ Sum.inr) := by
    ext x; rcases x with i | j <;> rfl
  have hB : α_w ⬝ᵥ (gkDissBlockMatrixB lam κ hn hmesh p *ᵥ α_w) =
      ‖gkFluxL2 hn hmesh p α_w‖ ^ 2 + κ ^ 2 * ‖gkFluxGradL2 hn hmesh p α_w‖ ^ 2 := by
    conv_lhs => rw [hα_w, dotProduct_gkDissBlockMatrixB_mulVec,
      dotProduct_gkConductivityMatrix_mulVec]
    rw [omegaL2Inner_eq_inner, omegaL2Inner_eq_inner,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; rfl
  have hrhs : α_w ⬝ᵥ Sum.elim (-(mcvLoadVec lam hn hmesh p q_ell)) 0 =
      -(lam * q_ell * rightTraceL (hmesh.lt_of_pos hn)
        (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) (α_w ∘ Sum.inl))) := by
    conv_lhs => rw [hα_w, sumElim_dotProduct_sumElim]
    rw [dotProduct_neg, dotProduct_mcvLoadVec, dotProduct_zero, add_zero]
  dsimp only [α_w] at hB hrhs hid
  rw [← gkDiscreteEnergy_def, ← gkDiscreteEnergy_def, hB, hrhs] at hid; linarith

/-- Single-step discrete energy dissipation (`E_next ≤ E_curr`) for homogeneous (`q_ell = 0`)
MCV `θ`-steps with `0 ≤ θ`. -/
theorem mcvDiscreteEnergy_step_le {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α_curr α_next : HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ}
    (hstep : mcvThetaStep ρ cV τ lam dt θ hn hmesh p 0 α_curr α_next) :
    mcvDiscreteEnergy ρ cV τ lam hn hmesh p α_next ≤
      mcvDiscreteEnergy ρ cV τ lam hn hmesh p α_curr := by
  have hbal := mcvDiscreteEnergy_step_balance ρ cV τ lam dt θ hn hmesh p 0 hstep
  simp only [mul_zero, zero_mul, neg_zero] at hbal
  have : 0 ≤ (θ / 2) * (lam * (ρ * cV) *
      ‖mcvTempL2 hn hmesh p α_next - mcvTempL2 hn hmesh p α_curr‖ ^ 2 +
      τ * ‖mcvFluxL2 hmesh p α_next - mcvFluxL2 hmesh p α_curr‖ ^ 2) := by positivity
  have : 0 ≤ dt * ‖mcvFluxL2 hmesh p (NumericalAnalysis.thetaWeight θ α_curr α_next)‖ ^ 2 := by
    positivity
  linarith
/-- Multi-step discrete energy stability (`E_N ≤ E_0`) for homogeneous MCV `θ`-steps with
`0 ≤ θ`. -/
theorem mcvDiscreteEnergy_telescoping_le {ρ cV τ lam dt θ : ℝ}
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : ℕ → HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ}
    (hsteps : ∀ k, mcvThetaStep ρ cV τ lam dt θ hn hmesh p 0 (α k) (α (k + 1))) (N : ℕ) :
    mcvDiscreteEnergy ρ cV τ lam hn hmesh p (α N) ≤
      mcvDiscreteEnergy ρ cV τ lam hn hmesh p (α 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    exact (mcvDiscreteEnergy_step_le hρ hcV hτ hlam hdt hθ hn hmesh p (hsteps k)).trans ih
/-- Single-step discrete energy dissipation (`E_next ≤ E_curr`) for homogeneous (`q_ell = 0`)
GK `θ`-steps with `0 ≤ θ`. -/
theorem gkDiscreteEnergy_step_le {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α_curr α_next :
      HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    (hstep : gkThetaStep ρ cV τ lam κ dt θ hn hmesh p 0 α_curr α_next) :
    gkDiscreteEnergy ρ cV τ lam hn hmesh p α_next ≤
      gkDiscreteEnergy ρ cV τ lam hn hmesh p α_curr := by
  have hbal := gkDiscreteEnergy_step_balance ρ cV τ lam κ dt θ hn hmesh p 0 hstep
  simp only [mul_zero, zero_mul, neg_zero] at hbal
  have : 0 ≤ (θ / 2) * (lam * (ρ * cV) *
      ‖gkTempL2 hn hmesh p α_next - gkTempL2 hn hmesh p α_curr‖ ^ 2 +
      τ * ‖gkFluxL2 hn hmesh p α_next - gkFluxL2 hn hmesh p α_curr‖ ^ 2) := by positivity
  have : 0 ≤ dt * (‖gkFluxL2 hn hmesh p (NumericalAnalysis.thetaWeight θ α_curr α_next)‖ ^ 2 +
      κ ^ 2 * ‖gkFluxGradL2 hn hmesh p (NumericalAnalysis.thetaWeight θ α_curr α_next)‖ ^ 2) := by
    positivity
  linarith
/-- Multi-step discrete energy stability (`E_N ≤ E_0`) for homogeneous GK `θ`-steps with
`0 ≤ θ`. -/
theorem gkDiscreteEnergy_telescoping_le {ρ cV τ lam dt θ : ℝ} (κ : ℝ)
    (hρ : 0 < ρ) (hcV : 0 < cV) (hτ : 0 < τ) (hlam : 0 < lam) (hdt : 0 < dt) (hθ : 0 ≤ θ)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {α : ℕ → HpHomogLeftDOF n (fun _ ↦ p + 1) ⊕ HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    (hsteps : ∀ k, gkThetaStep ρ cV τ lam κ dt θ hn hmesh p 0 (α k) (α (k + 1))) (N : ℕ) :
    gkDiscreteEnergy ρ cV τ lam hn hmesh p (α N) ≤
      gkDiscreteEnergy ρ cV τ lam hn hmesh p (α 0) := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    exact (gkDiscreteEnergy_step_le κ hρ hcV hτ hlam hdt hθ hn hmesh p (hsteps k)).trans ih

end ThetaIntegration

end Papers.arxiv_2209_08525
end
