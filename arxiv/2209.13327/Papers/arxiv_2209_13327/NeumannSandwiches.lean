/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13327.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2209_13327.GlobalParabolic
import Papers.arxiv_2209_13327.GlobalWellPosedness
import Papers.arxiv_2209_13327.MonotoneMethods

/-!
# Exponential Barriers, ODE Sandwiching, and Symmetry for Neumann Lotka–Volterra Dynamics

This module provides the exponential barrier functions (`expShift`), the time-shifted coupled ODE
upper-lower solution sandwich principle (`neumann_ode_sandwich_Ici`), and the two-species swap
symmetry (`swapBoundaryGraphData`, `swapLVParams`) used in Section 4.2 of Hu and Lei
(`arXiv:2209.13327`).
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology

/-! ### Exponential Barriers and Symmetry Helpers -/

section ExponentialBarriers

/-- Exponentially decaying barrier function `A + B * exp (-r * (t - t₀))`. -/
@[expose] noncomputable def expShift (A B r t₀ t : ℝ) : ℝ :=
  A + B * Real.exp (-r * (t - t₀))

/-- Unfolding lemma for `expShift`. -/
theorem expShift_def (A B r t₀ t : ℝ) :
    expShift A B r t₀ t = A + B * Real.exp (-r * (t - t₀)) := rfl

@[simp] theorem expShift_at_t₀ (A B r t₀ : ℝ) : expShift A B r t₀ t₀ = A + B := by
  simp [expShift]

/-- Derivative of `expShift A B r t₀`. -/
theorem hasDerivAt_expShift (A B r t₀ t : ℝ) :
    HasDerivAt (expShift A B r t₀) (-r * B * Real.exp (-r * (t - t₀))) t := by
  have h1 : HasDerivAt (fun s ↦ -r * (s - t₀)) (-r) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-r)
  have h2 : HasDerivAt (expShift A B r t₀) (0 + B * (Real.exp (-r * (t - t₀)) * (-r))) t :=
    (hasDerivAt_const t A).add ((Real.hasDerivAt_exp _).comp t h1 |>.const_mul B)
  rwa [show 0 + B * (Real.exp (-r * (t - t₀)) * (-r)) =
      -r * B * Real.exp (-r * (t - t₀)) by ring] at h2

/-- Space-constant `expShift` satisfies `IsTimeC1Ici`. -/
theorem isTimeC1Ici_expShift {W : Type*} (S : Set W) (A B r t₀ : ℝ) :
    IsTimeC1Ici S (fun _ t ↦ expShift A B r t₀ t) := by
  refine ⟨fun _ ↦ (continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_expShift A B r t₀ t).continuousAt).continuousOn,
    fun _ t ↦ -r * B * Real.exp (-r * (t - t₀)),
    fun _ _ ↦ (by fun_prop : Continuous fun t ↦ -r * B * Real.exp (-r * (t - t₀))).continuousOn,
    fun _ _ t _ ↦ hasDerivAt_expShift A B r t₀ t⟩

/-- For `r > 0`, `expShift A B r t₀ t → A` as `t → ∞`. -/
theorem tendsto_expShift_atTop {A B r : ℝ} (hr : 0 < r) (t₀ : ℝ) :
    Tendsto (expShift A B r t₀) atTop (𝓝 A) := by
  have hlin : Tendsto (fun t ↦ -r * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
  have hexp : Tendsto (expShift A B r t₀) atTop (𝓝 (A + B * 0)) :=
    tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp hlin).const_mul B)
  simpa using hexp

end ExponentialBarriers

/-! ### Coupled ODE Sandwich Principle on `[t₀, ∞)` -/

section NeumannSandwich

private lemma parabolicBoundaryVal_const_space {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) (ut c : ℝ) (x : W) :
    parabolicBoundaryVal D k ut (fun _ ↦ c) x = ut := by
  simp [parabolicBoundaryVal_apply, interiorLaplacian_apply]

private lemma lvReaction_mixedQuasimonotone_on {V : Type*} (S : Set V) (I : Set ℝ) (p : LVParams)
    {W Z : Fin 2 → V → ℝ → ℝ} (hW : ∀ k, ∀ x ∈ S, ∀ t ∈ I, 0 ≤ W k x t) :
    IsMixedQuasimonotone S I (fun k x t z ↦ lvReaction p k x t z) (fun _ ↦ ∅) W Z := by
  refine ⟨fun _ ↦ Finset.notMem_empty _, ?_⟩
  intro k x hx t ht u v hu hv j hdiff huv
  refine ⟨fun hj ↦ False.elim (Finset.notMem_empty _ hj), ?_⟩
  rintro ⟨hjk, _⟩
  fin_cases k <;> fin_cases j
  · exact absurd rfl hjk
  · have h0 : u 0 = v 0 := hdiff 0 (by decide)
    have hu0 : 0 ≤ u 0 := (hW 0 x hx t ht).trans (hu 0).1
    change u 1 ≤ v 1 at huv
    change lvReaction p 0 x t v ≤ lvReaction p 0 x t u
    simp only [lvReaction_zero, ← h0]
    have hprod : p.c₁ * u 1 ≤ p.c₁ * v 1 := mul_le_mul_of_nonneg_left huv p.hc₁.le
    nlinarith
  · have h1 : u 1 = v 1 := hdiff 1 (by decide)
    have hu1 : 0 ≤ u 1 := (hW 1 x hx t ht).trans (hu 1).1
    change u 0 ≤ v 0 at huv
    change lvReaction p 1 x t v ≤ lvReaction p 1 x t u
    simp only [lvReaction_one, ← h1]
    have hprod : p.b₂ * u 0 ≤ p.b₂ * v 0 := mul_le_mul_of_nonneg_left huv p.hb₂.le
    nlinarith
  · exact absurd rfl hjk

private lemma isTimeC1On_of_ici {W : Type*} {S : Set W} {T : ℝ} {u : W → ℝ → ℝ}
    (h : IsTimeC1Ici S u) : IsTimeC1On S T u := by
  refine ⟨fun x ↦ (h.1 x).mono Icc_subset_Ici_self, ?_⟩
  obtain ⟨u', hc, hd⟩ := h.2
  exact ⟨u', fun x hx ↦ (hc x hx).mono Ioc_subset_Ioi_self,
    fun x hx t ht ↦ (hd x hx t ht.1).hasDerivWithinAt⟩

private lemma isTimeC1Ici_shift {W : Type*} {S : Set W} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {u : W → ℝ → ℝ} (h : IsTimeC1Ici S u) : IsTimeC1Ici S (fun x τ ↦ u x (t₀ + τ)) := by
  refine ⟨fun x ↦ (h.1 x).comp (continuous_const.add continuous_id).continuousOn
      fun _ hτ ↦ add_nonneg ht₀ hτ, ?_⟩
  obtain ⟨u', hc, hd⟩ := h.2
  refine ⟨fun x τ ↦ u' x (t₀ + τ),
    fun x hx ↦ (hc x hx).comp (continuous_const.add continuous_id).continuousOn
      fun _ hτ ↦ add_pos_of_nonneg_of_pos ht₀ hτ,
    fun x hx τ hτ ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ t₀ + s) 1 τ := by
    simpa using (hasDerivAt_id τ).const_add t₀
  exact ((hd x hx (t₀ + τ) (add_pos_of_nonneg_of_pos ht₀ hτ)).comp τ h1).congr_deriv (mul_one _)

private lemma isCoupledUpperLowerBoundary_const_box {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {φ : Fin 2 → W → ℝ} {M₁ M₂ T : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁_ge : p.a₁ / p.b₁ ≤ M₁) (hM₂_ge : p.a₂ / p.c₂ ≤ M₂)
    (hφ₀ : ∀ x : W, 0 ≤ φ 0 x ∧ φ 0 x ≤ M₁) (hφ₁ : ∀ x : W, 0 ≤ φ 1 x ∧ φ 1 x ≤ M₂) :
    IsCoupledUpperLowerBoundary D (fun _ ↦ .neumannInt) (fun k x t z ↦ lvReaction p k x t z)
      (fun _ ↦ ∅) (fun _ _ _ ↦ 0) φ T
      (fun k _ _ ↦ if k = 0 then M₁ else M₂) (fun _ _ _ ↦ 0) := by
  let uBar : Fin 2 → W → ℝ → ℝ := fun k _ _ ↦ if k = 0 then M₁ else M₂
  let uUnder : Fin 2 → W → ℝ → ℝ := fun _ _ _ ↦ 0
  have hmin : ∀ k x t, 0 ≤ min (uBar k x t) (uUnder k x t) := fun k _ _ ↦ by
    dsimp only [uBar, uUnder]; split_ifs <;> simp [hM₁, hM₂]
  refine ⟨lvReaction_mixedQuasimonotone (D.interior : Set W) (Ioc 0 T) p hmin,
    fun _ ↦ ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩,
    fun _ ↦ ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩,
    fun k ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun x _ t _ ↦ ?_⟩,
    fun k x _ _ _ ↦ ⟨by rw [boundaryOp_const_neumann D (Or.inl (rfl : (fun _ : Fin 2 ↦
      BoundaryKind.neumannInt) k = .neumannInt))],
      by rw [boundaryOp_const_neumann D (Or.inl (rfl : (fun _ : Fin 2 ↦
      BoundaryKind.neumannInt) k = .neumannInt))]⟩,
    fun k x ↦ ?_⟩
  · refine ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, ?_, ?_⟩
    · rcases k with ⟨_ | _ | _, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
        dsimp only [uBar, uUnder]
        rw [parabolicBoundaryVal_const_space]
        simp only [lvReaction_zero, coupleVec_apply, Finset.notMem_empty, or_false,
          ↓reduceIte, one_ne_zero]
        have h1 : p.a₁ ≤ M₁ * p.b₁ := (div_le_iff₀ p.hb₁).mp hM₁_ge
        nlinarith
      · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl]
        dsimp only [uBar, uUnder]
        rw [parabolicBoundaryVal_const_space]
        simp only [lvReaction_one, coupleVec_apply, Finset.notMem_empty, or_false,
          ↓reduceIte, one_ne_zero, zero_ne_one]
        have h2 : p.a₂ ≤ M₂ * p.c₂ := (div_le_iff₀ p.hc₂).mp hM₂_ge
        nlinarith
      · omega
    · fin_cases k
      · simp [lvReaction_zero]
      · simp [lvReaction_one]
  · fin_cases k
    · simpa [uBar, uUnder] using hφ₀ x
    · simpa [uBar, uUnder] using hφ₁ x

private lemma continuousOn_interiorLaplacian {W : Type*} [Fintype W] (D : BoundaryGraphData W 2)
    (k : Fin 2) {u : W → ℝ → ℝ} {S : Set ℝ} (hcont : ∀ z : W, ContinuousOn (u z) S) (y : W) :
    ContinuousOn (fun s ↦ interiorLaplacian D k (fun z ↦ u z s) y) S := by
  classical
  simp only [interiorLaplacian_apply]
  refine Finset.univ.induction_on continuousOn_const fun z T hz ih ↦ ?_
  simp_rw [Finset.sum_insert hz]
  exact (((hcont z).sub (hcont y)).mul continuousOn_const).add ih

/-- Space-constant coupled upper-lower ODE sandwich principle on `[t₀, ∞)` for the Neumann
Lotka–Volterra system. -/
theorem neumann_ode_sandwich_Ici {W : Type*} [Fintype W]
    (D : BoundaryGraphData W 2) (p : LVParams) {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D .neumannInt p u₀ v₀ u v)
    (hnn : ∀ x : W, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (uBar uUnder vBar vUnder uBar' uUnder' vBar' vUnder' : ℝ → ℝ)
    (huB_reg : IsTimeC1Ici (D.interior : Set W) (fun _ t ↦ uBar t))
    (huU_reg : IsTimeC1Ici (D.interior : Set W) (fun _ t ↦ uUnder t))
    (hvB_reg : IsTimeC1Ici (D.interior : Set W) (fun _ t ↦ vBar t))
    (hvU_reg : IsTimeC1Ici (D.interior : Set W) (fun _ t ↦ vUnder t))
    (huB_d : ∀ t > t₀, HasDerivAt uBar (uBar' t) t)
    (huU_d : ∀ t > t₀, HasDerivAt uUnder (uUnder' t) t)
    (hvB_d : ∀ t > t₀, HasDerivAt vBar (vBar' t) t)
    (hvU_d : ∀ t > t₀, HasDerivAt vUnder (vUnder' t) t)
    (hu_nn : ∀ t > t₀, 0 ≤ uUnder t) (hu_le : ∀ t > t₀, uUnder t ≤ uBar t)
    (hv_nn : ∀ t > t₀, 0 ≤ vUnder t) (hv_le : ∀ t > t₀, vUnder t ≤ vBar t)
    (hode_uB : ∀ t > t₀, uBar t * (p.a₁ - p.b₁ * uBar t - p.c₁ * vUnder t) ≤ uBar' t)
    (hode_uU : ∀ t > t₀, uUnder' t ≤ uUnder t * (p.a₁ - p.b₁ * uUnder t - p.c₁ * vBar t))
    (hode_vB : ∀ t > t₀, vBar t * (p.a₂ - p.b₂ * uUnder t - p.c₂ * vBar t) ≤ vBar' t)
    (hode_vU : ∀ t > t₀, vUnder' t ≤ vUnder t * (p.a₂ - p.b₂ * uBar t - p.c₂ * vUnder t))
    (hinit_u : ∀ x : W, uUnder t₀ ≤ u x t₀ ∧ u x t₀ ≤ uBar t₀)
    (hinit_v : ∀ x : W, vUnder t₀ ≤ v x t₀ ∧ v x t₀ ≤ vBar t₀) :
    ∀ x : W, ∀ t ≥ t₀,
      (uUnder t ≤ u x t ∧ u x t ≤ uBar t) ∧ (vUnder t ≤ v x t ∧ v x t ≤ vBar t) := by
  let F : Fin 2 → W → ℝ → (Fin 2 → ℝ) → ℝ := fun k x t z ↦ lvReaction p k x t z
  let bk : Fin 2 → BoundaryKind := fun _ ↦ .neumannInt
  let g : Fin 2 → W → ℝ → ℝ := fun _ _ _ ↦ 0
  let φ : Fin 2 → W → ℝ := fun k x ↦ if k = 0 then u x t₀ else v x t₀
  let wBar : Fin 2 → W → ℝ → ℝ := fun k _ τ ↦ if k = 0 then uBar (t₀ + τ) else vBar (t₀ + τ)
  let wUnder : Fin 2 → W → ℝ → ℝ :=
    fun k _ τ ↦ if k = 0 then uUnder (t₀ + τ) else vUnder (t₀ + τ)
  let w : Fin 2 → W → ℝ → ℝ := fun k x τ ↦ if k = 0 then u x (t₀ + τ) else v x (t₀ + τ)
  have hshift_pos : ∀ {τ : ℝ}, 0 < τ → t₀ < t₀ + τ := fun hτ ↦ by linarith
  have hwB_le : ∀ k x, ∀ τ > 0, wUnder k x τ ≤ wBar k x τ := fun k _ τ hτ ↦ by
    fin_cases k
    · exact hu_le (t₀ + τ) (hshift_pos hτ)
    · exact hv_le (t₀ + τ) (hshift_pos hτ)
  have hwU_nn : ∀ k x, ∀ τ > 0, 0 ≤ wUnder k x τ := fun k _ τ hτ ↦ by
    fin_cases k
    · exact hu_nn (t₀ + τ) (hshift_pos hτ)
    · exact hv_nn (t₀ + τ) (hshift_pos hτ)
  have hlip_w : ∀ T > 0, ∃ M : ℝ, IsFieldLipschitzOn (D.interior : Set W) (Ioc 0 T) F
      (fun k x τ ↦ min (wBar k x τ) (wUnder k x τ))
      (fun k x τ ↦ max (wBar k x τ) (wUnder k x τ)) M := by
    intro T hT
    obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((huB_reg.1 D.interior_nonempty.choose).mono
        (Icc_subset_Ici_self.trans' (Icc_subset_Icc_left ht₀)))
    obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hvB_reg.1 D.interior_nonempty.choose).mono
        (Icc_subset_Ici_self.trans' (Icc_subset_Icc_left ht₀)))
    obtain ⟨M, _, hM⟩ := lvReaction_lipschitzOn (D.interior : Set W) (Ioc 0 T) p
      (le_max_right Bu 0) (le_max_right Bv 0)
    refine ⟨M, hM.1, fun k x hx τ hτ a b ha hb ↦ hM.2 k x hx τ hτ a b (fun j ↦ ?_) (fun j ↦ ?_)⟩
    · have hmem : t₀ + τ ∈ Icc t₀ (t₀ + T) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      fin_cases j
      · obtain ⟨hlo, hhi⟩ := ha 0
        have hle := hwB_le 0 x τ hτ.1
        simp only [min_eq_right hle, max_eq_left hle] at hlo hhi
        exact ⟨(hwU_nn 0 x τ hτ.1).trans hlo,
          hhi.trans (((le_abs_self _).trans (hBu (t₀ + τ) hmem)).trans (le_max_left _ _))⟩
      · obtain ⟨hlo, hhi⟩ := ha 1
        have hle := hwB_le 1 x τ hτ.1
        simp only [min_eq_right hle, max_eq_left hle] at hlo hhi
        exact ⟨(hwU_nn 1 x τ hτ.1).trans hlo,
          hhi.trans (((le_abs_self _).trans (hBv (t₀ + τ) hmem)).trans (le_max_left _ _))⟩
    · have hmem : t₀ + τ ∈ Icc t₀ (t₀ + T) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      fin_cases j
      · obtain ⟨hlo, hhi⟩ := hb 0
        have hle := hwB_le 0 x τ hτ.1
        simp only [min_eq_right hle, max_eq_left hle] at hlo hhi
        exact ⟨(hwU_nn 0 x τ hτ.1).trans hlo,
          hhi.trans (((le_abs_self _).trans (hBu (t₀ + τ) hmem)).trans (le_max_left _ _))⟩
      · obtain ⟨hlo, hhi⟩ := hb 1
        have hle := hwB_le 1 x τ hτ.1
        simp only [min_eq_right hle, max_eq_left hle] at hlo hhi
        exact ⟨(hwU_nn 1 x τ hτ.1).trans hlo,
          hhi.trans (((le_abs_self _).trans (hBv (t₀ + τ) hmem)).trans (le_max_left _ _))⟩
  have hcul : ∀ T > 0, IsCoupledUpperLowerBoundary D bk F (fun _ ↦ ∅) g φ T wBar wUnder := by
    intro T _
    refine ⟨lvReaction_mixedQuasimonotone_on (D.interior : Set W) (Ioc 0 T) p
        (fun k x _ τ hτ ↦ le_min ((hwU_nn k x τ hτ.1).trans (hwB_le k x τ hτ.1))
          (hwU_nn k x τ hτ.1)),
      fun k ↦ isTimeC1On_of_ici (by
        fin_cases k <;> [exact isTimeC1Ici_shift ht₀ huB_reg; exact isTimeC1Ici_shift ht₀ hvB_reg]),
      fun k ↦ isTimeC1On_of_ici (by
        fin_cases k <;> [exact isTimeC1Ici_shift ht₀ huU_reg; exact isTimeC1Ici_shift ht₀ hvU_reg]),
      fun k ↦ ?_,
      fun k x _ _ _ ↦ ⟨by rw [boundaryOp_const_neumann D (Or.inl (rfl : bk k = .neumannInt))],
        by rw [boundaryOp_const_neumann D (Or.inl (rfl : bk k = .neumannInt))]⟩,
      fun k x ↦ ?_⟩
    · rcases k with ⟨_ | _ | _, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]
        refine ⟨fun _ τ ↦ uBar' (t₀ + τ), fun _ τ ↦ uUnder' (t₀ + τ), fun x _ τ hτ ↦ ?_⟩
        have h1 : HasDerivWithinAt (fun s ↦ uBar (t₀ + s)) (uBar' (t₀ + τ)) (Icc 0 T) τ := by
          have hd : HasDerivAt (fun s ↦ t₀ + s) 1 τ := by simpa using (hasDerivAt_id τ).const_add t₀
          exact (((huB_d (t₀ + τ) (hshift_pos hτ.1)).comp τ hd).congr_deriv
            (mul_one _)).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun s ↦ uUnder (t₀ + s)) (uUnder' (t₀ + τ)) (Icc 0 T) τ := by
          have hd : HasDerivAt (fun s ↦ t₀ + s) 1 τ := by simpa using (hasDerivAt_id τ).const_add t₀
          exact (((huU_d (t₀ + τ) (hshift_pos hτ.1)).comp τ hd).congr_deriv
            (mul_one _)).hasDerivWithinAt
        refine ⟨h1, h2, ?_, ?_⟩
        · dsimp only [F, wBar, wUnder]
          rw [parabolicBoundaryVal_const_space]
          simp only [lvReaction_zero, coupleVec_apply, Finset.notMem_empty, or_false,
            ↓reduceIte, one_ne_zero]
          exact hode_uB (t₀ + τ) (hshift_pos hτ.1)
        · dsimp only [F, wBar, wUnder]
          rw [parabolicBoundaryVal_const_space]
          simp only [lvReaction_zero, coupleVec_apply, Finset.notMem_empty, or_false,
            ↓reduceIte, one_ne_zero]
          exact hode_uU (t₀ + τ) (hshift_pos hτ.1)
      · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl]
        refine ⟨fun _ τ ↦ vBar' (t₀ + τ), fun _ τ ↦ vUnder' (t₀ + τ), fun x _ τ hτ ↦ ?_⟩
        have h1 : HasDerivWithinAt (fun s ↦ vBar (t₀ + s)) (vBar' (t₀ + τ)) (Icc 0 T) τ := by
          have hd : HasDerivAt (fun s ↦ t₀ + s) 1 τ := by simpa using (hasDerivAt_id τ).const_add t₀
          exact (((hvB_d (t₀ + τ) (hshift_pos hτ.1)).comp τ hd).congr_deriv
            (mul_one _)).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun s ↦ vUnder (t₀ + s)) (vUnder' (t₀ + τ)) (Icc 0 T) τ := by
          have hd : HasDerivAt (fun s ↦ t₀ + s) 1 τ := by simpa using (hasDerivAt_id τ).const_add t₀
          exact (((hvU_d (t₀ + τ) (hshift_pos hτ.1)).comp τ hd).congr_deriv
            (mul_one _)).hasDerivWithinAt
        refine ⟨h1, h2, ?_, ?_⟩
        · dsimp only [F, wBar, wUnder]
          rw [parabolicBoundaryVal_const_space]
          simp only [lvReaction_one, coupleVec_apply, Finset.notMem_empty, or_false,
            ↓reduceIte, zero_ne_one]
          exact hode_vB (t₀ + τ) (hshift_pos hτ.1)
        · dsimp only [F, wBar, wUnder]
          rw [parabolicBoundaryVal_const_space]
          simp only [lvReaction_one, coupleVec_apply, Finset.notMem_empty, or_false,
            ↓reduceIte, zero_ne_one]
          exact hode_vU (t₀ + τ) (hshift_pos hτ.1)
      · omega
    · fin_cases k
      · simpa [wUnder, wBar, φ] using hinit_u x
      · simpa [wUnder, wBar, φ] using hinit_v x
  have hφ0 : φ 0 = fun y ↦ u y t₀ := funext fun _ ↦ rfl
  have hφ1 : φ 1 = fun y ↦ v y t₀ := funext fun _ ↦ by simp [φ]
  obtain ⟨wStar, hwStar_sol, hwStar_ord, _⟩ := existsUnique_parabolic_boundary_global D bk
    hcul hlip_w
    (fun k x _ ↦ by
      dsimp only [F]; simp only [lvReaction_def]; split_ifs <;> fun_prop)
    (fun _ _ ↦ continuousOn_const)
    (fun k x hx ↦ by
      rcases k with ⟨_ | _ | _, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl, hφ0]
        simpa [g, bk] using (hsol.2.2.2.1 x hx t₀ ht₀).1
      · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl, hφ1]
        simpa [g, bk] using (hsol.2.2.2.1 x hx t₀ ht₀).2
      · omega)
  have hw_eq_wStar : ∀ k x, ∀ τ ≥ 0, w k x τ = wStar k x τ := by
    intro k x τ hτ
    let T := τ + 1
    have hT : 0 < T := by linarith
    obtain ⟨w₀, _⟩ := D.interior_nonempty
    have : Nonempty W := ⟨w₀⟩
    choose Cu hCu using fun y : W ↦
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (((isTimeC1Ici_shift ht₀ hsol.1).1 y).mono Icc_subset_Ici_self)
    choose Cv hCv using fun y : W ↦
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (((isTimeC1Ici_shift ht₀ hsol.2.1).1 y).mono Icc_subset_Ici_self)
    choose CuS hCuS using fun y : W ↦
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (((hwStar_sol.1 0).1 y).mono Icc_subset_Ici_self)
    choose CvS hCvS using fun y : W ↦
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (((hwStar_sol.1 1).1 y).mono Icc_subset_Ici_self)
    let M₁ := max (p.a₁ / p.b₁)
      (max (Finset.univ.sup' Finset.univ_nonempty Cu) (Finset.univ.sup' Finset.univ_nonempty CuS))
    let M₂ := max (p.a₂ / p.c₂)
      (max (Finset.univ.sup' Finset.univ_nonempty Cv) (Finset.univ.sup' Finset.univ_nonempty CvS))
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (div_pos p.ha₁ p.hb₁) (le_max_left _ _)
    have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (div_pos p.ha₂ p.hc₂) (le_max_left _ _)
    obtain ⟨L, _, hL⟩ := lvReaction_lipschitzOn (D.interior : Set W) (Ioc 0 T) p
      hM₁_pos.le hM₂_pos.le
    let boxBar : Fin 2 → W → ℝ → ℝ := fun j _ _ ↦ if j = 0 then M₁ else M₂
    let boxUnder : Fin 2 → W → ℝ → ℝ := fun _ _ _ ↦ 0
    have hmin_box : (fun j y s ↦ min (boxBar j y s) (boxUnder j y s)) = fun _ _ _ ↦ 0 := by
      ext j y s; dsimp only [boxBar, boxUnder]; split_ifs <;> simp [hM₁_pos.le, hM₂_pos.le]
    have hmax_box : (fun j y s ↦ max (boxBar j y s) (boxUnder j y s)) = boxBar := by
      ext j y s; dsimp only [boxBar, boxUnder]; split_ifs <;> simp [hM₁_pos.le, hM₂_pos.le]
    obtain ⟨_, _, _, _, _, _, _, huniq⟩ := monotone_iterates_boundary D bk hT
      (isCoupledUpperLowerBoundary_const_box D p (φ := φ) hM₁_pos.le hM₂_pos.le (le_max_left _ _)
        (le_max_left _ _)
        (fun y ↦ ⟨(hnn y t₀ ht₀).1, by
          have hb : (fun x τ ↦ u x (t₀ + τ)) y 0 ≤ M₁ :=
            ((le_abs_self _).trans (hCu y 0 ⟨le_rfl, hT.le⟩)).trans
              ((Finset.le_sup' Cu (Finset.mem_univ y)).trans
                ((le_max_left _ _).trans (le_max_right _ _)))
          rw [hφ0]; simpa using hb⟩)
        (fun y ↦ ⟨(hnn y t₀ ht₀).2, by
          have hb : (fun x τ ↦ v x (t₀ + τ)) y 0 ≤ M₂ :=
            ((le_abs_self _).trans (hCv y 0 ⟨le_rfl, hT.le⟩)).trans
              ((Finset.le_sup' Cv (Finset.mem_univ y)).trans
                ((le_max_left _ _).trans (le_max_right _ _)))
          rw [hφ1]; simpa using hb⟩))
      (by rw [hmin_box, hmax_box]; exact hL)
      (fun j _ _ ↦ by simp only [lvReaction_def]; split_ifs <;> fun_prop)
      (fun _ _ ↦ continuousOn_const)
      (fun j y hy ↦ by
        rcases j with ⟨_ | _ | _, hj⟩
        · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, hφ0]
          simpa [g, bk] using (hsol.2.2.2.1 y hy t₀ ht₀).1
        · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, hφ1]
          simpa [g, bk] using (hsol.2.2.2.1 y hy t₀ ht₀).2
        · omega)
    have hsub : Ioc 0 T ⊆ Ici 0 := fun _ h ↦ mem_Ici.mpr h.1.le
    have hw_sol : IsParabolicBoundarySol D bk F g φ T w := by
      refine ⟨fun j ↦ isTimeC1On_of_ici (by
        fin_cases j <;> [exact isTimeC1Ici_shift ht₀ hsol.1; exact isTimeC1Ici_shift ht₀ hsol.2.1]),
        fun j ↦ ?_⟩
      rcases j with ⟨_ | _ | _, hj⟩
      · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl]
        refine ⟨fun y s ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ u z (t₀ + s)) y +
            u y (t₀ + s) * (p.a₁ - p.b₁ * u y (t₀ + s) - p.c₁ * v y (t₀ + s)),
          fun y _ ↦ by
            have hc1 : ContinuousOn (fun s ↦ D.diff 0 * interiorLaplacian D 0
                (fun z ↦ u z (t₀ + s)) y) (Ioc 0 T) :=
              continuousOn_const.mul (continuousOn_interiorLaplacian D 0
                (fun z ↦ ((isTimeC1Ici_shift ht₀ hsol.1).1 z).mono hsub) y)
            have hc2 : ContinuousOn (fun s ↦ u y (t₀ + s) *
                (p.a₁ - p.b₁ * u y (t₀ + s) - p.c₁ * v y (t₀ + s))) (Ioc 0 T) := by
              have hu := ((isTimeC1Ici_shift ht₀ hsol.1).1 y).mono hsub
              have hv := ((isTimeC1Ici_shift ht₀ hsol.2.1).1 y).mono hsub
              exact hu.mul ((continuousOn_const.sub (continuousOn_const.mul hu)).sub
                (continuousOn_const.mul hv))
            exact hc1.add hc2,
          fun y hy s hs ↦ ?_,
          fun y hy s hs ↦ (hsol.2.2.2.1 y hy (t₀ + s) (add_nonneg ht₀ hs.1)).1,
          fun _ ↦ by simp [w, φ]⟩
        have hd : HasDerivAt (fun r ↦ t₀ + r) 1 s := by simpa using (hasDerivAt_id s).const_add t₀
        refine ⟨(((hsol.2.2.1 y hy (t₀ + s) (add_pos_of_nonneg_of_pos ht₀ hs.1)).1.comp
            s hd).congr_deriv (mul_one _)).hasDerivWithinAt, ?_⟩
        simp only [w, parabolicBoundaryVal_apply, F, lvReaction_zero, one_ne_zero, ↓reduceIte]; ring
      · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl]
        refine ⟨fun y s ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ v z (t₀ + s)) y +
            v y (t₀ + s) * (p.a₂ - p.b₂ * u y (t₀ + s) - p.c₂ * v y (t₀ + s)),
          fun y _ ↦ by
            have hc1 : ContinuousOn (fun s ↦ D.diff 1 * interiorLaplacian D 1
                (fun z ↦ v z (t₀ + s)) y) (Ioc 0 T) :=
              continuousOn_const.mul (continuousOn_interiorLaplacian D 1
                (fun z ↦ ((isTimeC1Ici_shift ht₀ hsol.2.1).1 z).mono hsub) y)
            have hc2 : ContinuousOn (fun s ↦ v y (t₀ + s) *
                (p.a₂ - p.b₂ * u y (t₀ + s) - p.c₂ * v y (t₀ + s))) (Ioc 0 T) := by
              have hu := ((isTimeC1Ici_shift ht₀ hsol.1).1 y).mono hsub
              have hv := ((isTimeC1Ici_shift ht₀ hsol.2.1).1 y).mono hsub
              exact hv.mul ((continuousOn_const.sub (continuousOn_const.mul hu)).sub
                (continuousOn_const.mul hv))
            exact hc1.add hc2,
          fun y hy s hs ↦ ?_,
          fun y hy s hs ↦ (hsol.2.2.2.1 y hy (t₀ + s) (add_nonneg ht₀ hs.1)).2,
          fun _ ↦ by simp [w, φ]⟩
        have hd : HasDerivAt (fun r ↦ t₀ + r) 1 s := by simpa using (hasDerivAt_id s).const_add t₀
        refine ⟨(((hsol.2.2.1 y hy (t₀ + s) (add_pos_of_nonneg_of_pos ht₀ hs.1)).2.comp
            s hd).congr_deriv (mul_one _)).hasDerivWithinAt, ?_⟩
        simp only [w, parabolicBoundaryVal_apply, F, lvReaction_one, one_ne_zero, ↓reduceIte]; ring
      · omega
    have hwStar_sol_T : IsParabolicBoundarySol D bk F g φ T wStar := by
      refine ⟨fun j ↦ isTimeC1On_of_ici (hwStar_sol.1 j), fun j ↦ ?_⟩
      fin_cases j
      · refine ⟨fun y s ↦ D.diff 0 * interiorLaplacian D 0 (fun z ↦ wStar 0 z s) y +
            F 0 y s (fun l ↦ wStar l y s),
          fun y _ ↦ by
            have hc1 : ContinuousOn (fun s ↦ D.diff 0 * interiorLaplacian D 0
                (fun z ↦ wStar 0 z s) y) (Ioc 0 T) :=
              continuousOn_const.mul (continuousOn_interiorLaplacian D 0
                (fun z ↦ ((hwStar_sol.1 0).1 z).mono hsub) y)
            have hc2 : ContinuousOn (fun s ↦ F 0 y s (fun l ↦ wStar l y s)) (Ioc 0 T) := by
              dsimp only [F]; simp only [lvReaction_zero]
              have h0 := ((hwStar_sol.1 0).1 y).mono hsub
              have h1 := ((hwStar_sol.1 1).1 y).mono hsub
              exact h0.mul ((continuousOn_const.sub (continuousOn_const.mul h0)).sub
                (continuousOn_const.mul h1))
            exact hc1.add hc2,
          fun y hy s hs ↦ ⟨(hwStar_sol.2.1 0 y hy s hs.1).hasDerivWithinAt, by
            simp [parabolicBoundaryVal_apply]⟩,
          fun y hy s hs ↦ hwStar_sol.2.2.1 0 y hy s hs.1,
          fun y ↦ hwStar_sol.2.2.2 0 y⟩
      · refine ⟨fun y s ↦ D.diff 1 * interiorLaplacian D 1 (fun z ↦ wStar 1 z s) y +
            F 1 y s (fun l ↦ wStar l y s),
          fun y _ ↦ by
            have hc1 : ContinuousOn (fun s ↦ D.diff 1 * interiorLaplacian D 1
                (fun z ↦ wStar 1 z s) y) (Ioc 0 T) :=
              continuousOn_const.mul (continuousOn_interiorLaplacian D 1
                (fun z ↦ ((hwStar_sol.1 1).1 z).mono hsub) y)
            have hc2 : ContinuousOn (fun s ↦ F 1 y s (fun l ↦ wStar l y s)) (Ioc 0 T) := by
              dsimp only [F]; simp only [lvReaction_one]
              have h0 := ((hwStar_sol.1 0).1 y).mono hsub
              have h1 := ((hwStar_sol.1 1).1 y).mono hsub
              exact h1.mul ((continuousOn_const.sub (continuousOn_const.mul h0)).sub
                (continuousOn_const.mul h1))
            exact hc1.add hc2,
          fun y hy s hs ↦ ⟨(hwStar_sol.2.1 1 y hy s hs.1).hasDerivWithinAt, by
            simp [parabolicBoundaryVal_apply]⟩,
          fun y hy s hs ↦ hwStar_sol.2.2.1 1 y hy s hs.1,
          fun y ↦ hwStar_sol.2.2.2 1 y⟩
    have hw_box : ∀ j y, ∀ s ∈ Icc 0 T, boxUnder j y s ≤ w j y s ∧ w j y s ≤ boxBar j y s := by
      intro j y s hs; fin_cases j
      · exact ⟨(hnn y (t₀ + s) (add_nonneg ht₀ hs.1)).1,
          ((le_abs_self _).trans (hCu y s hs)).trans
            ((Finset.le_sup' Cu (Finset.mem_univ y)).trans
              ((le_max_left _ _).trans (le_max_right _ _)))⟩
      · exact ⟨(hnn y (t₀ + s) (add_nonneg ht₀ hs.1)).2,
          ((le_abs_self _).trans (hCv y s hs)).trans
            ((Finset.le_sup' Cv (Finset.mem_univ y)).trans
              ((le_max_left _ _).trans (le_max_right _ _)))⟩
    have hwStar_box : ∀ j y, ∀ s ∈ Icc 0 T,
        boxUnder j y s ≤ wStar j y s ∧ wStar j y s ≤ boxBar j y s := by
      intro j y s hs
      rcases j with ⟨_ | _ | _, hj⟩
      · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl]
        refine ⟨?_, ((le_abs_self _).trans (hCuS y s hs)).trans
          ((Finset.le_sup' CuS (Finset.mem_univ y)).trans
            ((le_max_right _ _).trans (le_max_right _ _)))⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [hwStar_sol.2.2.2 0 y]; exact (hnn y t₀ ht₀).1
        · exact (hwU_nn 0 y s hs0).trans (hwStar_ord 0 y s hs.1).1
      · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl]
        refine ⟨?_, ((le_abs_self _).trans (hCvS y s hs)).trans
          ((Finset.le_sup' CvS (Finset.mem_univ y)).trans
            ((le_max_right _ _).trans (le_max_right _ _)))⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [hwStar_sol.2.2.2 1 y]; exact (hnn y t₀ ht₀).2
        · exact (hwU_nn 1 y s hs0).trans (hwStar_ord 1 y s hs.1).1
      · omega
    exact (huniq w hw_sol hw_box k x τ ⟨hτ, by linarith⟩).trans
      (huniq wStar hwStar_sol_T hwStar_box k x τ ⟨hτ, by linarith⟩).symm
  intro x t ht
  have hτ : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have heq0 := hw_eq_wStar 0 x (t - t₀) hτ
  have heq1 := hw_eq_wStar 1 x (t - t₀) hτ
  have hord0 := hwStar_ord 0 x (t - t₀) hτ
  have hord1 := hwStar_ord 1 x (t - t₀) hτ
  simp only [w, wUnder, wBar, add_sub_cancel, one_ne_zero, ↓reduceIte]
    at heq0 heq1 hord0 hord1
  rw [heq0, heq1]
  exact ⟨hord0, hord1⟩

end NeumannSandwich

/-! ### Species Swap Symmetry and Real Interval Helpers -/

section Symmetry

/-- Swap the two species graph layers in `BoundaryGraphData W 2`. -/
@[expose] def swapBoundaryGraphData {W : Type*} [Fintype W] (D : BoundaryGraphData W 2) :
    BoundaryGraphData W 2 where
  interior := D.interior
  interior_nonempty := D.interior_nonempty
  boundary_nonempty := D.boundary_nonempty
  weight := fun k ↦ D.weight (1 - k)
  meas := fun k ↦ D.meas (1 - k)
  diff := fun k ↦ D.diff (1 - k)
  isWeight := fun k ↦ D.isWeight (1 - k)
  meas_pos := fun k ↦ D.meas_pos (1 - k)
  diff_pos := fun k ↦ D.diff_pos (1 - k)
  boundary_adj := fun k ↦ D.boundary_adj (1 - k)
  interior_connected := fun k ↦ D.interior_connected (1 - k)

/-- Swap the two competing species in `LVParams`. -/
@[expose] def swapLVParams (p : LVParams) : LVParams where
  a₁ := p.a₂
  b₁ := p.c₂
  c₁ := p.b₂
  a₂ := p.a₁
  b₂ := p.c₁
  c₂ := p.b₁
  ha₁ := p.ha₂
  hb₁ := p.hc₂
  hc₁ := p.hb₂
  ha₂ := p.ha₁
  hb₂ := p.hc₁
  hc₂ := p.hb₁

@[simp] theorem swapLVParams_a₁ (p : LVParams) : (swapLVParams p).a₁ = p.a₂ := rfl
@[simp] theorem swapLVParams_b₁ (p : LVParams) : (swapLVParams p).b₁ = p.c₂ := rfl
@[simp] theorem swapLVParams_c₁ (p : LVParams) : (swapLVParams p).c₁ = p.b₂ := rfl
@[simp] theorem swapLVParams_a₂ (p : LVParams) : (swapLVParams p).a₂ = p.a₁ := rfl
@[simp] theorem swapLVParams_b₂ (p : LVParams) : (swapLVParams p).b₂ = p.c₁ := rfl
@[simp] theorem swapLVParams_c₂ (p : LVParams) : (swapLVParams p).c₂ = p.b₁ := rfl

/-- Swapping species preserves `IsLVBoundarySol`. -/
theorem isLVBoundarySol_swap {W : Type*} [Fintype W]
    {D : BoundaryGraphData W 2} {bk : BoundaryKind} {p : LVParams}
    {u₀ v₀ : W → ℝ} {u v : W → ℝ → ℝ}
    (hsol : IsLVBoundarySol D bk p u₀ v₀ u v) :
    IsLVBoundarySol (swapBoundaryGraphData D) bk (swapLVParams p) v₀ u₀ v u := by
  refine ⟨hsol.2.1, hsol.1, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
    fun x ↦ ⟨(hsol.2.2.2.2 x).2, (hsol.2.2.2.2 x).1⟩⟩
  · obtain ⟨hu, hv⟩ := hsol.2.2.1 x hx t ht
    refine ⟨?_, ?_⟩
    · have h1 : (swapBoundaryGraphData D).diff 0 *
          interiorLaplacian (swapBoundaryGraphData D) 0 (fun y ↦ v y t) x +
          v x t * ((swapLVParams p).a₁ - (swapLVParams p).b₁ * v x t -
            (swapLVParams p).c₁ * u x t) =
          D.diff 1 * interiorLaplacian D 1 (fun y ↦ v y t) x +
          v x t * (p.a₂ - p.b₂ * u x t - p.c₂ * v x t) := by
        dsimp only [swapBoundaryGraphData]
        simp only [swapLVParams_a₁, swapLVParams_b₁, swapLVParams_c₁, interiorLaplacian_apply]
        simp only [sub_zero]; ring
      rwa [h1]
    · have h2 : (swapBoundaryGraphData D).diff 1 *
          interiorLaplacian (swapBoundaryGraphData D) 1 (fun y ↦ u y t) x +
          u x t * ((swapLVParams p).a₂ - (swapLVParams p).b₂ * v x t -
            (swapLVParams p).c₂ * u x t) =
          D.diff 0 * interiorLaplacian D 0 (fun y ↦ u y t) x +
          u x t * (p.a₁ - p.b₁ * u x t - p.c₁ * v x t) := by
        dsimp only [swapBoundaryGraphData]
        simp only [swapLVParams_a₂, swapLVParams_b₂, swapLVParams_c₂, interiorLaplacian_apply]
        simp only [sub_self]; ring
      rwa [h2]
  · obtain ⟨hu, hv⟩ := hsol.2.2.2.1 x hx t ht
    refine ⟨?_, ?_⟩
    · have h1 : boundaryOp (swapBoundaryGraphData D) (fun _ ↦ bk) 0 (fun y ↦ v y t) x =
          boundaryOp D (fun _ ↦ bk) 1 (fun y ↦ v y t) x := by
        dsimp only [swapBoundaryGraphData]; simp only [boundaryOp_def, sub_zero]
      rwa [h1]
    · have h2 : boundaryOp (swapBoundaryGraphData D) (fun _ ↦ bk) 1 (fun y ↦ u y t) x =
          boundaryOp D (fun _ ↦ bk) 0 (fun y ↦ u y t) x := by
        dsimp only [swapBoundaryGraphData]; simp only [boundaryOp_def, sub_self]
      rwa [h2]

theorem lvDet_swap (p : LVParams) : lvDet (swapLVParams p) = lvDet p := by
  simp only [lvDet_def, swapLVParams_b₁, swapLVParams_c₂, swapLVParams_b₂, swapLVParams_c₁]; ring

theorem lvXi_swap (p : LVParams) : lvXi (swapLVParams p) = lvEta p := by
  simp only [lvXi_def, lvEta_def, lvDet_def, swapLVParams_a₁, swapLVParams_c₂, swapLVParams_a₂,
    swapLVParams_c₁, swapLVParams_b₁, swapLVParams_b₂]; ring

theorem lvEta_swap (p : LVParams) : lvEta (swapLVParams p) = lvXi p := by
  simp only [lvXi_def, lvEta_def, lvDet_def, swapLVParams_a₁, swapLVParams_c₂, swapLVParams_a₂,
    swapLVParams_c₁, swapLVParams_b₁, swapLVParams_b₂]; ring

theorem lvXi_lvEta_eqs (p : LVParams) (hdet : lvDet p ≠ 0) :
    p.b₁ * lvXi p + p.c₁ * lvEta p = p.a₁ ∧ p.b₂ * lvXi p + p.c₂ * lvEta p = p.a₂ := by
  simp only [lvXi_def, lvEta_def]
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet, lvDet_def]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet, lvDet_def]; ring

theorem exists_lt_of_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ x, 0 < x ∧ x < a ∧ x < b :=
  ⟨min a b / 2, half_pos (lt_min ha hb), (half_lt_self (lt_min ha hb)).trans_le (min_le_left a b),
    (half_lt_self (lt_min ha hb)).trans_le (min_le_right a b)⟩

end Symmetry

end Papers.arxiv_2209_13327
