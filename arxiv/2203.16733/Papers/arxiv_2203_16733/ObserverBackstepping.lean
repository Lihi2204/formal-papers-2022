module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16733.ObserverResolvent

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Observer Backstepping Transformations and Exponential Stability (Lemma 1 & Theorem 1)

This module formalizes Subsections 3.1, 3.3, and 3.4 of `arXiv:2203.16733` ("Neuron Growth
Output-Feedback Control by PDE Backstepping" by Cenk Demir, Shumon Koga, and Miroslav Krstic):
the direct and inverse observer backstepping transformations (`\eqref{error-bkst-fwd}` and
`\eqref{error-bkst-inv}`), mutual invertibility, transformation of the observer error system
`\eqref{error-PDE}`–`\eqref{error-ODE}` into the target error system
`\eqref{error-tar-PDE1}`–`\eqref{error-tar-ODE}`, spatial `H¹` norm equivalence, the observer
Lyapunov decay inequality, and global exponential stability of the
observer estimation error in the spatial `H¹` norm.

All results are proved under standard Lean axioms.

## Main declarations

* `observerBkstFwd`, `observerBkstInv`, `observerBkstInv_observerBkstFwd`,
  `observerBkstFwd_observerBkstInv`: direct and inverse observer backstepping transformations
  and their mutual invertibility on `[0, l(t)]`.
* `isObserverTargetSol_of_isObserverErrorSol`: derivation of the observer target system
  `IsObserverTargetSol` from `IsObserverErrorSol` using `observerKernelQ_pde`,
  `observerKernelQ_diag`, `partialFst_observerKernelQ_zero`, and `observerKernel_resolvent_QP`.
* `volterra_shift_spatialH1NormSq_le`, `observer_spatialH1NormSq_equiv`: spatial `H¹` norm
  equivalence between the observer error state `u_tilde` and the target state `w_tilde`.
* `observerLyapunov`, `observer_lyapunov_decay`: Lyapunov functional `\tilde{V}` and Lemma 1
  (, `\dot{\tilde{V}} ≤ -α₁ \tilde{V}`).
* `exp_decay_of_derivWithin_Ici_le`, `observerErrorMeasure`, `observer_exponential_stability`:
  differential inequality comparison on `[0, ∞)` and Theorem 1 (,
  `\tilde{\Phi}(t) ≤ M \tilde{\Phi}(0) e^{-κ t}`).
* `exists_observer_stability_witness`: joint non-vacuity check on `biologicalParams` with
  admissible gains `l₁ = 1, l₂ = 0.1, lam = 0.05, gamma₁ = D / a`.

## Source correspondence

* `BIB_CDC21.tex` (Section 3, Subsections 3.1, 3.3, 3.4):
  , , –,
  , –, .
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

/-! ### 1. Direct and Inverse Observer Backstepping Transformations -/

section ObserverBacksteppingTransforms

/-- Direct observer backstepping transformation
`\tilde{w}(x, t) = \tilde{u}(x, t) - \int_x^{l(t)} Q(x, y) \tilde{u}(y, t) dy`
(`\eqref{error-bkst-fwd}`). -/
@[expose] noncomputable def observerBkstFwd (p : AxonParams) (lam gamma₁ : ℝ)
    (l : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - ∫ y in x..(l t), observerKernelQ p lam gamma₁ (x, y) * u y t

/-- Inverse observer backstepping transformation
`\tilde{u}(x, t) = \tilde{w}(x, t) + \int_x^{l(t)} P(x, y) \tilde{w}(y, t) dy`
(`\eqref{error-bkst-inv}`). -/
@[expose] noncomputable def observerBkstInv (p : AxonParams) (lam gamma₁ : ℝ)
    (l : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  w x t + ∫ y in x..(l t), observerKernelP p lam gamma₁ (x, y) * w y t

theorem observerBkstFwd_def (p : AxonParams) (lam gamma₁ : ℝ)
    (l : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    observerBkstFwd p lam gamma₁ l u x t =
      u x t - ∫ y in x..(l t), observerKernelQ p lam gamma₁ (x, y) * u y t := rfl

@[simp, grind =]
theorem observerBkstFwd_apply (p : AxonParams) (lam gamma₁ : ℝ)
    (l : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    observerBkstFwd p lam gamma₁ l u x t =
      u x t - ∫ y in x..(l t), observerKernelQ p lam gamma₁ (x, y) * u y t := rfl

theorem observerBkstInv_def (p : AxonParams) (lam gamma₁ : ℝ)
    (l : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    observerBkstInv p lam gamma₁ l w x t =
      w x t + ∫ y in x..(l t), observerKernelP p lam gamma₁ (x, y) * w y t := rfl

@[simp, grind =]
theorem observerBkstInv_apply (p : AxonParams) (lam gamma₁ : ℝ)
    (l : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    observerBkstInv p lam gamma₁ l w x t =
      w x t + ∫ y in x..(l t), observerKernelP p lam gamma₁ (x, y) * w y t := rfl

private lemma integral_triangle_swap_on {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (uIcc a b ×ˢ uIcc a b)) :
    (∫ y in a..b, ∫ z in y..b, f y z) = ∫ z in a..b, ∫ y in a..z, f y z := by
  set A : ℝ := min a b
  set B : ℝ := max a b
  have hu : uIcc a b = Icc A B := rfl
  rw [hu] at hf
  let F₁ : ℝ → ℝ := fun u ↦ ∫ y in u..b, ∫ z in y..b, f y z
  let F₂ : ℝ → ℝ := fun u ↦ ∫ z in u..b, ∫ y in u..z, f y z
  have ha_ab : a ∈ Icc A B := ⟨min_le_left _ _, le_max_left _ _⟩
  have hb_ab : b ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
  have hinner1 : ContinuousOn (fun y ↦ ∫ z in y..b, f y z) (Icc A B) := by
    have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
      (K := fun _ _ ↦ (1 : ℝ)) (F := fun z y ↦ f y z) (s := fun _ ↦ b) (A := A) (B := B)
      (t₁ := A) (t₂ := B) continuousOn_const
      (hf.comp (continuousOn_snd.prodMk continuousOn_fst) fun (p : ℝ × ℝ) hp ↦ ⟨hp.2, hp.1⟩)
      continuousOn_const fun _ _ ↦ hb_ab
    have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun y hy ↦ ⟨hy, hy⟩
    exact hcomp.congr fun y _ ↦ by simp [Function.uncurry]
  by_cases hAB : A = B
  · have ha_eq : a = b := by
      have ha1 : A ≤ a := min_le_left _ _
      have ha2 : a ≤ B := le_max_left _ _
      have hb1 : A ≤ b := min_le_right _ _
      have hb2 : b ≤ B := le_max_right _ _
      linarith
    subst ha_eq; simp
  · have hAB_lt : A < B := lt_of_le_of_ne min_le_max hAB
    have hd1 : ∀ u ∈ Icc A B, HasDerivWithinAt F₁ (-∫ z in u..b, f u z) (Icc A B) u := by
      intro u hu_mem
      have : Fact (u ∈ Icc A B) := ⟨hu_mem⟩
      exact intervalIntegral.integral_hasDerivWithinAt_left
        ((hinner1.mono (uIcc_subset_Icc hu_mem hb_ab)).intervalIntegrable)
        (hinner1.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
        (hinner1 u hu_mem)
    have hd2 : ∀ u ∈ Icc A B, HasDerivWithinAt F₂ (-∫ z in u..b, f u z) (Icc A B) u := by
      intro u hu_mem
      have hG_cont : ContinuousOn (Function.uncurry fun z v ↦ ∫ y in v..z, f y z)
          (Icc A B ×ˢ Icc A B) := by
        have hbase := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
          (K := fun _ _ ↦ (1 : ℝ)) (F := fun y z ↦ f y z) (s := fun z ↦ z) (A := A) (B := B)
          (t₁ := A) (t₂ := B) continuousOn_const hf continuousOn_id fun _ hz ↦ hz
        have hswap := hbase.comp (continuousOn_snd.prodMk continuousOn_fst)
          (fun p hp ↦ ⟨hp.2, hp.1⟩ : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1))
            (Icc A B ×ˢ Icc A B) (Icc A B ×ˢ Icc A B))
        exact hswap.congr fun _ _ ↦ by simp [Function.uncurry]
      have hGt_cont : ContinuousOn (Function.uncurry fun z v ↦ -f v z) (Icc A B ×ˢ Icc A B) :=
        (hf.comp (continuousOn_snd.prodMk continuousOn_fst)
          (fun p hp ↦ ⟨hp.2, hp.1⟩ : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1))
            (Icc A B ×ˢ Icc A B) (Icc A B ×ˢ Icc A B))).neg
      have hG_deriv : ∀ z ∈ Icc A B, ∀ v ∈ Icc A B,
          HasDerivWithinAt (fun τ ↦ ∫ y in τ..z, f y z) (-f v z) (Icc A B) v := by
        intro z hz v hv
        have : Fact (v ∈ Icc A B) := ⟨hv⟩
        have hf_z : ContinuousOn (fun y ↦ f y z) (Icc A B) :=
          hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, hz⟩
        exact intervalIntegral.integral_hasDerivWithinAt_left
          ((hf_z.mono (uIcc_subset_Icc hv hz)).intervalIntegrable)
          (hf_z.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v)
          (hf_z v hv)
      have hleib := intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn
        hG_cont hGt_cont hG_deriv hb_ab hu_mem eventually_mem_nhdsWithin
        (hasDerivWithinAt_id u (Icc A B))
      simpa [intervalIntegral.integral_same] using hleib
    have hdiff : ∀ u ∈ Icc A B, HasDerivWithinAt (F₁ - F₂) 0 (Icc A B) u := fun u hu_mem ↦ by
      simpa using (hd1 u hu_mem).sub (hd2 u hu_mem)
    have hconst : (F₁ - F₂) b = (F₁ - F₂) a := by
      have hmvt : ‖(F₁ - F₂) b - (F₁ - F₂) a‖ ≤ (0 : ℝ) * ‖b - a‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu_mem ↦ hdiff u hu_mem)
          (fun _ _ ↦ by simp) (convex_Icc A B) ha_ab hb_ab
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
      exact hmvt
    have hb0 : (F₁ - F₂) b = 0 := by simp [F₁, F₂]
    change F₁ a = F₂ a
    linarith [show F₁ a - F₂ a = 0 from hconst.symm.trans hb0]

/-- Mutual invertibility `observerBkstInv (observerBkstFwd u) = u` whenever `y ↦ u y t` is
continuous on `uIcc x (l t)`. -/
theorem observerBkstInv_observerBkstFwd (p : AxonParams) (lam gamma₁ : ℝ)
    {l : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContinuousOn (fun y ↦ u y t) (uIcc x (l t))) :
    observerBkstInv p lam gamma₁ l (observerBkstFwd p lam gamma₁ l u) x t = u x t := by
  set P := observerKernelP p lam gamma₁
  set Q := observerKernelQ p lam gamma₁
  have hP_cont : Continuous P := (contDiff_observerKernelP p lam gamma₁).continuous
  have hQ_cont : Continuous Q := (contDiff_observerKernelQ p lam gamma₁).continuous
  rw [observerBkstInv_apply]
  have hinner : ∀ y ∈ uIcc x (l t),
      P (x, y) * observerBkstFwd p lam gamma₁ l u y t =
        P (x, y) * u y t - ∫ σ in y..(l t), P (x, y) * (Q (y, σ) * u σ t) := by
    intro y _
    rw [observerBkstFwd_apply, mul_sub, ← intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun y ↦ P (x, y) * u y t) volume x (l t) :=
    ((hP_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul hu).intervalIntegrable
  have hf_cont : ContinuousOn (Function.uncurry fun y σ ↦ P (x, y) * (Q (y, σ) * u σ t))
      (uIcc x (l t) ×ˢ uIcc x (l t)) :=
    ((hP_cont.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      ((hQ_cont.comp (continuous_fst.prodMk continuous_snd)).continuousOn.mul
        (hu.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hi2 : IntervalIntegrable (fun y ↦ ∫ σ in y..(l t), P (x, y) * (Q (y, σ) * u σ t))
      volume x (l t) := by
    set A : ℝ := min x (l t)
    set B : ℝ := max x (l t)
    have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
      (K := fun y σ ↦ P (x, y) * Q (y, σ)) (F := fun σ _ ↦ u σ t) (s := fun _ ↦ l t)
      (A := A) (B := B) (t₁ := A) (t₂ := B)
      ((hP_cont.comp (continuous_const.prodMk continuous_fst)).mul
        (hQ_cont.comp (continuous_fst.prodMk continuous_snd))).continuousOn
      (hu.comp continuousOn_fst fun _ hp ↦ hp.1)
      continuousOn_const fun _ _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩
    have hdiag : ContinuousOn (fun y ↦ ∫ σ in y..(l t), P (x, y) * (Q (y, σ) * u σ t))
        (uIcc x (l t)) := by
      have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun y hy ↦ ⟨hy, hy⟩
      refine hcomp.congr fun y _ ↦ ?_
      simp only [Function.uncurry, Function.comp_apply, id_eq, smul_eq_mul]
      exact intervalIntegral.integral_congr fun σ _ ↦ by ring
    exact hdiag.intervalIntegrable
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_sub hi1 hi2,
    integral_triangle_swap_on hf_cont]
  have hres_int : (∫ σ in x..(l t), ∫ y in x..σ, P (x, y) * (Q (y, σ) * u σ t)) =
      (∫ σ in x..(l t), P (x, σ) * u σ t) - ∫ σ in x..(l t), Q (x, σ) * u σ t := by
    have hcongr : (∫ σ in x..(l t), ∫ y in x..σ, P (x, y) * (Q (y, σ) * u σ t)) =
        ∫ σ in x..(l t), (P (x, σ) - Q (x, σ)) * u σ t := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      have hmul : (∫ y in x..σ, P (x, y) * (Q (y, σ) * u σ t)) =
          (∫ y in x..σ, P (x, y) * Q (y, σ)) * u σ t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hmul, ← observerKernel_resolvent_PQ p lam gamma₁ (x, σ)]
    rw [hcongr]
    have hsub_fn : (fun σ ↦ (P (x, σ) - Q (x, σ)) * u σ t) =
        fun σ ↦ P (x, σ) * u σ t - Q (x, σ) * u σ t := funext fun σ ↦ sub_mul _ _ _
    have hiQ : IntervalIntegrable (fun σ ↦ Q (x, σ) * u σ t) volume x (l t) :=
      ((hQ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        hu).intervalIntegrable
    rw [hsub_fn, intervalIntegral.integral_sub hi1 hiQ]
  rw [hres_int, observerBkstFwd_apply]
  ring

/-- Mutual invertibility `observerBkstFwd (observerBkstInv w) = w` whenever `y ↦ w y t` is
continuous on `uIcc x (l t)`. -/
theorem observerBkstFwd_observerBkstInv (p : AxonParams) (lam gamma₁ : ℝ)
    {l : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hw : ContinuousOn (fun y ↦ w y t) (uIcc x (l t))) :
    observerBkstFwd p lam gamma₁ l (observerBkstInv p lam gamma₁ l w) x t = w x t := by
  set P := observerKernelP p lam gamma₁
  set Q := observerKernelQ p lam gamma₁
  have hP_cont : Continuous P := (contDiff_observerKernelP p lam gamma₁).continuous
  have hQ_cont : Continuous Q := (contDiff_observerKernelQ p lam gamma₁).continuous
  rw [observerBkstFwd_apply]
  have hinner : ∀ y ∈ uIcc x (l t),
      Q (x, y) * observerBkstInv p lam gamma₁ l w y t =
        Q (x, y) * w y t + ∫ σ in y..(l t), Q (x, y) * (P (y, σ) * w σ t) := by
    intro y _
    rw [observerBkstInv_apply, mul_add, ← intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun y ↦ Q (x, y) * w y t) volume x (l t) :=
    ((hQ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul hw).intervalIntegrable
  have hf_cont : ContinuousOn (Function.uncurry fun y σ ↦ Q (x, y) * (P (y, σ) * w σ t))
      (uIcc x (l t) ×ˢ uIcc x (l t)) :=
    ((hQ_cont.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      ((hP_cont.comp (continuous_fst.prodMk continuous_snd)).continuousOn.mul
        (hw.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hi2 : IntervalIntegrable (fun y ↦ ∫ σ in y..(l t), Q (x, y) * (P (y, σ) * w σ t))
      volume x (l t) := by
    set A : ℝ := min x (l t)
    set B : ℝ := max x (l t)
    have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
      (K := fun y σ ↦ Q (x, y) * P (y, σ)) (F := fun σ _ ↦ w σ t) (s := fun _ ↦ l t)
      (A := A) (B := B) (t₁ := A) (t₂ := B)
      ((hQ_cont.comp (continuous_const.prodMk continuous_fst)).mul
        (hP_cont.comp (continuous_fst.prodMk continuous_snd))).continuousOn
      (hw.comp continuousOn_fst fun _ hp ↦ hp.1)
      continuousOn_const fun _ _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩
    have hdiag : ContinuousOn (fun y ↦ ∫ σ in y..(l t), Q (x, y) * (P (y, σ) * w σ t))
        (uIcc x (l t)) := by
      have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun y hy ↦ ⟨hy, hy⟩
      refine hcomp.congr fun y _ ↦ ?_
      simp only [Function.uncurry, Function.comp_apply, id_eq, smul_eq_mul]
      exact intervalIntegral.integral_congr fun σ _ ↦ by ring
    exact hdiag.intervalIntegrable
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_add hi1 hi2,
    integral_triangle_swap_on hf_cont]
  have hres_int : (∫ σ in x..(l t), ∫ y in x..σ, Q (x, y) * (P (y, σ) * w σ t)) =
      (∫ σ in x..(l t), P (x, σ) * w σ t) - ∫ σ in x..(l t), Q (x, σ) * w σ t := by
    have hcongr : (∫ σ in x..(l t), ∫ y in x..σ, Q (x, y) * (P (y, σ) * w σ t)) =
        ∫ σ in x..(l t), (P (x, σ) - Q (x, σ)) * w σ t := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      have hmul : (∫ y in x..σ, Q (x, y) * (P (y, σ) * w σ t)) =
          (∫ y in x..σ, Q (x, y) * P (y, σ)) * w σ t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hmul, ← observerKernel_resolvent_QP p lam gamma₁ (x, σ)]
    rw [hcongr]
    have hsub_fn : (fun σ ↦ (P (x, σ) - Q (x, σ)) * w σ t) =
        fun σ ↦ P (x, σ) * w σ t - Q (x, σ) * w σ t := funext fun σ ↦ sub_mul _ _ _
    have hiP : IntervalIntegrable (fun σ ↦ P (x, σ) * w σ t) volume x (l t) :=
      ((hP_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
        hw).intervalIntegrable
    rw [hsub_fn, intervalIntegral.integral_sub hiP hi1]
  rw [hres_int, observerBkstInv_apply]
  ring

end ObserverBacksteppingTransforms

/-! ### 2. Spatial `H¹` Norm Equivalence -/

section SpatialH1Equivalence

/-- Boundedness of a `C¹` Volterra integral transform `g(x) = f(x) + ∫_x^L K(x, y) f(y) dy` in the
spatial `H¹(0, L)` norm (`0 ≤ L ≤ l_bar`). -/
theorem volterra_shift_spatialH1NormSq_le {K Kx : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L l_bar M : ℝ}
    (hL0 : 0 ≤ L) (hL_le : L ≤ l_bar)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 L ×ˢ Icc 0 L))
    (hKx_cont : ContinuousOn (Function.uncurry Kx) (Icc 0 L ×ˢ Icc 0 L))
    (hK_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ K z y) (Kx x y) (Icc 0 L) x)
    (hK_le : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |K x y| ≤ M)
    (hKx_le : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |Kx x y| ≤ M)
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    spatialH1NormSq (fun x ↦ f x + ∫ y in x..L, K x y * f y) L ≤
      (6 + 9 * M ^ 2 * (1 + l_bar ^ 2)) * spatialH1NormSq f L := by
  by_cases hL_eq : L = 0
  · subst hL_eq
    simp only [spatialH1NormSq_def, intervalIntegral.integral_same, mul_zero, le_refl]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hK_le 0 ⟨le_rfl, hL0⟩ 0 ⟨le_rfl, hL0⟩)
  have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL_eq)
  have hIcc_eq : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL0
  let g : ℝ → ℝ := fun x ↦ f x + ∫ y in x..L, K x y * f y
  let g' : ℝ → ℝ := fun x ↦ derivWithin f (Icc 0 L) x - K x x * f x + ∫ y in x..L, Kx x y * f y
  have hf_cont : ContinuousOn f (Icc 0 L) := hf.continuousOn
  have hf_int : IntervalIntegrable f volume 0 L := (hIcc_eq ▸ hf_cont).intervalIntegrable
  have hf_sq_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 L :=
    (hIcc_eq ▸ hf_cont.pow 2).intervalIntegrable
  have hJ_nonneg : 0 ≤ ∫ y in (0 : ℝ)..L, f y ^ 2 :=
    intervalIntegral.integral_nonneg hL0 fun _ _ ↦ sq_nonneg _
  have hdf_within : ∀ x ∈ Icc 0 L, HasDerivWithinAt f (derivWithin f (Icc 0 L) x) (Icc 0 L) x :=
    fun x hx ↦ (hf.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hdf_eq : ∀ x ∈ Ioo 0 L, derivWithin f (Icc 0 L) x = deriv f x := fun x hx ↦
    ((hdf_within x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv.symm
  have hdg_within : ∀ x ∈ Icc 0 L, HasDerivWithinAt g (g' x) (Icc 0 L) x := fun x hx ↦ by
    have hvol := intervalIntegral.hasDerivWithinAt_integral_kernel_mul_lower
      hK_cont hKx_cont hK_deriv hf_cont ⟨hL0, le_rfl⟩ hx
    exact ((hdf_within x hx).add hvol).congr_deriv (by dsimp [g']; ring)
  have hdg_eq : ∀ x ∈ Ioo 0 L, deriv g x = g' x := fun x hx ↦
    ((hdg_within x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
  have hL_mem : L ∈ Icc 0 L := ⟨hL0, le_rfl⟩
  have hint_sq_sub : ∀ x ∈ Icc 0 L, (∫ y in x..L, f y ^ 2) ≤ ∫ y in (0 : ℝ)..L, f y ^ 2 := by
    intro x hx
    have hsub1 : uIcc 0 x ⊆ uIcc 0 L := uIcc_subset_uIcc left_mem_uIcc (hIcc_eq ▸ hx)
    have hsub2 : uIcc x L ⊆ uIcc 0 L := hIcc_eq.symm ▸ uIcc_subset_Icc hx hL_mem
    have hnn : 0 ≤ ∫ y in (0 : ℝ)..x, f y ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hf_sq_int.mono_set hsub1) (hf_sq_int.mono_set hsub2)]
  have hg_sq : ∀ x ∈ Icc 0 L, g x ^ 2 ≤
      2 * f x ^ 2 + 2 * M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2 := by
    intro x hx
    have hsub : uIcc x L ⊆ Icc 0 L := uIcc_subset_Icc hx hL_mem
    have hsub_u : uIcc x L ⊆ uIcc 0 L := hIcc_eq.symm ▸ hsub
    have hbound : |∫ y in x..L, K x y * f y| ≤ M * ∫ y in x..L, |f y| := by
      have habs_int : IntervalIntegrable (fun y ↦ M * |f y|) volume x L :=
        (hf_cont.abs.const_mul M).mono hsub |>.intervalIntegrable
      have hle := intervalIntegral.norm_integral_le_of_norm_le hx.2
        (Eventually.of_forall fun y hy ↦ by
          have hy_icc : y ∈ Icc 0 L := hsub (uIoc_subset_uIcc (uIoc_of_le hx.2 ▸ hy))
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hK_le x hx y hy_icc) (abs_nonneg _)) habs_int
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hle
    have hcs := intervalIntegral.sq_integral_le_sub_mul_integral_sq hx.2
      (hf_int.abs.mono_set hsub_u)
      (by simpa only [sq_abs] using hf_sq_int.mono_set hsub_u)
    simp only [sq_abs] at hcs
    have hI_sq : (∫ y in x..L, K x y * f y) ^ 2 ≤ M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2 := by
      calc (∫ y in x..L, K x y * f y) ^ 2
          = |∫ y in x..L, K x y * f y| ^ 2 := (sq_abs _).symm
        _ ≤ (M * ∫ y in x..L, |f y|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbound 2
        _ = M ^ 2 * (∫ y in x..L, |f y|) ^ 2 := by ring
        _ ≤ M ^ 2 * ((L - x) * ∫ y in x..L, f y ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
        _ ≤ M ^ 2 * (l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith [hx.1]) (hint_sq_sub x hx)
                (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _)
                (hL0.trans hL_le))
              (sq_nonneg M)
        _ = M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2 := by ring
    dsimp [g]
    nlinarith [sq_nonneg (f x - ∫ y in x..L, K x y * f y)]
  have hg'_sq : ∀ x ∈ Icc 0 L, g' x ^ 2 ≤
      3 * derivWithin f (Icc 0 L) x ^ 2 + 3 * M ^ 2 * f x ^ 2 +
        3 * M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2 := by
    intro x hx
    have hsub : uIcc x L ⊆ Icc 0 L := uIcc_subset_Icc hx hL_mem
    have hsub_u : uIcc x L ⊆ uIcc 0 L := hIcc_eq.symm ▸ hsub
    have hbound : |∫ y in x..L, Kx x y * f y| ≤ M * ∫ y in x..L, |f y| := by
      have habs_int : IntervalIntegrable (fun y ↦ M * |f y|) volume x L :=
        (hf_cont.abs.const_mul M).mono hsub |>.intervalIntegrable
      have hle := intervalIntegral.norm_integral_le_of_norm_le hx.2
        (Eventually.of_forall fun y hy ↦ by
          have hy_icc : y ∈ Icc 0 L := hsub (uIoc_subset_uIcc (uIoc_of_le hx.2 ▸ hy))
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hKx_le x hx y hy_icc) (abs_nonneg _)) habs_int
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hle
    have hcs := intervalIntegral.sq_integral_le_sub_mul_integral_sq hx.2
      (hf_int.abs.mono_set hsub_u)
      (by simpa only [sq_abs] using hf_sq_int.mono_set hsub_u)
    simp only [sq_abs] at hcs
    have hI_sq : (∫ y in x..L, Kx x y * f y) ^ 2 ≤ M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2 := by
      calc (∫ y in x..L, Kx x y * f y) ^ 2
          = |∫ y in x..L, Kx x y * f y| ^ 2 := (sq_abs _).symm
        _ ≤ (M * ∫ y in x..L, |f y|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbound 2
        _ = M ^ 2 * (∫ y in x..L, |f y|) ^ 2 := by ring
        _ ≤ M ^ 2 * ((L - x) * ∫ y in x..L, f y ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
        _ ≤ M ^ 2 * (l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith [hx.1]) (hint_sq_sub x hx)
                (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _)
                (hL0.trans hL_le))
              (sq_nonneg M)
        _ = M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2 := by ring
    have hKxx_sq : (K x x * f x) ^ 2 ≤ M ^ 2 * f x ^ 2 := by
      calc (K x x * f x) ^ 2 = |K x x| ^ 2 * f x ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ M ^ 2 * f x ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hK_le x hx x hx) 2)
              (sq_nonneg _)
    dsimp [g']
    nlinarith [sq_nonneg (derivWithin f (Icc 0 L) x + K x x * f x),
      sq_nonneg (derivWithin f (Icc 0 L) x - ∫ y in x..L, Kx x y * f y),
      sq_nonneg (K x x * f x + ∫ y in x..L, Kx x y * f y)]
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    fun x hx ↦ (hdg_within x hx).continuousWithinAt
  have hdf_within_cont : ContinuousOn (derivWithin f (Icc 0 L)) (Icc 0 L) :=
    (((show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f (Icc 0 L) from hf)).derivWithin
      (uniqueDiffOn_Icc hL_pos) (le_refl _)).continuousOn
  have hg'_cont : ContinuousOn g' (Icc 0 L) := by
    have hKxx_cont : ContinuousOn (fun x ↦ K x x) (Icc 0 L) :=
      hK_cont.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦ ⟨hx, hx⟩
    have hvol_cont : ContinuousOn (fun x ↦ ∫ y in x..L, Kx x y * f y) (Icc 0 L) := by
      have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
        (K := Kx) (F := fun y _ ↦ f y) (s := fun _ ↦ L) (A := 0) (B := L) (t₁ := 0) (t₂ := L)
        hKx_cont (hf_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
        continuousOn_const fun _ _ ↦ hL_mem
      have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦ ⟨hx, hx⟩
      exact hcomp.congr fun x _ ↦ by simp [Function.uncurry, id_eq, smul_eq_mul]
    exact (hdf_within_cont.sub (hKxx_cont.mul hf_cont)).add hvol_cont
  have hdf_within_sq_int : IntervalIntegrable (fun x ↦ derivWithin f (Icc 0 L) x ^ 2) volume 0 L :=
    (hdf_within_cont.pow 2).intervalIntegrable_of_Icc hL0
  have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp [measure_singleton])
  have haeL : ∀ᵐ x ∂volume, x ≠ L := mem_ae_iff.mpr (by simp [measure_singleton])
  have hdf_sq_eq : (∫ x in (0 : ℝ)..L, deriv f x ^ 2) =
      ∫ x in (0 : ℝ)..L, derivWithin f (Icc 0 L) x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae0, haeL] with x hx0 hxL hx
    rw [uIoc_of_le hL0] at hx
    have hx_ioo : x ∈ Ioo 0 L := ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    rw [hdf_eq x hx_ioo]
  have hdf_cont_sq : IntervalIntegrable (fun x ↦ deriv f x ^ 2) volume 0 L := by
    refine hdf_within_sq_int.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae0, haeL] with x hx0 hxL hx
    rw [uIoc_of_le hL0] at hx
    have hx_ioo : x ∈ Ioo 0 L := ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    rw [hdf_eq x hx_ioo]
  have hlhs_eq : spatialH1NormSq g L = ∫ x in (0 : ℝ)..L, (g x ^ 2 + g' x ^ 2) := by
    rw [spatialH1NormSq_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae0, haeL] with x hx0 hxL hx
    rw [uIoc_of_le hL0] at hx
    have hx_ioo : x ∈ Ioo 0 L := ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    rw [hdg_eq x hx_ioo]
  have hmaj_int : IntervalIntegrable (fun x ↦ (2 + 3 * M ^ 2) * f x ^ 2 +
      3 * derivWithin f (Icc 0 L) x ^ 2 +
      5 * M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2) volume 0 L :=
    ((hf_sq_int.const_mul _).add (hdf_within_sq_int.const_mul _)).add intervalIntegrable_const
  have hlhs_int : IntervalIntegrable (fun x ↦ g x ^ 2 + g' x ^ 2) volume 0 L :=
    (hIcc_eq ▸ (hg_cont.pow 2).add (hg'_cont.pow 2)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hL0 hlhs_int hmaj_int fun x hx ↦ by
    linarith [hg_sq x hx, hg'_sq x hx]
  have heval_rhs : (∫ x in (0 : ℝ)..L, ((2 + 3 * M ^ 2) * f x ^ 2 +
      3 * derivWithin f (Icc 0 L) x ^ 2 + 5 * M ^ 2 * l_bar * ∫ y in (0 : ℝ)..L, f y ^ 2)) =
      (2 + 3 * M ^ 2 + 5 * M ^ 2 * l_bar * L) * (∫ x in (0 : ℝ)..L, f x ^ 2) +
        3 * ∫ x in (0 : ℝ)..L, deriv f x ^ 2 := by
    rw [intervalIntegral.integral_add ((hf_sq_int.const_mul _).add (hdf_within_sq_int.const_mul _))
        intervalIntegrable_const,
      intervalIntegral.integral_add (hf_sq_int.const_mul _) (hdf_within_sq_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hdf_sq_eq]
    ring
  rw [hlhs_eq]
  have hcoeff1 : 2 + 3 * M ^ 2 + 5 * M ^ 2 * l_bar * L ≤ 6 + 9 * M ^ 2 * (1 + l_bar ^ 2) := by
    have hML : M ^ 2 * l_bar * L ≤ M ^ 2 * l_bar ^ 2 :=
      (mul_le_mul_of_nonneg_left hL_le (mul_nonneg (sq_nonneg M) (hL0.trans hL_le))).trans_eq
        (by ring)
    nlinarith [sq_nonneg M, sq_nonneg l_bar]
  have hcoeff2 : (3 : ℝ) ≤ 6 + 9 * M ^ 2 * (1 + l_bar ^ 2) := by
    nlinarith [sq_nonneg M, sq_nonneg l_bar]
  have hd_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, deriv f x ^ 2 :=
    intervalIntegral.integral_nonneg hL0 fun _ _ ↦ sq_nonneg _
  have hsplit_h1 : spatialH1NormSq f L =
      (∫ x in (0 : ℝ)..L, f x ^ 2) + ∫ x in (0 : ℝ)..L, deriv f x ^ 2 := by
    rw [spatialH1NormSq_def]
    exact intervalIntegral.integral_add hf_sq_int hdf_cont_sq
  rw [hsplit_h1]
  nlinarith

/-- `C¹` regularity of a Volterra shift `f(x) + ∫_x^L K(x, y) f(y) dy` on `[0, L]` (`0 ≤ L`). -/
theorem contDiffOn_volterra_shift_Icc {K Kx : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 L ×ˢ Icc 0 L))
    (hKx_cont : ContinuousOn (Function.uncurry Kx) (Icc 0 L ×ˢ Icc 0 L))
    (hK_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ K z y) (Kx x y) (Icc 0 L) x)
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    ContDiffOn ℝ 1 (fun x ↦ f x + ∫ y in x..L, K x y * f y) (Icc 0 L) := by
  by_cases hL_eq : L = 0
  · subst hL_eq
    have hsub : Icc (0 : ℝ) 0 = {0} := Icc_self 0
    rw [hsub]
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact contDiffWithinAt_singleton
  · have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL_eq)
    have hL_mem : L ∈ Icc 0 L := ⟨hL0, le_rfl⟩
    have hf_cont : ContinuousOn f (Icc 0 L) := hf.continuousOn
    let I : ℝ → ℝ := fun x ↦ ∫ y in x..L, K x y * f y
    let Ix : ℝ → ℝ := fun x ↦ -K x x * f x + ∫ y in x..L, Kx x y * f y
    have hI_deriv : ∀ x ∈ Icc 0 L, HasDerivWithinAt I (Ix x) (Icc 0 L) x :=
      fun x hx ↦ intervalIntegral.hasDerivWithinAt_integral_kernel_mul_lower
        hK_cont hKx_cont hK_deriv hf_cont hL_mem hx
    have hIx_cont : ContinuousOn Ix (Icc 0 L) := by
      have hdiag : ContinuousOn (fun x ↦ -K x x * f x) (Icc 0 L) :=
        ((hK_cont.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦ ⟨hx, hx⟩).neg).mul
          hf_cont
      have hvol : ContinuousOn (fun x ↦ ∫ y in x..L, Kx x y * f y) (Icc 0 L) := by
        have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
          (K := Kx) (F := fun y _ ↦ f y) (s := fun _ ↦ L) (A := 0) (B := L) (t₁ := 0) (t₂ := L)
          hKx_cont (hf_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
          continuousOn_const fun _ _ ↦ hL_mem
        have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦ ⟨hx, hx⟩
        exact hcomp.congr fun x _ ↦ by simp [Function.uncurry, id_eq, smul_eq_mul]
      exact hdiag.add hvol
    have hI_cd : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) I (Icc 0 L) := by
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hL_pos)]
      refine ⟨fun x hx ↦ (hI_deriv x hx).differentiableWithinAt,
        fun h ↦ absurd h (by decide),
        contDiffOn_zero.mpr (hIx_cont.congr fun x hx ↦
          (hI_deriv x hx).derivWithin (uniqueDiffOn_Icc hL_pos x hx))⟩
    exact hf.add hI_cd

/-- Two-sided spatial `H¹` norm equivalence between `u_tilde(·, t)` and `w_tilde(·, t)`
on `[0, l t]` for `0 ≤ l t ≤ l_bar`. -/
theorem observer_spatialH1NormSq_equiv (p : AxonParams) (lam gamma₁ l_bar : ℝ) :
    ∃ C_fwd C_inv : ℝ, 0 < C_fwd ∧ 0 < C_inv ∧
      ∀ {l : ℝ → ℝ} {u_tilde : ℝ → ℝ → ℝ} {t : ℝ},
        0 ≤ l t → l t ≤ l_bar →
        ContDiffOn ℝ 1 (fun x ↦ u_tilde x t) (Icc 0 (l t)) →
        spatialH1NormSq (fun x ↦ observerBkstFwd p lam gamma₁ l u_tilde x t) (l t) ≤
          C_fwd * spatialH1NormSq (fun x ↦ u_tilde x t) (l t) ∧
        spatialH1NormSq (fun x ↦ u_tilde x t) (l t) ≤
          C_inv * spatialH1NormSq (fun x ↦ observerBkstFwd p lam gamma₁ l u_tilde x t) (l t) := by
  obtain ⟨M, hM, hbox⟩ := observerKernel_box_bounds p lam gamma₁ l_bar
  set C : ℝ := 6 + 9 * M ^ 2 * (1 + l_bar ^ 2)
  refine ⟨C, C, by positivity, by positivity, ?_⟩
  intro l u_tilde t hl0 hl_le hu
  set L : ℝ := l t
  by_cases hL_eq : L = 0
  · simp [L, hL_eq]
  have hL_pos : 0 < L := lt_of_le_of_ne hl0 (Ne.symm hL_eq)
  have hsub : Icc 0 L ×ˢ Icc 0 L ⊆ Icc 0 l_bar ×ˢ Icc 0 l_bar :=
    prod_mono (Icc_subset_Icc_right hl_le) (Icc_subset_Icc_right hl_le)
  have hP2 := contDiff_observerKernelP p lam gamma₁
  have hQ2 := contDiff_observerKernelQ p lam gamma₁
  have hP1 : ContDiff ℝ 1 (observerKernelP p lam gamma₁) := hP2.of_le (by norm_num)
  have hQ1 : ContDiff ℝ 1 (observerKernelQ p lam gamma₁) := hQ2.of_le (by norm_num)
  have hPx1 : ContDiff ℝ 1 (partialFst (observerKernelP p lam gamma₁)) :=
    contDiffOn_univ.mp (hP2.contDiffOn.partialFst isOpen_univ)
  have hQx1 : ContDiff ℝ 1 (partialFst (observerKernelQ p lam gamma₁)) :=
    contDiffOn_univ.mp (hQ2.contDiffOn.partialFst isOpen_univ)
  have hQ_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ -observerKernelQ p lam gamma₁ (z, y))
        (-partialFst (observerKernelQ p lam gamma₁) (x, y)) (Icc 0 L) x :=
    fun x _ y _ ↦
      ((hQ1.differentiable one_ne_zero (x, y)).hasFDerivAt.hasDerivAt_fst.neg.congr_deriv
        (by rw [(hQ1.differentiable one_ne_zero
          (x, y)).hasFDerivAt.partialFst_eq])).hasDerivWithinAt
  have hP_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ observerKernelP p lam gamma₁ (z, y))
        (partialFst (observerKernelP p lam gamma₁) (x, y)) (Icc 0 L) x :=
    fun x _ y _ ↦
      ((hP1.differentiable one_ne_zero (x, y)).hasFDerivAt.hasDerivAt_fst.congr_deriv
        (by rw [(hP1.differentiable one_ne_zero
          (x, y)).hasFDerivAt.partialFst_eq])).hasDerivWithinAt
  have hfwd_eq : (fun x ↦ observerBkstFwd p lam gamma₁ l u_tilde x t) =
      fun x ↦ u_tilde x t + ∫ y in x..L, (-observerKernelQ p lam gamma₁ (x, y)) * u_tilde y t := by
    ext x
    rw [observerBkstFwd_apply]
    simp_rw [neg_mul, intervalIntegral.integral_neg]
    ring
  have hfwd : spatialH1NormSq (fun x ↦ observerBkstFwd p lam gamma₁ l u_tilde x t) L ≤
      C * spatialH1NormSq (fun x ↦ u_tilde x t) L := by
    rw [hfwd_eq]
    exact volterra_shift_spatialH1NormSq_le hl0 hl_le
      hQ1.continuous.continuousOn.neg
      (hQx1.continuous.continuousOn.neg.congr fun q _ ↦ rfl)
      hQ_deriv
      (fun x hx y hy ↦ by rw [abs_neg]; exact (hbox (x, y) (hsub ⟨hx, hy⟩)).2.2.2.1)
      (fun x hx y hy ↦ by rw [abs_neg]; exact (hbox (x, y) (hsub ⟨hx, hy⟩)).2.2.2.2.1)
      hu
  refine ⟨hfwd, ?_⟩
  set w_tilde := observerBkstFwd p lam gamma₁ l u_tilde
  have hw_cd : ContDiffOn ℝ 1 (fun x ↦ w_tilde x t) (Icc 0 L) := by
    rw [hfwd_eq]
    exact contDiffOn_volterra_shift_Icc hl0
      hQ1.continuous.continuousOn.neg
      (hQx1.continuous.continuousOn.neg.congr fun q _ ↦ rfl)
      hQ_deriv hu
  have hinv_cd : ContDiffOn ℝ 1 (fun x ↦ observerBkstInv p lam gamma₁ l w_tilde x t) (Icc 0 L) := by
    have heq_inv : (fun x ↦ observerBkstInv p lam gamma₁ l w_tilde x t) =
        fun x ↦ w_tilde x t + ∫ y in x..L, observerKernelP p lam gamma₁ (x, y) * w_tilde y t := by
      ext x; rw [observerBkstInv_apply]
    rw [heq_inv]
    exact contDiffOn_volterra_shift_Icc hl0
      hP1.continuous.continuousOn
      (hPx1.continuous.continuousOn.congr fun q _ ↦ rfl)
      hP_deriv hw_cd
  have hinv : spatialH1NormSq (fun x ↦ observerBkstInv p lam gamma₁ l w_tilde x t) L ≤
      C * spatialH1NormSq (fun x ↦ w_tilde x t) L := by
    have heq_inv : (fun x ↦ observerBkstInv p lam gamma₁ l w_tilde x t) =
        fun x ↦ w_tilde x t + ∫ y in x..L, observerKernelP p lam gamma₁ (x, y) * w_tilde y t := by
      ext x; rw [observerBkstInv_apply]
    rw [heq_inv]
    exact volterra_shift_spatialH1NormSq_le hl0 hl_le
      hP1.continuous.continuousOn
      (hPx1.continuous.continuousOn.congr fun q _ ↦ rfl)
      hP_deriv
      (fun x hx y hy ↦ (hbox (x, y) (hsub ⟨hx, hy⟩)).1)
      (fun x hx y hy ↦ (hbox (x, y) (hsub ⟨hx, hy⟩)).2.1)
      hw_cd
  have hcongr : spatialH1NormSq (fun x ↦ observerBkstInv p lam gamma₁ l w_tilde x t) L =
      spatialH1NormSq (fun x ↦ u_tilde x t) L := by
    rw [spatialH1NormSq_def, spatialH1NormSq_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp [measure_singleton])
    have haeL : ∀ᵐ x ∂volume, x ≠ L := mem_ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hae0, haeL] with x hx0 hxL hx
    have hx_ioo : x ∈ Ioo 0 L := by
      rw [uIoc_of_le hl0] at hx
      exact ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    have hx_icc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx_ioo
    have hu_eq : ∀ y ∈ Icc 0 L, observerBkstInv p lam gamma₁ l w_tilde y t = u_tilde y t :=
      fun y hy ↦ observerBkstInv_observerBkstFwd p lam gamma₁
        (hu.continuousOn.mono (uIcc_subset_Icc hy ⟨hl0, le_rfl⟩))
    have hd_eq : deriv (fun y ↦ observerBkstInv p lam gamma₁ l w_tilde y t) x =
        deriv (fun y ↦ u_tilde y t) x := by
      have hnhd : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx_ioo.1 hx_ioo.2
      exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem hnhd hu_eq)
    rw [hu_eq x hx_icc, hd_eq]
  rwa [hcongr] at hinv

/-- Space-time moving-domain rectangle neighborhood inside `U ∩ halfPlanePos` around `[0, l t₀]`
when `0 ≤ t₀` and `0 ≤ l t₀`. -/
theorem exists_moving_rect_Ici {U : Set (ℝ × ℝ)} {l : ℝ → ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (hlU : movingDomain l ⊆ U)
    (hl_cont : ContinuousOn l (Set.Ici 0)) (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ l t₀) :
    ∃ A B t₁ t₂ : ℝ, A < 0 ∧ l t₀ < B ∧ t₁ < t₂ ∧ t₀ ∈ Icc t₁ t₂ ∧
      Icc t₁ t₂ ⊆ Set.Ici 0 ∧ Icc t₁ t₂ ∈ 𝓝[Set.Ici 0] t₀ ∧
      Icc A B ×ˢ Icc t₁ t₂ ⊆ U ∩ halfPlanePos ∧ MapsTo l (Icc t₁ t₂) (Icc A B) := by
  have hs_cpt : IsCompact (Icc (0 : ℝ) (l t₀) ×ˢ ({t₀} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  have hs_sub : Icc (0 : ℝ) (l t₀) ×ˢ ({t₀} : Set ℝ) ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    simp only [mem_singleton_iff] at ht
    subst ht
    exact hlU ⟨ht₀, hx⟩
  obtain ⟨r, hr, hthick⟩ := hs_cpt.exists_thickening_subset_open hU hs_sub
  set A : ℝ := -(r / 2)
  set B : ℝ := l t₀ + r / 2
  have hA : A < 0 := by dsimp [A]; linarith
  have hB : l t₀ < B := by dsimp [B]; linarith
  obtain ⟨δ, hδ, hlδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hl_cont t₀ ht₀) (r / 4) (by linarith)
  set η : ℝ := min (r / 2) (δ / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hrect_sub : ∀ {t₁ t₂ : ℝ}, Icc t₁ t₂ ⊆ Set.Ici 0 →
      (∀ t ∈ Icc t₁ t₂, |t - t₀| ≤ r / 2) → Icc A B ×ˢ Icc t₁ t₂ ⊆ U ∩ halfPlanePos := by
    intro t₁ t₂ ht_nonneg ht_close ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨hthick (Metric.mem_thickening_iff.mpr ?_), trivial, ht_nonneg ht⟩
    let x₀ : ℝ := max 0 (min x (l t₀))
    have hx₀_mem : x₀ ∈ Icc 0 (l t₀) :=
      ⟨le_max_left _ _, max_le hl0 (min_le_right _ _)⟩
    refine ⟨(x₀, t₀), ⟨hx₀_mem, mem_singleton t₀⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx_dist : |x - x₀| ≤ r / 2 := by
      rw [abs_le]
      rcases le_total x 0 with hx0 | hx0
      · have hx₀_eq : x₀ = 0 := max_eq_left (min_le_of_left_le hx0)
        rw [hx₀_eq, sub_zero]
        dsimp [A] at hx
        exact ⟨by linarith [hx.1], by linarith⟩
      · rcases le_total x (l t₀) with hxl | hxl
        · have hx₀_eq : x₀ = x := by
            dsimp [x₀]
            rw [min_eq_left hxl, max_eq_right hx0]
          rw [hx₀_eq, sub_self]
          exact ⟨by linarith, by linarith⟩
        · have hx₀_eq : x₀ = l t₀ := by
            dsimp [x₀]
            rw [min_eq_right hxl, max_eq_right hl0]
          rw [hx₀_eq]
          dsimp [B] at hx
          exact ⟨by linarith, by linarith [hx.2]⟩
    exact (max_le hx_dist (ht_close t ht)).trans_lt (by linarith)
  have hl_maps : ∀ {t₁ t₂ : ℝ}, Icc t₁ t₂ ⊆ Set.Ici 0 →
      (∀ t ∈ Icc t₁ t₂, |t - t₀| < δ) → MapsTo l (Icc t₁ t₂) (Icc A B) := by
    intro t₁ t₂ ht_nonneg ht_close t ht
    have hlt := hlδ (ht_nonneg ht) (Real.dist_eq t t₀ ▸ ht_close t ht)
    rw [Real.dist_eq, abs_lt] at hlt
    dsimp [A, B]
    exact ⟨by linarith [hl0, hlt.1], by linarith [hlt.2]⟩
  by_cases ht₀_zero : t₀ = 0
  · subst ht₀_zero
    refine ⟨A, B, 0, η, hA, hB, hη, ⟨le_rfl, hη.le⟩, fun _ ht ↦ ht.1, ?_, ?_, ?_⟩
    · rw [Metric.mem_nhdsWithin_iff]
      refine ⟨η, hη, fun t ⟨hdist, ht_nonneg⟩ ↦ ⟨ht_nonneg, ?_⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht_nonneg] at hdist
      exact hdist.le
    · refine hrect_sub (fun _ ht ↦ ht.1) fun t ht ↦ ?_
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans (min_le_left _ _)
    · refine hl_maps (fun _ ht ↦ ht.1) fun t ht ↦ ?_
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm ht₀_zero)
    set η' : ℝ := min η (t₀ / 2)
    have hη' : 0 < η' := lt_min hη (half_pos ht₀_pos)
    have ht_sub : Icc (t₀ - η') (t₀ + η') ⊆ Set.Ici 0 := fun t ht ↦ by
      change 0 ≤ t
      linarith [ht.1, min_le_right η (t₀ / 2)]
    have ht_close : ∀ t ∈ Icc (t₀ - η') (t₀ + η'), |t - t₀| ≤ η' := fun t ht ↦
      abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨A, B, t₀ - η', t₀ + η', hA, hB, by linarith, ⟨by linarith, by linarith⟩,
      ht_sub, ?_, ?_, ?_⟩
    · rw [Metric.mem_nhdsWithin_iff]
      refine ⟨η', hη', fun t ⟨hdist, _⟩ ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hdist
      exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
    · refine hrect_sub ht_sub fun t ht ↦
        (ht_close t ht).trans ((min_le_left _ _).trans (min_le_left _ _))
    · refine hl_maps ht_sub fun t ht ↦
        (ht_close t ht).trans_lt ((min_le_left _ _).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hδ)))

/-- Moving-domain regularity for `dotProduct (φ (x - l t)) (X t)` when `X` is `C¹` on an open
subset `V_t ∩ [0, ∞)` covering all times `{t ≥ 0 | 0 ≤ l t}`. -/
theorem isMovingDomainReg_dotProduct_shift_open {φ : ℝ → Fin 2 → ℝ} {X : ℝ → Fin 2 → ℝ}
    {l : ℝ → ℝ} {V_t : Set ℝ} (hV_t : IsOpen V_t) (hl_V : ∀ t ≥ 0, 0 ≤ l t → t ∈ V_t)
    (hφ : ContDiff ℝ 2 φ) (hl : ContDiffOn ℝ 1 l (Set.Ici 0))
    (hX : ContDiffOn ℝ 1 X (V_t ∩ Set.Ici 0)) :
    IsMovingDomainReg (fun x t ↦ dotProduct (φ (x - l t)) (X t)) l := by
  refine ⟨Set.univ ×ˢ V_t, isOpen_univ.prod hV_t, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨ht, hx0, hxl⟩
    exact ⟨trivial, hl_V t ht (hx0.trans hxl)⟩
  · have harg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - l p.2)
        ((Set.univ ×ˢ V_t) ∩ halfPlanePos) :=
      contDiffOn_fst.sub (hl.comp contDiffOn_snd fun _ hp ↦ hp.2.2)
    have hφc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ φ (p.1 - l p.2))
        ((Set.univ ×ˢ V_t) ∩ halfPlanePos) :=
      (hφ.of_le (by norm_num)).comp_contDiffOn harg
    have hXc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ X p.2) ((Set.univ ×ˢ V_t) ∩ halfPlanePos) :=
      hX.comp contDiffOn_snd fun _ hp ↦ ⟨hp.1.2, hp.2.2⟩
    have heq : Function.uncurry (fun x t ↦ dotProduct (φ (x - l t)) (X t)) =
        fun p ↦ ∑ i : Fin 2, φ (p.1 - l p.2) i * X p.2 i := by
      ext p; simp [dotProduct]; rfl
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦
      ((contDiffOn_pi.mp hφc i).mul (contDiffOn_pi.mp hXc i))
  · have hφd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
    have harg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - l p.2)
        ((Set.univ ×ˢ V_t) ∩ halfPlanePos) :=
      contDiffOn_fst.sub (hl.comp contDiffOn_snd fun _ hp ↦ hp.2.2)
    have hdφc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv φ (p.1 - l p.2))
        ((Set.univ ×ˢ V_t) ∩ halfPlanePos) := hφd.comp_contDiffOn harg
    have hXc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ X p.2) ((Set.univ ×ˢ V_t) ∩ halfPlanePos) :=
      hX.comp contDiffOn_snd fun _ hp ↦ ⟨hp.1.2, hp.2.2⟩
    have heq : partialFst (Function.uncurry fun x t ↦ dotProduct (φ (x - l t)) (X t)) =
        fun p ↦ ∑ i : Fin 2, deriv φ (p.1 - l p.2) i * X p.2 i := by
      ext ⟨x, t⟩
      have hderiv : HasDerivAt (fun y ↦ dotProduct (φ (y - l t)) (X t))
          (∑ i : Fin 2, deriv φ (x - l t) i * X t i) x := by
        have h1 : HasDerivAt (fun y ↦ φ (y - l t)) (deriv φ (x - l t)) x := by
          have hs : HasDerivAt (fun y : ℝ ↦ y - l t) 1 x := (hasDerivAt_id x).sub_const (l t)
          have hf : HasDerivAt φ (deriv φ (x - l t)) (x - l t) :=
            (hφ.differentiable (by norm_num) (x - l t)).hasDerivAt
          simpa [Function.comp_def] using hf.scomp x hs
        have hc : ∀ i : Fin 2, HasDerivAt (fun y ↦ φ (y - l t) i) (deriv φ (x - l t) i) x :=
          fun i ↦ by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
                i).hasFDerivAt.comp_hasDerivAt x h1
        simpa [dotProduct, Fin.sum_univ_two] using
          ((hc 0).mul_const (X t 0)).fun_add ((hc 1).mul_const (X t 1))
      exact hderiv.deriv
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦
      ((contDiffOn_pi.mp hdφc i).mul (contDiffOn_pi.mp hXc i))

end SpatialH1Equivalence

end Papers.arxiv_2203_16733

end
