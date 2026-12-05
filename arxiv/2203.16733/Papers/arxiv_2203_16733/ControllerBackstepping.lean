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

public import Papers.arxiv_2203_16733.ControllerResolvent
public import Papers.arxiv_2203_16733.ObserverBackstepping

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Observer-Based Controller Backstepping Transformations and Target PDE-ODE System

This module formalizes the direct and inverse observer-based controller backstepping
transformations (`\eqref{bkst}` and `\eqref{bkst-back}`), their mutual invertibility on
`[0, l(t)]`, the derivation of the closed-loop observer target system
`\eqref{eqn:targetwhat-t}`–`\eqref{eqn:whbound2}` from `IsObserverSol`, and the two-sided spatial
`H¹` + Euclidean `|X_hat|²` norm equivalence for `arXiv:2203.16733` ("Neuron Growth
Output-Feedback Control by PDE Backstepping" by Cenk Demir, Shumon Koga, and Miroslav Krstic).

All results are proved under standard Lean axioms.

## Main declarations

* `controllerBkstFwd`, `controllerBkstFwd_def`, `controllerBkstFwd_apply`: direct controller
  backstepping transformation `\hat{w}(x, t)` (`\eqref{bkst}`) using `controllerKernelKCorrected`
  and `controllerPhiCorrected`.
* `controllerBkstInv`, `controllerBkstInv_def`, `controllerBkstInv_apply`: inverse controller
  backstepping transformation (`\eqref{bkst-back}`) using `controllerKernelQ` and
  `controllerVarphi`.
* `controllerBkstInv_controllerBkstFwd`, `controllerBkstFwd_controllerBkstInv`: mutual
  invertibility of `controllerBkstFwd` and `controllerBkstInv` on `uIcc x (l t)`.
* `isControllerTargetSol_of_isObserverSol`: derivation of `IsControllerTargetSol` under the
  sign-corrected controller kernels (`controllerKernelKCorrected`, `controllerPhiCorrected`).
* `controller_spatialH1NormSq_equiv`: two-sided spatial `H¹` + Euclidean `|X_hat|²` norm
  equivalence between `(u_hat, X_hat)` and `(w_hat, X_hat)` on `[0, l t]` for `0 ≤ l t ≤ l_bar`.

## Source correspondence

* `BIB_CDC21.tex` (Section 4, Subsections 4.1–4.2):
  –.

## Source discrepancy notes

* With `-\frac{1}{D} B H^\top` in the bottom-right block (`controllerPhiCorrected`,
  `controllerKernelKCorrected`), `w_hat` satisfies `IsControllerTargetSol`
  (`isControllerTargetSol_of_isObserverSol`).
-/

public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

/-! ### 1. Direct and Inverse Controller Backstepping Transformations -/

section ControllerBacksteppingTransforms

/-- Direct observer-based controller backstepping transformation
`\hat{w}(x, t) = \hat{u}(x, t) - \int_x^{l(t)} k(x, y) \hat{u}(y, t) dy -`
`\phi(x - l(t))^\top \hat{X}(t)` (`\eqref{bkst}`) using the sign-corrected controller kernels. -/
@[expose] noncomputable def controllerBkstFwd (p : AxonParams) (k₁ k₂ : ℝ)
    (l : ℝ → ℝ) (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  u_hat x t - (∫ y in x..(l t), controllerKernelKCorrected p k₁ k₂ x y * u_hat y t) -
    dotProduct (controllerPhiCorrected p k₁ k₂ (x - l t)) (X_hat t)

/-- Inverse observer-based controller backstepping transformation
`\hat{u}(x, t) = \hat{w}(x, t) + \int_x^{l(t)} q(x, y) \hat{w}(y, t) dy +`
`\varphi(x - l(t))^\top \hat{X}(t)` (`\eqref{bkst-back}`). -/
@[expose] noncomputable def controllerBkstInv (p : AxonParams) (k₁ k₂ : ℝ)
    (l : ℝ → ℝ) (w_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  w_hat x t + (∫ y in x..(l t), controllerKernelQ p k₁ k₂ x y * w_hat y t) +
    dotProduct (controllerVarphi p k₁ k₂ (x - l t)) (X_hat t)

theorem controllerBkstFwd_def (p : AxonParams) (k₁ k₂ : ℝ)
    (l : ℝ → ℝ) (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (x t : ℝ) :
    controllerBkstFwd p k₁ k₂ l u_hat X_hat x t =
      u_hat x t - (∫ y in x..(l t), controllerKernelKCorrected p k₁ k₂ x y * u_hat y t) -
        dotProduct (controllerPhiCorrected p k₁ k₂ (x - l t)) (X_hat t) := rfl

@[simp, grind =]
theorem controllerBkstFwd_apply (p : AxonParams) (k₁ k₂ : ℝ)
    (l : ℝ → ℝ) (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (x t : ℝ) :
    controllerBkstFwd p k₁ k₂ l u_hat X_hat x t =
      u_hat x t - (∫ y in x..(l t), controllerKernelKCorrected p k₁ k₂ x y * u_hat y t) -
        dotProduct (controllerPhiCorrected p k₁ k₂ (x - l t)) (X_hat t) := rfl

theorem controllerBkstInv_def (p : AxonParams) (k₁ k₂ : ℝ)
    (l : ℝ → ℝ) (w_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (x t : ℝ) :
    controllerBkstInv p k₁ k₂ l w_hat X_hat x t =
      w_hat x t + (∫ y in x..(l t), controllerKernelQ p k₁ k₂ x y * w_hat y t) +
        dotProduct (controllerVarphi p k₁ k₂ (x - l t)) (X_hat t) := rfl

@[simp, grind =]
theorem controllerBkstInv_apply (p : AxonParams) (k₁ k₂ : ℝ)
    (l : ℝ → ℝ) (w_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ) (x t : ℝ) :
    controllerBkstInv p k₁ k₂ l w_hat X_hat x t =
      w_hat x t + (∫ y in x..(l t), controllerKernelQ p k₁ k₂ x y * w_hat y t) +
        dotProduct (controllerVarphi p k₁ k₂ (x - l t)) (X_hat t) := rfl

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

private lemma intervalIntegrable_volterra_inner {A B : ℝ} (hAB : A ≤ B) {K u : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc A B ×ˢ Icc A B))
    (hu : ContinuousOn (Function.uncurry u) (Icc A B ×ˢ Icc A B)) (b : ℝ) (hb : b ∈ Icc A B) :
    IntervalIntegrable (fun y ↦ ∫ σ in y..b, K y σ * u σ y) volume A B := by
  have hcont' := intervalIntegral.continuousOn_volterra_kernel_prod (E := ℝ)
    (K := K) (F := u) (s := fun _ ↦ b) (A := A) (B := B) (t₁ := A) (t₂ := B)
    hK hu continuousOn_const fun _ _ ↦ hb
  have hdiag : ContinuousOn (fun y ↦ ∫ σ in y..b, K y σ * u σ y) (uIcc A B) := by
    rw [uIcc_of_le hAB]
    have hcomp := hcont'.comp (continuousOn_id.prodMk continuousOn_id) fun y hy ↦ ⟨hy, hy⟩
    refine hcomp.congr fun y _ ↦ ?_
    simp [Function.uncurry]
  exact hdiag.intervalIntegrable

private lemma integral_controllerKernelQ_dotProduct_phi (p : AxonParams) (k₁ k₂ x L : ℝ)
    (X_hat : Fin 2 → ℝ) :
    (∫ y in x..L, controllerKernelQ p k₁ k₂ x y *
      dotProduct (controllerPhiCorrected p k₁ k₂ (y - L)) X_hat) =
      dotProduct (controllerVarphi p k₁ k₂ (x - L) - controllerPhiCorrected p k₁ k₂ (x - L))
        X_hat := by
  let q₁D : ℝ → ℝ := volterraResolvent1D (fun ζ ↦ controllerKernelKCorrected p k₁ k₂ ζ 0)
  have hq_cont : Continuous (Function.uncurry (controllerKernelQ p k₁ k₂)) :=
    (contDiff_controllerKernelQ p k₁ k₂).continuous
  have hφ_cont : Continuous (controllerPhiCorrected p k₁ k₂) :=
    (contDiff_controllerPhiCorrected p k₁ k₂).continuous
  have hcomp : ∀ i : Fin 2,
      (∫ y in x..L, controllerKernelQ p k₁ k₂ x y * controllerPhiCorrected p k₁ k₂ (y - L) i) =
        controllerVarphi p k₁ k₂ (x - L) i - controllerPhiCorrected p k₁ k₂ (x - L) i := by
    intro i
    have hsub := intervalIntegral.integral_comp_sub_right (a := x) (b := L)
      (fun η ↦ q₁D ((x - L) - η) * controllerPhiCorrected p k₁ k₂ η i) L
    have hcongr : (∫ y in x..L, controllerKernelQ p k₁ k₂ x y *
        controllerPhiCorrected p k₁ k₂ (y - L) i) =
        ∫ y in x..L, q₁D ((x - L) - (y - L)) * controllerPhiCorrected p k₁ k₂ (y - L) i := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [controllerKernelQ_apply]
      dsimp only [q₁D]
      ring_nf
    rw [hcongr, hsub, sub_self, controllerVarphi_apply]
    ring
  have hi : ∀ i : Fin 2, IntervalIntegrable
      (fun y ↦ (controllerKernelQ p k₁ k₂ x y * controllerPhiCorrected p k₁ k₂ (y - L) i) *
        X_hat i) volume x L := fun i ↦ by
    have hq_y : Continuous fun y ↦ controllerKernelQ p k₁ k₂ x y :=
      hq_cont.comp (continuous_const.prodMk continuous_id : Continuous fun y : ℝ ↦ (x, y))
    have hφ_y : Continuous fun y ↦ controllerPhiCorrected p k₁ k₂ (y - L) i :=
      (continuous_apply i).comp
        (hφ_cont.comp (continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - L))
    exact ((hq_y.mul hφ_y).mul continuous_const).intervalIntegrable x L
  have hcongr : (∫ y in x..L, controllerKernelQ p k₁ k₂ x y *
      dotProduct (controllerPhiCorrected p k₁ k₂ (y - L)) X_hat) =
      ∫ y in x..L,
        ((controllerKernelQ p k₁ k₂ x y * controllerPhiCorrected p k₁ k₂ (y - L) 0) * X_hat 0 +
          (controllerKernelQ p k₁ k₂ x y *
            controllerPhiCorrected p k₁ k₂ (y - L) 1) * X_hat 1) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [dotProduct, Fin.sum_univ_two]
    ring
  rw [hcongr, intervalIntegral.integral_add (hi 0) (hi 1),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hcomp 0, hcomp 1]
  simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two]

private lemma integral_controllerKernelKCorrected_dotProduct_varphi (p : AxonParams) (k₁ k₂ x L : ℝ)
    (X_hat : Fin 2 → ℝ) :
    (∫ y in x..L, controllerKernelKCorrected p k₁ k₂ x y *
      dotProduct (controllerVarphi p k₁ k₂ (y - L)) X_hat) =
      dotProduct (controllerVarphi p k₁ k₂ (x - L) - controllerPhiCorrected p k₁ k₂ (x - L))
        X_hat := by
  have hk_cont : Continuous (Function.uncurry (controllerKernelKCorrected p k₁ k₂)) :=
    (contDiff_controllerKernelKCorrected p k₁ k₂).continuous
  have hψ_cont : Continuous (controllerVarphi p k₁ k₂) :=
    (contDiff_controllerVarphi p k₁ k₂).continuous
  have hcomp : ∀ i : Fin 2,
      (∫ y in x..L, controllerKernelKCorrected p k₁ k₂ x y * controllerVarphi p k₁ k₂ (y - L) i) =
        controllerVarphi p k₁ k₂ (x - L) i - controllerPhiCorrected p k₁ k₂ (x - L) i := by
    intro i
    have hsub := intervalIntegral.integral_comp_sub_right (a := x) (b := L)
      (fun η ↦ controllerKernelKCorrected p k₁ k₂ (x - L) η * controllerVarphi p k₁ k₂ η i) L
    have hcongr : (∫ y in x..L, controllerKernelKCorrected p k₁ k₂ x y *
        controllerVarphi p k₁ k₂ (y - L) i) =
        ∫ y in x..L, controllerKernelKCorrected p k₁ k₂ (x - L) (y - L) *
          controllerVarphi p k₁ k₂ (y - L) i := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [controllerKernelKCorrected_apply]
      ring_nf
    rw [hcongr, hsub, sub_self]
    have hres := congrFun (controllerVarphi_resolvent p k₁ k₂ (x - L)) i
    simpa [Pi.sub_apply] using hres.symm
  have hi : ∀ i : Fin 2, IntervalIntegrable
      (fun y ↦ (controllerKernelKCorrected p k₁ k₂ x y * controllerVarphi p k₁ k₂ (y - L) i) *
        X_hat i) volume x L := fun i ↦ by
    have hk_y : Continuous fun y ↦ Function.uncurry (controllerKernelKCorrected p k₁ k₂) (x, y) :=
      hk_cont.comp (continuous_const.prodMk continuous_id)
    have hψ_y : Continuous fun y ↦ controllerVarphi p k₁ k₂ (y - L) i :=
      (continuous_apply i).comp
        (hψ_cont.comp (continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - L))
    exact ((hk_y.mul hψ_y).mul continuous_const).intervalIntegrable x L
  have hcongr : (∫ y in x..L, controllerKernelKCorrected p k₁ k₂ x y *
      dotProduct (controllerVarphi p k₁ k₂ (y - L)) X_hat) =
      ∫ y in x..L,
        ((controllerKernelKCorrected p k₁ k₂ x y * controllerVarphi p k₁ k₂ (y - L) 0) * X_hat 0 +
          (controllerKernelKCorrected p k₁ k₂ x y *
            controllerVarphi p k₁ k₂ (y - L) 1) * X_hat 1) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [dotProduct, Fin.sum_univ_two]
    ring
  rw [hcongr, intervalIntegral.integral_add (hi 0) (hi 1),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hcomp 0, hcomp 1]
  simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two]

/-- Mutual invertibility `controllerBkstInv (controllerBkstFwd u_hat X_hat) X_hat = u_hat`
whenever `y ↦ u_hat y t` is continuous on `uIcc x (l t)`. -/
theorem controllerBkstInv_controllerBkstFwd (p : AxonParams) (k₁ k₂ : ℝ)
    {l : ℝ → ℝ} {u_hat : ℝ → ℝ → ℝ} {X_hat : ℝ → Fin 2 → ℝ} {x t : ℝ}
    (hu_hat : ContinuousOn (fun y ↦ u_hat y t) (uIcc x (l t))) :
    controllerBkstInv p k₁ k₂ l (controllerBkstFwd p k₁ k₂ l u_hat X_hat) X_hat x t =
      u_hat x t := by
  have hk_cont : Continuous (Function.uncurry (controllerKernelKCorrected p k₁ k₂)) :=
    (contDiff_controllerKernelKCorrected p k₁ k₂).continuous
  have hq_cont : Continuous (Function.uncurry (controllerKernelQ p k₁ k₂)) :=
    (contDiff_controllerKernelQ p k₁ k₂).continuous
  have hφ_cont : Continuous (controllerPhiCorrected p k₁ k₂) :=
    (contDiff_controllerPhiCorrected p k₁ k₂).continuous
  rw [controllerBkstInv_apply]
  have hinner : ∀ y ∈ uIcc x (l t),
      controllerKernelQ p k₁ k₂ x y * controllerBkstFwd p k₁ k₂ l u_hat X_hat y t =
        (controllerKernelQ p k₁ k₂ x y * u_hat y t -
          ∫ σ in y..(l t),
            controllerKernelQ p k₁ k₂ x y * (controllerKernelKCorrected p k₁ k₂ y σ * u_hat σ t)) -
          controllerKernelQ p k₁ k₂ x y *
            dotProduct (controllerPhiCorrected p k₁ k₂ (y - l t)) (X_hat t) := by
    intro y _
    rw [controllerBkstFwd_apply]
    simp only [mul_sub, ← intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun y ↦ controllerKernelQ p k₁ k₂ x y * u_hat y t)
      volume x (l t) := by
    have hq_y : Continuous fun y ↦ Function.uncurry (controllerKernelQ p k₁ k₂) (x, y) :=
      hq_cont.comp (continuous_const.prodMk continuous_id)
    exact (hq_y.continuousOn.mul hu_hat).intervalIntegrable
  have hf_cont : ContinuousOn (Function.uncurry fun y σ ↦
      controllerKernelQ p k₁ k₂ x y * (controllerKernelKCorrected p k₁ k₂ y σ * u_hat σ t))
      (uIcc x (l t) ×ˢ uIcc x (l t)) :=
    ((hq_cont.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      ((hk_cont.comp (continuous_fst.prodMk continuous_snd)).continuousOn.mul
        (hu_hat.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hi2 : IntervalIntegrable (fun y ↦ ∫ σ in y..(l t),
      controllerKernelQ p k₁ k₂ x y * (controllerKernelKCorrected p k₁ k₂ y σ * u_hat σ t))
      volume x (l t) := by
    have hraw := intervalIntegrable_volterra_inner (A := min x (l t)) (B := max x (l t))
      min_le_max
      (K := fun y σ ↦ controllerKernelQ p k₁ k₂ x y * controllerKernelKCorrected p k₁ k₂ y σ)
      (u := fun σ _ ↦ u_hat σ t)
      ((hq_cont.comp (continuous_const.prodMk continuous_fst)).mul
        (hk_cont.comp (continuous_fst.prodMk continuous_snd))).continuousOn
      (hu_hat.comp continuousOn_fst fun _ hp ↦ hp.1)
      (l t) ⟨min_le_right _ _, le_max_right _ _⟩
    have hcongr : (fun y ↦ ∫ σ in y..(l t),
        (controllerKernelQ p k₁ k₂ x y * controllerKernelKCorrected p k₁ k₂ y σ) * u_hat σ t) =
        fun y ↦ ∫ σ in y..(l t),
          controllerKernelQ p k₁ k₂ x y * (controllerKernelKCorrected p k₁ k₂ y σ * u_hat σ t) :=
      funext fun y ↦ intervalIntegral.integral_congr fun σ _ ↦ mul_assoc _ _ _
    rw [hcongr] at hraw
    exact hraw.mono_set (by rw [uIcc_of_le min_le_max]; exact subset_rfl)
  have hi3 : IntervalIntegrable (fun y ↦ controllerKernelQ p k₁ k₂ x y *
      dotProduct (controllerPhiCorrected p k₁ k₂ (y - l t)) (X_hat t)) volume x (l t) := by
    have hcont3 : Continuous fun y ↦ controllerKernelQ p k₁ k₂ x y *
        dotProduct (controllerPhiCorrected p k₁ k₂ (y - l t)) (X_hat t) := by
      have hq_y : Continuous fun y ↦ Function.uncurry (controllerKernelQ p k₁ k₂) (x, y) :=
        hq_cont.comp (continuous_const.prodMk continuous_id)
      have hdot_y : Continuous fun y ↦
          dotProduct (controllerPhiCorrected p k₁ k₂ (y - l t)) (X_hat t) := by
        simp only [dotProduct, Fin.sum_univ_two]
        exact (((continuous_apply 0).comp (hφ_cont.comp
          (continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - l t))).mul
          continuous_const).add
          (((continuous_apply 1).comp (hφ_cont.comp
            (continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - l t))).mul
            continuous_const)
      exact hq_y.mul hdot_y
    exact hcont3.intervalIntegrable x (l t)
  rw [intervalIntegral.integral_congr (μ := volume) hinner,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, integral_triangle_swap_on hf_cont]
  have hres_int : (∫ σ in x..(l t), ∫ y in x..σ,
      controllerKernelQ p k₁ k₂ x y * (controllerKernelKCorrected p k₁ k₂ y σ * u_hat σ t)) =
      (∫ σ in x..(l t), controllerKernelQ p k₁ k₂ x σ * u_hat σ t) -
        ∫ σ in x..(l t), controllerKernelKCorrected p k₁ k₂ x σ * u_hat σ t := by
    have hcongr : (∫ σ in x..(l t), ∫ y in x..σ,
        controllerKernelQ p k₁ k₂ x y * (controllerKernelKCorrected p k₁ k₂ y σ * u_hat σ t)) =
        ∫ σ in x..(l t),
          (controllerKernelQ p k₁ k₂ x σ - controllerKernelKCorrected p k₁ k₂ x σ) * u_hat σ t := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      have hmul : (∫ y in x..σ,
          controllerKernelQ p k₁ k₂ x y * (controllerKernelKCorrected p k₁ k₂ y σ * u_hat σ t)) =
          (∫ y in x..σ, controllerKernelQ p k₁ k₂ x y *
            controllerKernelKCorrected p k₁ k₂ y σ) * u_hat σ t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hmul, ← controllerKernel_resolvent_qk p k₁ k₂ x σ]
    rw [hcongr]
    have hsub_fn : (fun σ ↦
        (controllerKernelQ p k₁ k₂ x σ - controllerKernelKCorrected p k₁ k₂ x σ) * u_hat σ t) =
        fun σ ↦ controllerKernelQ p k₁ k₂ x σ * u_hat σ t -
          controllerKernelKCorrected p k₁ k₂ x σ * u_hat σ t := funext fun σ ↦ sub_mul _ _ _
    have hiK : IntervalIntegrable (fun σ ↦ controllerKernelKCorrected p k₁ k₂ x σ * u_hat σ t)
        volume x (l t) := by
      have hk_y : Continuous fun σ ↦ Function.uncurry (controllerKernelKCorrected p k₁ k₂) (x, σ) :=
        hk_cont.comp (continuous_const.prodMk continuous_id)
      exact (hk_y.continuousOn.mul hu_hat).intervalIntegrable
    rw [hsub_fn, intervalIntegral.integral_sub hi1 hiK]
  rw [hres_int, integral_controllerKernelQ_dotProduct_phi, controllerBkstFwd_apply]
  simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two]
  ring

/-- Mutual invertibility `controllerBkstFwd (controllerBkstInv w_hat X_hat) X_hat = w_hat`
whenever `y ↦ w_hat y t` is continuous on `uIcc x (l t)`. -/
theorem controllerBkstFwd_controllerBkstInv (p : AxonParams) (k₁ k₂ : ℝ)
    {l : ℝ → ℝ} {w_hat : ℝ → ℝ → ℝ} {X_hat : ℝ → Fin 2 → ℝ} {x t : ℝ}
    (hw_hat : ContinuousOn (fun y ↦ w_hat y t) (uIcc x (l t))) :
    controllerBkstFwd p k₁ k₂ l (controllerBkstInv p k₁ k₂ l w_hat X_hat) X_hat x t =
      w_hat x t := by
  have hk_cont : Continuous (Function.uncurry (controllerKernelKCorrected p k₁ k₂)) :=
    (contDiff_controllerKernelKCorrected p k₁ k₂).continuous
  have hq_cont : Continuous (Function.uncurry (controllerKernelQ p k₁ k₂)) :=
    (contDiff_controllerKernelQ p k₁ k₂).continuous
  have hψ_cont : Continuous (controllerVarphi p k₁ k₂) :=
    (contDiff_controllerVarphi p k₁ k₂).continuous
  rw [controllerBkstFwd_apply]
  have hinner : ∀ y ∈ uIcc x (l t),
      controllerKernelKCorrected p k₁ k₂ x y * controllerBkstInv p k₁ k₂ l w_hat X_hat y t =
        (controllerKernelKCorrected p k₁ k₂ x y * w_hat y t +
          ∫ σ in y..(l t),
            controllerKernelKCorrected p k₁ k₂ x y * (controllerKernelQ p k₁ k₂ y σ * w_hat σ t)) +
          controllerKernelKCorrected p k₁ k₂ x y *
            dotProduct (controllerVarphi p k₁ k₂ (y - l t)) (X_hat t) := by
    intro y _
    rw [controllerBkstInv_apply]
    simp only [mul_add, ← intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun y ↦ controllerKernelKCorrected p k₁ k₂ x y * w_hat y t)
      volume x (l t) := by
    have hk_y : Continuous fun y ↦ Function.uncurry (controllerKernelKCorrected p k₁ k₂) (x, y) :=
      hk_cont.comp (continuous_const.prodMk continuous_id)
    exact (hk_y.continuousOn.mul hw_hat).intervalIntegrable
  have hf_cont : ContinuousOn (Function.uncurry fun y σ ↦
      controllerKernelKCorrected p k₁ k₂ x y * (controllerKernelQ p k₁ k₂ y σ * w_hat σ t))
      (uIcc x (l t) ×ˢ uIcc x (l t)) :=
    ((hk_cont.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      ((hq_cont.comp (continuous_fst.prodMk continuous_snd)).continuousOn.mul
        (hw_hat.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hi2 : IntervalIntegrable (fun y ↦ ∫ σ in y..(l t),
      controllerKernelKCorrected p k₁ k₂ x y * (controllerKernelQ p k₁ k₂ y σ * w_hat σ t))
      volume x (l t) := by
    have hraw := intervalIntegrable_volterra_inner (A := min x (l t)) (B := max x (l t))
      min_le_max
      (K := fun y σ ↦ controllerKernelKCorrected p k₁ k₂ x y * controllerKernelQ p k₁ k₂ y σ)
      (u := fun σ _ ↦ w_hat σ t)
      ((hk_cont.comp (continuous_const.prodMk continuous_fst)).mul
        (hq_cont.comp (continuous_fst.prodMk continuous_snd))).continuousOn
      (hw_hat.comp continuousOn_fst fun _ hp ↦ hp.1)
      (l t) ⟨min_le_right _ _, le_max_right _ _⟩
    have hcongr : (fun y ↦ ∫ σ in y..(l t),
        (controllerKernelKCorrected p k₁ k₂ x y * controllerKernelQ p k₁ k₂ y σ) * w_hat σ t) =
        fun y ↦ ∫ σ in y..(l t),
          controllerKernelKCorrected p k₁ k₂ x y * (controllerKernelQ p k₁ k₂ y σ * w_hat σ t) :=
      funext fun y ↦ intervalIntegral.integral_congr fun σ _ ↦ mul_assoc _ _ _
    rw [hcongr] at hraw
    exact hraw.mono_set (by rw [uIcc_of_le min_le_max]; exact subset_rfl)
  have hi3 : IntervalIntegrable (fun y ↦ controllerKernelKCorrected p k₁ k₂ x y *
      dotProduct (controllerVarphi p k₁ k₂ (y - l t)) (X_hat t)) volume x (l t) := by
    have hcont3 : Continuous fun y ↦ controllerKernelKCorrected p k₁ k₂ x y *
        dotProduct (controllerVarphi p k₁ k₂ (y - l t)) (X_hat t) := by
      have hk_y : Continuous fun y ↦ Function.uncurry (controllerKernelKCorrected p k₁ k₂) (x, y) :=
        hk_cont.comp (continuous_const.prodMk continuous_id)
      have hdot_y : Continuous fun y ↦
          dotProduct (controllerVarphi p k₁ k₂ (y - l t)) (X_hat t) := by
        simp only [dotProduct, Fin.sum_univ_two]
        exact (((continuous_apply 0).comp (hψ_cont.comp
          (continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - l t))).mul
          continuous_const).add
          (((continuous_apply 1).comp (hψ_cont.comp
            (continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - l t))).mul
            continuous_const)
      exact hk_y.mul hdot_y
    exact hcont3.intervalIntegrable x (l t)
  rw [intervalIntegral.integral_congr (μ := volume) hinner,
    intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2, integral_triangle_swap_on hf_cont]
  have hres_int : (∫ σ in x..(l t), ∫ y in x..σ,
      controllerKernelKCorrected p k₁ k₂ x y * (controllerKernelQ p k₁ k₂ y σ * w_hat σ t)) =
      (∫ σ in x..(l t), controllerKernelQ p k₁ k₂ x σ * w_hat σ t) -
        ∫ σ in x..(l t), controllerKernelKCorrected p k₁ k₂ x σ * w_hat σ t := by
    have hcongr : (∫ σ in x..(l t), ∫ y in x..σ,
        controllerKernelKCorrected p k₁ k₂ x y * (controllerKernelQ p k₁ k₂ y σ * w_hat σ t)) =
        ∫ σ in x..(l t),
          (controllerKernelQ p k₁ k₂ x σ - controllerKernelKCorrected p k₁ k₂ x σ) * w_hat σ t := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      have hmul : (∫ y in x..σ,
          controllerKernelKCorrected p k₁ k₂ x y * (controllerKernelQ p k₁ k₂ y σ * w_hat σ t)) =
          (∫ y in x..σ, controllerKernelKCorrected p k₁ k₂ x y *
            controllerKernelQ p k₁ k₂ y σ) * w_hat σ t := by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring
      rw [hmul, ← controllerKernel_resolvent_kq p k₁ k₂ x σ]
    rw [hcongr]
    have hsub_fn : (fun σ ↦
        (controllerKernelQ p k₁ k₂ x σ - controllerKernelKCorrected p k₁ k₂ x σ) * w_hat σ t) =
        fun σ ↦ controllerKernelQ p k₁ k₂ x σ * w_hat σ t -
          controllerKernelKCorrected p k₁ k₂ x σ * w_hat σ t := funext fun σ ↦ sub_mul _ _ _
    have hiQ : IntervalIntegrable (fun σ ↦ controllerKernelQ p k₁ k₂ x σ * w_hat σ t)
        volume x (l t) := by
      have hq_y : Continuous fun σ ↦ Function.uncurry (controllerKernelQ p k₁ k₂) (x, σ) :=
        hq_cont.comp (continuous_const.prodMk continuous_id)
      exact (hq_y.continuousOn.mul hw_hat).intervalIntegrable
    rw [hsub_fn, intervalIntegral.integral_sub hiQ hi1]
  rw [hres_int, integral_controllerKernelKCorrected_dotProduct_varphi, controllerBkstInv_apply]
  simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two]
  ring

end ControllerBacksteppingTransforms

/-! ### 2. Target System Derivation (`IsControllerTargetSol`) -/

section ControllerTargetDerivation

private lemma contDiffOn_one_of_hasDerivWithinAt_inter_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {V_t : Set ℝ} (hV_t : IsOpen V_t)
    (hf_deriv : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_cont : ContinuousOn f' (V_t ∩ Set.Ici 0)) :
    ContDiffOn ℝ 1 f (V_t ∩ Set.Ici 0) := by
  have huniq : UniqueDiffOn ℝ (V_t ∩ Set.Ici (0 : ℝ)) := by
    rw [Set.inter_comm]
    exact (uniqueDiffOn_Ici 0).inter hV_t
  have hdiff : DifferentiableOn ℝ f (V_t ∩ Set.Ici 0) :=
    fun t ht ↦ ((hf_deriv t ht.2).mono Set.inter_subset_right).differentiableWithinAt
  have hcont_fd : ContinuousOn (fderivWithin ℝ f (V_t ∩ Set.Ici 0)) (V_t ∩ Set.Ici 0) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' t))
        (V_t ∩ Set.Ici 0) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hf'_cont
    refine hmap.congr fun t ht ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have hd := ((hf_deriv t ht.2).mono (s := V_t ∩ Set.Ici 0)
      Set.inter_subset_right).hasFDerivWithinAt
    rw [hd.fderivWithin (huniq t ht)]
    simp
  exact contDiffOn_succ_of_fderivWithin hdiff (fun h ↦ by simp at h)
    (contDiffOn_zero.mpr hcont_fd)

private lemma contDiffOn_one_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E}
    (hf_deriv : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_cont : ContinuousOn f' (Set.Ici 0)) :
    ContDiffOn ℝ 1 f (Set.Ici 0) := by
  simpa using contDiffOn_one_of_hasDerivWithinAt_inter_Ici isOpen_univ hf_deriv
    (by simpa using hf'_cont)

/-- Guarded controller target system where the `x = 0` Robin boundary condition and `X_hat` ODE
(which uses `spaceDeriv w_hat (l t) t`) are guarded by `0 ≤ l t`. -/
def IsControllerTargetSolGuarded (p : AxonParams) (w_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ)
    (u_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) (k p₁ : ℝ → ℝ → ℝ)
    (φ : ℝ → Fin 2 → ℝ) (k₁ k₂ l₁ l₂ gamma₂ : ℝ) : Prop :=
  IsMovingDomainReg w_hat l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv w_hat p₀.1 p₀.2 =
      p.D * spaceDeriv2 w_hat p₀.1 p₀.2 - p.a * spaceDeriv w_hat p₀.1 p₀.2 -
        p.g * w_hat p₀.1 p₀.2 +
        l' p₀.2 * (dotProduct (deriv φ (p₀.1 - l p₀.2)) (X_hat p₀.2) -
          k p₀.1 (l p₀.2) * dotProduct (plantH p) (X_hat p₀.2)) +
        p₁ p₀.1 (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2 -
        (∫ y in p₀.1..(l p₀.2),
          k p₀.1 y * p₁ y (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2) -
        dotProduct (φ (p₀.1 - l p₀.2)) (spaceDeriv u_tilde (l p₀.2) p₀.2 • plantB p) -
        dotProduct (φ (p₀.1 - l p₀.2)) ((dotProduct measC (X_tilde p₀.2)) •
          observerGainVec l₁ l₂)) ∧
    (∀ t ≥ 0, 0 ≤ l t → spaceDeriv w_hat 0 t = gamma₂ * w_hat 0 t) ∧
    (∀ t ≥ 0, w_hat (l t) t = 0) ∧
    (∀ t ≥ 0, 0 ≤ l t → HasDerivWithinAt X_hat (closedLoopMat p k₁ k₂ *ᵥ X_hat t +
      spaceDeriv w_hat (l t) t • plantB p + spaceDeriv u_tilde (l t) t • plantB p +
      (dotProduct measC (X_tilde t)) • observerGainVec l₁ l₂) (Set.Ici 0) t)

theorem isControllerTargetSolGuarded_iff (p : AxonParams) (w_hat : ℝ → ℝ → ℝ)
    (X_hat : ℝ → Fin 2 → ℝ) (u_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ)
    (l l' : ℝ → ℝ) (k p₁ : ℝ → ℝ → ℝ) (φ : ℝ → Fin 2 → ℝ) (k₁ k₂ l₁ l₂ gamma₂ : ℝ) :
    IsControllerTargetSolGuarded p w_hat X_hat u_tilde X_tilde l l' k p₁ φ k₁ k₂ l₁ l₂ gamma₂ ↔
      IsMovingDomainReg w_hat l ∧
        (∀ p₀ ∈ movingDomain l, timeDeriv w_hat p₀.1 p₀.2 =
          p.D * spaceDeriv2 w_hat p₀.1 p₀.2 - p.a * spaceDeriv w_hat p₀.1 p₀.2 -
            p.g * w_hat p₀.1 p₀.2 +
            l' p₀.2 * (dotProduct (deriv φ (p₀.1 - l p₀.2)) (X_hat p₀.2) -
              k p₀.1 (l p₀.2) * dotProduct (plantH p) (X_hat p₀.2)) +
            p₁ p₀.1 (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2 -
            (∫ y in p₀.1..(l p₀.2),
              k p₀.1 y * p₁ y (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2) -
            dotProduct (φ (p₀.1 - l p₀.2)) (spaceDeriv u_tilde (l p₀.2) p₀.2 • plantB p) -
            dotProduct (φ (p₀.1 - l p₀.2)) ((dotProduct measC (X_tilde p₀.2)) •
              observerGainVec l₁ l₂)) ∧
        (∀ t ≥ 0, 0 ≤ l t → spaceDeriv w_hat 0 t = gamma₂ * w_hat 0 t) ∧
        (∀ t ≥ 0, w_hat (l t) t = 0) ∧
        (∀ t ≥ 0, 0 ≤ l t → HasDerivWithinAt X_hat (closedLoopMat p k₁ k₂ *ᵥ X_hat t +
          spaceDeriv w_hat (l t) t • plantB p + spaceDeriv u_tilde (l t) t • plantB p +
          (dotProduct measC (X_tilde t)) • observerGainVec l₁ l₂) (Set.Ici 0) t) :=
  Iff.rfl

theorem isControllerTargetSol_toGuarded {p : AxonParams} {w_hat : ℝ → ℝ → ℝ}
    {X_hat : ℝ → Fin 2 → ℝ} {u_tilde : ℝ → ℝ → ℝ} {X_tilde : ℝ → Fin 2 → ℝ}
    {l l' : ℝ → ℝ} {k p₁ : ℝ → ℝ → ℝ} {φ : ℝ → Fin 2 → ℝ} {k₁ k₂ l₁ l₂ gamma₂ : ℝ}
    (hw : IsControllerTargetSol p w_hat X_hat u_tilde X_tilde l l' k p₁ φ k₁ k₂ l₁ l₂ gamma₂) :
    IsControllerTargetSolGuarded p w_hat X_hat u_tilde X_tilde l l' k p₁ φ k₁ k₂ l₁ l₂ gamma₂ :=
  ⟨hw.1, hw.2.1, fun t ht _ ↦ hw.2.2.1 t ht, hw.2.2.2.1, fun t ht _ ↦ hw.2.2.2.2 t ht⟩

private lemma hasDerivAt_dotProduct_phi_shift {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (X : Fin 2 → ℝ) (c x : ℝ) :
    HasDerivAt (fun y ↦ dotProduct (φ (y - c)) X) (dotProduct (deriv φ (x - c)) X) x := by
  have h1 : HasDerivAt (fun y ↦ φ (y - c)) (deriv φ (x - c)) x := by
    have hs : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id x).sub_const c
    have hf : HasDerivAt φ (deriv φ (x - c)) (x - c) :=
      (hφ.differentiable one_ne_zero (x - c)).hasDerivAt
    simpa [Function.comp_def] using hf.scomp x hs
  have hc : ∀ i : Fin 2, HasDerivAt (fun y ↦ φ (y - c) i) (deriv φ (x - c) i) x := fun i ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        x h1
  simpa [dotProduct, Fin.sum_univ_two] using
    ((hc 0).mul_const (X 0)).fun_add ((hc 1).mul_const (X 1))

private lemma hasDerivAt_dotProduct_phi_const_sub {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (X : Fin 2 → ℝ) (c y : ℝ) :
    HasDerivAt (fun z ↦ dotProduct (φ (c - z)) X) (-dotProduct (deriv φ (c - y)) X) y := by
  have h1 : HasDerivAt (fun z ↦ φ (c - z)) (-deriv φ (c - y)) y := by
    have hs : HasDerivAt (fun z : ℝ ↦ c - z) (-1) y := (hasDerivAt_id y).const_sub c
    have hf : HasDerivAt φ (deriv φ (c - y)) (c - y) :=
      (hφ.differentiable one_ne_zero (c - y)).hasDerivAt
    simpa [Function.comp_def] using hf.scomp y hs
  have hc : ∀ i : Fin 2, HasDerivAt (fun z ↦ φ (c - z) i) ((-deriv φ (c - y)) i) y := fun i ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        y h1
  have hsum : HasDerivAt (fun z ↦ dotProduct (φ (c - z)) X)
      ((-deriv φ (c - y)) 0 * X 0 + (-deriv φ (c - y)) 1 * X 1) y := by
    simpa [dotProduct, Fin.sum_univ_two] using
      ((hc 0).mul_const (X 0)).fun_add ((hc 1).mul_const (X 1))
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply]
  ring

private lemma continuous_dotProduct_phi_sub {φ : ℝ → Fin 2 → ℝ} (hφ : Continuous φ)
    (v : Fin 2 → ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ dotProduct (φ (q.1 - q.2)) v) := by
  simp only [dotProduct, Fin.sum_univ_two]
  exact (((continuous_apply 0).comp (hφ.comp (continuous_fst.sub continuous_snd))).mul
    continuous_const).add
    (((continuous_apply 1).comp (hφ.comp (continuous_fst.sub continuous_snd))).mul
      continuous_const)

private lemma general_controllerBkst_pde_identity_guarded (p : AxonParams)
    {φ : ℝ → Fin 2 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ0 : φ 0 = plantH p)
    {u_hat : ℝ → ℝ → ℝ} {X_hat : ℝ → Fin 2 → ℝ} {l l' : ℝ → ℝ} {p₁ : ℝ → ℝ → ℝ}
    {l₁ l₂ gamma₂ : ℝ} {y₁ y₂ : ℝ → ℝ} {V_t : Set ℝ} (hV_t : IsOpen V_t)
    (hl_V : ∀ t ≥ 0, 0 ≤ l t → t ∈ V_t)
    (hu_hat : IsObserverSol p u_hat X_hat l
      (fun t ↦ ((p.D * gamma₂ - p.beta) / p.D) * u_hat 0 t +
        dotProduct (deriv φ (-l t) - gamma₂ • φ (-l t)) (X_hat t) -
        (1 / p.D) * ∫ y in (0 : ℝ)..(l t),
          dotProduct (deriv φ (-y) - gamma₂ • φ (-y)) (plantB p) * u_hat y t)
      p₁ l₁ l₂ y₁ y₂)
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hy₁_cont : ContinuousOn y₁ (V_t ∩ Set.Ici 0))
    (hy₂_cont : ContinuousOn y₂ (V_t ∩ Set.Ici 0))
    (hp₁_int : ∀ t ≥ 0, 0 ≤ l t → IntervalIntegrable (fun x ↦ p₁ x (l t)) volume 0 (l t)) :
    let k : ℝ → ℝ → ℝ := fun x y ↦ -(1 / p.D) * dotProduct (φ (x - y)) (plantB p)
    let w_hat : ℝ → ℝ → ℝ := fun x t ↦
      u_hat x t - (∫ y in x..(l t), k x y * u_hat y t) - dotProduct (φ (x - l t)) (X_hat t)
    IsMovingDomainReg w_hat l ∧
      (∀ t ≥ 0, 0 ≤ l t → spaceDeriv w_hat 0 t = gamma₂ * w_hat 0 t) ∧
      (∀ t ≥ 0, w_hat (l t) t = 0) ∧
      (∀ t ≥ 0, 0 ≤ l t → spaceDeriv w_hat (l t) t =
        spaceDeriv u_hat (l t) t + (p.beta / p.D) * dotProduct (plantH p) (X_hat t) -
          dotProduct (deriv φ 0) (X_hat t)) ∧
      (∀ p₀ ∈ movingDomain l, timeDeriv w_hat p₀.1 p₀.2 =
        p.D * spaceDeriv2 w_hat p₀.1 p₀.2 - p.a * spaceDeriv w_hat p₀.1 p₀.2 -
          p.g * w_hat p₀.1 p₀.2 +
          l' p₀.2 * (dotProduct (deriv φ (p₀.1 - l p₀.2)) (X_hat p₀.2) -
            k p₀.1 (l p₀.2) * dotProduct (plantH p) (X_hat p₀.2)) +
          p₁ p₀.1 (l p₀.2) * (y₁ p₀.2 - spaceDeriv u_hat (l p₀.2) p₀.2) -
          (∫ y in p₀.1..(l p₀.2),
            k p₀.1 y * p₁ y (l p₀.2) * (y₁ p₀.2 - spaceDeriv u_hat (l p₀.2) p₀.2)) -
          dotProduct (φ (p₀.1 - l p₀.2)) ((y₁ p₀.2 - spaceDeriv u_hat (l p₀.2) p₀.2) • plantB p) -
          dotProduct (φ (p₀.1 - l p₀.2))
            ((y₂ p₀.2 - dotProduct measC (X_hat p₀.2)) • observerGainVec l₁ l₂) +
          (p.D * dotProduct (deriv (deriv φ) (p₀.1 - l p₀.2)) (X_hat p₀.2) -
            p.a * dotProduct (deriv φ (p₀.1 - l p₀.2)) (X_hat p₀.2) -
            p.g * dotProduct (φ (p₀.1 - l p₀.2)) (X_hat p₀.2) -
            dotProduct (φ (p₀.1 - l p₀.2)) (plantA p *ᵥ X_hat p₀.2) +
            dotProduct (deriv φ (p₀.1 - l p₀.2) -
              (p.a / p.D) • φ (p₀.1 - l p₀.2)) (plantB p) *
              dotProduct (plantH p) (X_hat p₀.2))) := by
  intro k w_hat
  rcases hu_hat with ⟨⟨U₂, hU₂, hlU₂, hu₂, hux₂⟩, hpde_h, hbc0_h, hbcL_h, hode_h⟩
  have hD : p.D ≠ 0 := p.hD.ne'
  have hHB : dotProduct (plantH p) (plantB p) = -p.beta := by
    simp [dotProduct, Fin.sum_univ_two]
  have hk_diag : ∀ x : ℝ, k x x = p.beta / p.D := fun x ↦ by
    dsimp [k]; rw [sub_self, hφ0, hHB]; ring
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ1 : ContDiff ℝ 1 (deriv φ) :=
    ((show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) φ from hφ)).deriv'
  have hddφ0 : Continuous (deriv (deriv φ)) :=
    ((show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv φ) from hdφ1)).deriv'.continuous
  let kx : ℝ → ℝ → ℝ := fun x y ↦ -(1 / p.D) * dotProduct (deriv φ (x - y)) (plantB p)
  let kxx : ℝ → ℝ → ℝ := fun x y ↦ -(1 / p.D) * dotProduct (deriv (deriv φ) (x - y)) (plantB p)
  have hk_cont : Continuous (Function.uncurry k) :=
    continuous_const.mul (continuous_dotProduct_phi_sub hφ.continuous (plantB p))
  have hkx_cont : Continuous (Function.uncurry kx) :=
    continuous_const.mul (continuous_dotProduct_phi_sub hdφ1.continuous (plantB p))
  have hkxx_cont : Continuous (Function.uncurry kxx) :=
    continuous_const.mul (continuous_dotProduct_phi_sub hddφ0 (plantB p))
  have hk_cd2 : ContDiff ℝ 2 (Function.uncurry k) := by
    have heq : Function.uncurry k = fun q : ℝ × ℝ ↦ -(1 / p.D) *
        ∑ i : Fin 2, φ (q.1 - q.2) i * plantB p i := by ext ⟨x, y⟩; simp [k, dotProduct]
    rw [heq]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦
      ((contDiff_pi.mp hφ i).comp (contDiff_fst.sub contDiff_snd)).mul contDiff_const)
  have hk_dx : ∀ x y : ℝ, HasDerivAt (fun z ↦ k z y) (kx x y) x := fun x y ↦
    (hasDerivAt_dotProduct_phi_shift hφ1 (plantB p) y x).const_mul _
  have hk_dy : ∀ x y : ℝ, HasDerivAt (fun z ↦ k x z) (-kx x y) y := fun x y ↦
    ((hasDerivAt_dotProduct_phi_const_sub hφ1 (plantB p) x y).const_mul _).congr_deriv (by ring)
  have hkx_dx : ∀ x y : ℝ, HasDerivAt (fun z ↦ kx z y) (kxx x y) x := fun x y ↦
    (hasDerivAt_dotProduct_phi_shift hdφ1 (plantB p) y x).const_mul _
  have hkx_dy : ∀ x y : ℝ, HasDerivAt (fun z ↦ kx x z) (-kxx x y) y := fun x y ↦
    ((hasDerivAt_dotProduct_phi_const_sub hdφ1 (plantB p) x y).const_mul _).congr_deriv (by ring)
  have hl_cd1 : ContDiffOn ℝ 1 l (Set.Ici 0) :=
    contDiffOn_one_of_hasDerivWithinAt_Ici hl_deriv hl'_cont
  let X_hat' : ℝ → Fin 2 → ℝ := fun t ↦ plantA p *ᵥ X_hat t + y₁ t • plantB p +
    (y₂ t - dotProduct measC (X_hat t)) • observerGainVec l₁ l₂
  have hX_hat_cont : ContinuousOn X_hat (V_t ∩ Set.Ici 0) :=
    ContinuousOn.mono (fun t ht ↦ (hode_h t ht).continuousWithinAt) Set.inter_subset_right
  have hX_hat'_cont : ContinuousOn X_hat' (V_t ∩ Set.Ici 0) := by
    rw [continuousOn_pi]
    intro i
    simp only [X_hat', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    exact (((continuousOn_const.mul ((continuousOn_pi.mp hX_hat_cont) 0)).add
      (continuousOn_const.mul ((continuousOn_pi.mp hX_hat_cont) 1))).add
      (hy₁_cont.mul continuousOn_const)).add
      ((hy₂_cont.sub ((continuousOn_const.mul ((continuousOn_pi.mp hX_hat_cont) 0)).add
        (continuousOn_const.mul ((continuousOn_pi.mp hX_hat_cont) 1)))).mul continuousOn_const)
  have hX_hat_cd1 : ContDiffOn ℝ 1 X_hat (V_t ∩ Set.Ici 0) :=
    contDiffOn_one_of_hasDerivWithinAt_inter_Ici hV_t hode_h hX_hat'_cont
  have hreg : IsMovingDomainReg w_hat l :=
    isMovingDomainReg_sub
      (isMovingDomainReg_volterra_sub ⟨U₂, hU₂, hlU₂, hu₂, hux₂⟩ hl_cd1 isOpen_univ
        (fun _ _ ↦ subset_univ _) hk_cd2.contDiffOn)
      (isMovingDomainReg_dotProduct_shift_open hV_t hl_V hφ hl_cd1 hX_hat_cd1)
  have hspace1 : ∀ {x₀ t₀ : ℝ}, 0 ≤ t₀ → 0 ≤ x₀ → x₀ ≤ l t₀ →
      spaceDeriv w_hat x₀ t₀ =
        spaceDeriv u_hat x₀ t₀ + k x₀ x₀ * u_hat x₀ t₀ -
          (∫ y in x₀..(l t₀), kx x₀ y * u_hat y t₀) -
          dotProduct (deriv φ (x₀ - l t₀)) (X_hat t₀) := by
    intro x₀ t₀ ht₀ hx₀_nn hx₀_le
    obtain ⟨A, B, t₁, t₂, hA, hB, _, ht₀_mem, _, _, hrect, hl_maps⟩ :=
      exists_moving_rect_Ici hU₂ hlU₂ hl_cd1.continuousOn ht₀ (hx₀_nn.trans hx₀_le)
    have hx₀_Ioo : x₀ ∈ Ioo A B := ⟨hA.trans_le hx₀_nn, hx₀_le.trans_lt hB⟩
    have hu_slice : ContinuousOn (fun y ↦ u_hat y t₀) (Icc A B) :=
      (hu₂.continuousOn.mono hrect).comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hy ↦ ⟨hy, ht₀_mem⟩
    have hd1 : HasDerivAt (fun y ↦ u_hat y t₀) (spaceDeriv u_hat x₀ t₀) x₀ :=
      hasDerivAt_spaceDeriv hU₂ hu₂ (hrect ⟨Ioo_subset_Icc_self hx₀_Ioo, ht₀_mem⟩)
    have hd2 : HasDerivAt (fun y ↦ ∫ σ in y..(l t₀), k y σ * u_hat σ t₀)
        (-k x₀ x₀ * u_hat x₀ t₀ + ∫ σ in x₀..(l t₀), kx x₀ σ * u_hat σ t₀) x₀ :=
      intervalIntegral.hasDerivAt_integral_kernel_mul_lower
        hk_cont.continuousOn hkx_cont.continuousOn
        (fun x _ σ _ ↦ (hk_dx x σ).hasDerivWithinAt)
        hu_slice (hl_maps ht₀_mem) hx₀_Ioo
    have hd3 : HasDerivAt (fun y ↦ dotProduct (φ (y - l t₀)) (X_hat t₀))
        (dotProduct (deriv φ (x₀ - l t₀)) (X_hat t₀)) x₀ :=
      hasDerivAt_dotProduct_phi_shift hφ1 (X_hat t₀) (l t₀) x₀
    have hsub := (hd1.sub hd2).sub hd3
    have hd_eq : spaceDeriv w_hat x₀ t₀ =
        spaceDeriv u_hat x₀ t₀ - (-k x₀ x₀ * u_hat x₀ t₀ +
          ∫ σ in x₀..(l t₀), kx x₀ σ * u_hat σ t₀) -
          dotProduct (deriv φ (x₀ - l t₀)) (X_hat t₀) := hsub.deriv
    linarith
  refine ⟨hreg, ?_, ?_, ?_, ?_⟩
  · intro t ht hl0
    rw [hspace1 ht le_rfl hl0, hbc0_h t ht, hk_diag 0]
    dsimp only [w_hat]
    have hk_int : (∫ y in (0 : ℝ)..(l t),
        dotProduct (deriv φ (-y) - gamma₂ • φ (-y)) (plantB p) * u_hat y t) =
        (∫ y in (0 : ℝ)..(l t), dotProduct (deriv φ (0 - y)) (plantB p) * u_hat y t) -
          gamma₂ * ∫ y in (0 : ℝ)..(l t), dotProduct (φ (0 - y)) (plantB p) * u_hat y t := by
      have hu_slice : ContinuousOn (fun y ↦ u_hat y t) (uIcc (0 : ℝ) (l t)) := by
        obtain ⟨A, B, t₁, t₂, hA, hB, _, ht_mem, _, _, hrect, _⟩ :=
          exists_moving_rect_Ici hU₂ hlU₂ hl_cd1.continuousOn ht hl0
        have hsub_icc : uIcc (0 : ℝ) (l t) ⊆ Icc A B := by
          rw [uIcc_of_le hl0]
          exact Icc_subset_Icc hA.le hB.le
        exact ((hu₂.continuousOn.mono hrect).comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨hy, ht_mem⟩).mono hsub_icc
      have hi1 : IntervalIntegrable
          (fun y ↦ dotProduct (deriv φ (0 - y)) (plantB p) * u_hat y t) volume 0 (l t) :=
        (((continuous_dotProduct_phi_sub hdφ1.continuous (plantB p)).comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul hu_slice).intervalIntegrable
      have hi2 : IntervalIntegrable
          (fun y ↦ gamma₂ * (dotProduct (φ (0 - y)) (plantB p) * u_hat y t)) volume 0 (l t) :=
        ((((continuous_dotProduct_phi_sub hφ.continuous (plantB p)).comp
          (continuous_const.prodMk continuous_id)).continuousOn.mul hu_slice).const_mul
          gamma₂).intervalIntegrable
      have hcongr : (fun y ↦ dotProduct (deriv φ (-y) - gamma₂ • φ (-y)) (plantB p) * u_hat y t) =
          fun y ↦ dotProduct (deriv φ (0 - y)) (plantB p) * u_hat y t -
            gamma₂ * (dotProduct (φ (0 - y)) (plantB p) * u_hat y t) := by
        ext y; simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_two, zero_sub]; ring
      rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rw [hk_int]
    dsimp only [k, kx]
    simp_rw [mul_assoc, zero_sub]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    simp_rw [mul_comm (deriv φ _ _)]
    field_simp [hD]
    ring
  · intro t ht
    dsimp only [w_hat]
    rw [hbcL_h t ht, intervalIntegral.integral_same, sub_zero, sub_self, hφ0, sub_self]
  · intro t ht hl0
    rw [hspace1 ht hl0 le_rfl, hbcL_h t ht, hk_diag (l t),
      intervalIntegral.integral_same, sub_zero, sub_self]
  · intro ⟨x₀, t₀⟩ ⟨ht₀, hx₀_nn, hx₀_le⟩
    obtain ⟨A, B, t₁, t₂, hA, hB, _, ht₀_mem, ht_sub, ht_nhd, hrect, hl_maps⟩ :=
      exists_moving_rect_Ici hU₂ hlU₂ hl_cd1.continuousOn ht₀ (hx₀_nn.trans hx₀_le)
    have hx₀_Ioo : x₀ ∈ Ioo A B := ⟨hA.trans_le hx₀_nn, hx₀_le.trans_lt hB⟩
    have hlt₀_Ioo : l t₀ ∈ Ioo A B := ⟨hA.trans_le (hx₀_nn.trans hx₀_le), hB⟩
    have hu_rect : ContinuousOn (Function.uncurry u_hat) (Icc A B ×ˢ Icc t₁ t₂) :=
      hu₂.continuousOn.mono hrect
    have hux_rect : ContinuousOn (Function.uncurry (spaceDeriv u_hat)) (Icc A B ×ˢ Icc t₁ t₂) :=
      (continuousOn_spaceDeriv hU₂ hu₂).mono hrect
    have huxx_rect : ContinuousOn (Function.uncurry (spaceDeriv2 u_hat)) (Icc A B ×ˢ Icc t₁ t₂) :=
      (continuousOn_spaceDeriv2 hU₂ hux₂).mono hrect
    have hut_rect : ContinuousOn (Function.uncurry (timeDeriv u_hat)) (Icc A B ×ˢ Icc t₁ t₂) :=
      (continuousOn_timeDeriv hU₂ hu₂).mono hrect
    have hu_slice : ContinuousOn (fun y ↦ u_hat y t₀) (Icc A B) :=
      hu_rect.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, ht₀_mem⟩
    have hux_slice : ContinuousOn (fun y ↦ spaceDeriv u_hat y t₀) (Icc A B) :=
      hux_rect.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, ht₀_mem⟩
    have huxx_slice : ContinuousOn (fun y ↦ spaceDeriv2 u_hat y t₀) (Icc A B) :=
      huxx_rect.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, ht₀_mem⟩
    have hwx_ev : (fun x ↦ spaceDeriv w_hat x t₀) =ᶠ[𝓝 x₀]
        fun x ↦ spaceDeriv u_hat x t₀ + k x x * u_hat x t₀ -
          (∫ σ in x..(l t₀), kx x σ * u_hat σ t₀) -
          dotProduct (deriv φ (x - l t₀)) (X_hat t₀) := by
      filter_upwards [Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2] with x hx
      have hd1 : HasDerivAt (fun y ↦ u_hat y t₀) (spaceDeriv u_hat x t₀) x :=
        hasDerivAt_spaceDeriv hU₂ hu₂ (hrect ⟨Ioo_subset_Icc_self hx, ht₀_mem⟩)
      have hd2 : HasDerivAt (fun y ↦ ∫ σ in y..(l t₀), k y σ * u_hat σ t₀)
          (-k x x * u_hat x t₀ + ∫ σ in x..(l t₀), kx x σ * u_hat σ t₀) x :=
        intervalIntegral.hasDerivAt_integral_kernel_mul_lower
          hk_cont.continuousOn hkx_cont.continuousOn
          (fun z _ σ _ ↦ (hk_dx z σ).hasDerivWithinAt)
          hu_slice (hl_maps ht₀_mem) hx
      have hd3 : HasDerivAt (fun y ↦ dotProduct (φ (y - l t₀)) (X_hat t₀))
          (dotProduct (deriv φ (x - l t₀)) (X_hat t₀)) x :=
        hasDerivAt_dotProduct_phi_shift hφ1 (X_hat t₀) (l t₀) x
      have hsub := ((hd1.sub hd2).sub hd3).deriv
      change spaceDeriv w_hat x t₀ = _ at hsub
      linarith
    have hwxx : spaceDeriv2 w_hat x₀ t₀ =
        spaceDeriv2 u_hat x₀ t₀ + k x₀ x₀ * spaceDeriv u_hat x₀ t₀ +
          kx x₀ x₀ * u_hat x₀ t₀ - (∫ σ in x₀..(l t₀), kxx x₀ σ * u_hat σ t₀) -
          dotProduct (deriv (deriv φ) (x₀ - l t₀)) (X_hat t₀) := by
      have hd1 : HasDerivAt (fun y ↦ spaceDeriv u_hat y t₀) (spaceDeriv2 u_hat x₀ t₀) x₀ :=
        hasDerivAt_spaceDeriv2 hU₂ hux₂ (hrect ⟨Ioo_subset_Icc_self hx₀_Ioo, ht₀_mem⟩)
      have hd2 : HasDerivAt (fun y ↦ k y y * u_hat y t₀) (k x₀ x₀ * spaceDeriv u_hat x₀ t₀) x₀ := by
        have hk_eq : ∀ y : ℝ, k y y = p.beta / p.D := hk_diag
        simp_rw [hk_eq]
        exact (hasDerivAt_spaceDeriv hU₂ hu₂
          (hrect ⟨Ioo_subset_Icc_self hx₀_Ioo, ht₀_mem⟩)).const_mul _
      have hd3 : HasDerivAt (fun y ↦ ∫ σ in y..(l t₀), kx y σ * u_hat σ t₀)
          (-kx x₀ x₀ * u_hat x₀ t₀ + ∫ σ in x₀..(l t₀), kxx x₀ σ * u_hat σ t₀) x₀ :=
        intervalIntegral.hasDerivAt_integral_kernel_mul_lower
          hkx_cont.continuousOn hkxx_cont.continuousOn
          (fun z _ σ _ ↦ (hkx_dx z σ).hasDerivWithinAt)
          hu_slice (hl_maps ht₀_mem) hx₀_Ioo
      have hd4 : HasDerivAt (fun y ↦ dotProduct (deriv φ (y - l t₀)) (X_hat t₀))
          (dotProduct (deriv (deriv φ) (x₀ - l t₀)) (X_hat t₀)) x₀ :=
        hasDerivAt_dotProduct_phi_shift hdφ1 (X_hat t₀) (l t₀) x₀
      have htot := (((hd1.add hd2).sub hd3).sub hd4).congr_of_eventuallyEq hwx_ev
      have hderiv := htot.deriv
      change spaceDeriv2 w_hat x₀ t₀ = _ at hderiv
      linarith
    have hwt : timeDeriv w_hat x₀ t₀ =
        timeDeriv u_hat x₀ t₀ -
          (k x₀ (l t₀) * u_hat (l t₀) t₀ * l' t₀ +
            ∫ σ in x₀..(l t₀), k x₀ σ * timeDeriv u_hat σ t₀) -
          (-l' t₀ * dotProduct (deriv φ (x₀ - l t₀)) (X_hat t₀) +
            dotProduct (φ (x₀ - l t₀)) (X_hat' t₀)) := by
      have hd1 : HasDerivWithinAt (fun s ↦ u_hat x₀ s) (timeDeriv u_hat x₀ t₀) (Icc t₁ t₂) t₀ :=
        (hasDerivWithinAt_timeDeriv hU₂ hu₂
          (hrect ⟨Ioo_subset_Icc_self hx₀_Ioo, ht₀_mem⟩)).mono ht_sub
      have hd2 : HasDerivWithinAt (fun s ↦ ∫ σ in x₀..(l s), k x₀ σ * u_hat σ s)
          (k x₀ (l t₀) * u_hat (l t₀) t₀ * l' t₀ +
            ∫ σ in x₀..(l t₀), k x₀ σ * timeDeriv u_hat σ t₀) (Icc t₁ t₂) t₀ :=
        intervalIntegral.hasDerivWithinAt_integral_kernel_mul
          (hk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
          hu_rect hut_rect
          (fun σ hσ t ht ↦ (hasDerivWithinAt_timeDeriv hU₂ hu₂ (hrect ⟨hσ, ht⟩)).mono ht_sub)
          (Ioo_subset_Icc_self hx₀_Ioo) ht₀_mem
          (eventually_mem_nhdsWithin.mono fun _ ht ↦ hl_maps ht)
          ((hl_deriv t₀ ht₀).mono ht_sub)
      have hd3 : HasDerivWithinAt (fun s ↦ dotProduct (φ (x₀ - l s)) (X_hat s))
          (-l' t₀ * dotProduct (deriv φ (x₀ - l t₀)) (X_hat t₀) +
            dotProduct (φ (x₀ - l t₀)) (X_hat' t₀)) (Icc t₁ t₂) t₀ := by
        have hcomp_φ : HasDerivWithinAt (fun s ↦ φ (x₀ - l s))
            ((-l' t₀) • deriv φ (x₀ - l t₀)) (Icc t₁ t₂) t₀ := by
          have hs : HasDerivWithinAt (fun s : ℝ ↦ x₀ - l s) (-l' t₀) (Icc t₁ t₂) t₀ := by
            simpa using ((hl_deriv t₀ ht₀).mono ht_sub).const_sub x₀
          have hf : HasDerivAt φ (deriv φ (x₀ - l t₀)) (x₀ - l t₀) :=
            (hφ1.differentiable one_ne_zero (x₀ - l t₀)).hasDerivAt
          exact hf.scomp_hasDerivWithinAt t₀ hs
        have hX_s : HasDerivWithinAt X_hat (X_hat' t₀) (Icc t₁ t₂) t₀ :=
          (hode_h t₀ ht₀).mono ht_sub
        have hc : ∀ i : Fin 2, HasDerivWithinAt (fun s ↦ φ (x₀ - l s) i * X_hat s i)
            (((-l' t₀) • deriv φ (x₀ - l t₀)) i * X_hat t₀ i +
              φ (x₀ - l t₀) i * X_hat' t₀ i) (Icc t₁ t₂) t₀ := fun i ↦ by
          have hφi : HasDerivWithinAt (fun s ↦ φ (x₀ - l s) i)
              (((-l' t₀) • deriv φ (x₀ - l t₀)) i) (Icc t₁ t₂) t₀ := by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
                i).hasFDerivAt.comp_hasDerivWithinAt t₀ hcomp_φ
          have hXi : HasDerivWithinAt (fun s ↦ X_hat s i) (X_hat' t₀ i) (Icc t₁ t₂) t₀ := by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
                i).hasFDerivAt.comp_hasDerivWithinAt t₀ hX_s
          exact hφi.mul hXi
        have hsum : HasDerivWithinAt (fun s ↦ dotProduct (φ (x₀ - l s)) (X_hat s))
            ((((-l' t₀) • deriv φ (x₀ - l t₀)) 0 * X_hat t₀ 0 + φ (x₀ - l t₀) 0 * X_hat' t₀ 0) +
              (((-l' t₀) • deriv φ (x₀ - l t₀)) 1 * X_hat t₀ 1 + φ (x₀ - l t₀) 1 * X_hat' t₀ 1))
            (Icc t₁ t₂) t₀ := by
          simpa [dotProduct, Fin.sum_univ_two] using (hc 0).fun_add (hc 1)
        refine hsum.congr_deriv ?_
        simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        ring
      exact (((hd1.sub hd2).sub hd3).mono_of_mem_nhdsWithin ht_nhd).derivWithin
        (uniqueDiffOn_Ici 0 t₀ ht₀)
    have hsub_icc : uIcc x₀ (l t₀) ⊆ Icc A B :=
      uIcc_subset_Icc (Ioo_subset_Icc_self hx₀_Ioo) (Ioo_subset_Icc_self hlt₀_Ioo)
    have hsub_ioo : Ioo x₀ (l t₀) ⊆ Ioo A B :=
      Ioo_subset_Ioo hx₀_Ioo.1.le hlt₀_Ioo.2.le
    have hibp1 : (∫ y in x₀..(l t₀), k x₀ y * spaceDeriv u_hat y t₀) =
        k x₀ (l t₀) * u_hat (l t₀) t₀ - k x₀ x₀ * u_hat x₀ t₀ -
          ∫ y in x₀..(l t₀), (-kx x₀ y) * u_hat y t₀ :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        ((hk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mono hsub_icc)
        (hu_slice.mono hsub_icc)
        (fun y _ ↦ hk_dy x₀ y)
        (fun y hy ↦ by
          rw [min_eq_left hx₀_le, max_eq_right hx₀_le] at hy
          exact hasDerivAt_spaceDeriv hU₂ hu₂
            (hrect ⟨Ioo_subset_Icc_self (hsub_ioo hy), ht₀_mem⟩))
        (((hkx_cont.comp (continuous_const.prodMk continuous_id)).neg.continuousOn).mono
          hsub_icc).intervalIntegrable
        (hux_slice.mono hsub_icc).intervalIntegrable
    have hibp2_step1 : (∫ y in x₀..(l t₀), k x₀ y * spaceDeriv2 u_hat y t₀) =
        k x₀ (l t₀) * spaceDeriv u_hat (l t₀) t₀ - k x₀ x₀ * spaceDeriv u_hat x₀ t₀ -
          ∫ y in x₀..(l t₀), (-kx x₀ y) * spaceDeriv u_hat y t₀ :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        ((hk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mono hsub_icc)
        (hux_slice.mono hsub_icc)
        (fun y _ ↦ hk_dy x₀ y)
        (fun y hy ↦ by
          rw [min_eq_left hx₀_le, max_eq_right hx₀_le] at hy
          exact hasDerivAt_spaceDeriv2 hU₂ hux₂
            (hrect ⟨Ioo_subset_Icc_self (hsub_ioo hy), ht₀_mem⟩))
        (((hkx_cont.comp (continuous_const.prodMk continuous_id)).neg.continuousOn).mono
          hsub_icc).intervalIntegrable
        (huxx_slice.mono hsub_icc).intervalIntegrable
    have hibp2_step2 : (∫ y in x₀..(l t₀), (-kx x₀ y) * spaceDeriv u_hat y t₀) =
        (-kx x₀ (l t₀)) * u_hat (l t₀) t₀ - (-kx x₀ x₀) * u_hat x₀ t₀ -
          ∫ y in x₀..(l t₀), kxx x₀ y * u_hat y t₀ :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (((hkx_cont.comp (continuous_const.prodMk continuous_id)).neg.continuousOn).mono hsub_icc)
        (hu_slice.mono hsub_icc)
        (fun y _ ↦ ((hkx_dy x₀ y).neg).congr_deriv (by ring))
        (fun y hy ↦ by
          rw [min_eq_left hx₀_le, max_eq_right hx₀_le] at hy
          exact hasDerivAt_spaceDeriv hU₂ hu₂
            (hrect ⟨Ioo_subset_Icc_self (hsub_ioo hy), ht₀_mem⟩))
        (((hkxx_cont.comp (continuous_const.prodMk continuous_id)).continuousOn).mono
          hsub_icc).intervalIntegrable
        (hux_slice.mono hsub_icc).intervalIntegrable
    have h_ut_int : (∫ σ in x₀..(l t₀), k x₀ σ * timeDeriv u_hat σ t₀) =
        p.D * (∫ σ in x₀..(l t₀), k x₀ σ * spaceDeriv2 u_hat σ t₀) -
        p.a * (∫ σ in x₀..(l t₀), k x₀ σ * spaceDeriv u_hat σ t₀) -
        p.g * (∫ σ in x₀..(l t₀), k x₀ σ * u_hat σ t₀) +
        ∫ σ in x₀..(l t₀),
          k x₀ σ * p₁ σ (l t₀) * (y₁ t₀ - spaceDeriv u_hat (l t₀) t₀) := by
      have hcongr : (∫ σ in x₀..(l t₀), k x₀ σ * timeDeriv u_hat σ t₀) =
          ∫ σ in x₀..(l t₀),
            (p.D * (k x₀ σ * spaceDeriv2 u_hat σ t₀) - p.a * (k x₀ σ * spaceDeriv u_hat σ t₀) -
              p.g * (k x₀ σ * u_hat σ t₀) +
              k x₀ σ * p₁ σ (l t₀) * (y₁ t₀ - spaceDeriv u_hat (l t₀) t₀)) := by
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        have hσ_mem : (σ, t₀) ∈ movingDomain l := by
          rw [uIcc_of_le hx₀_le] at hσ
          exact ⟨ht₀, hx₀_nn.trans hσ.1, hσ.2⟩
        rw [hpde_h (σ, t₀) hσ_mem]
        ring
      have hi_k : ContinuousOn (fun σ ↦ k x₀ σ) (uIcc x₀ (l t₀)) :=
        (hk_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.mono hsub_icc
      have hi1 : IntervalIntegrable (fun σ ↦ p.D * (k x₀ σ * spaceDeriv2 u_hat σ t₀))
          volume x₀ (l t₀) :=
        ((hi_k.mul (huxx_slice.mono hsub_icc)).const_mul p.D).intervalIntegrable
      have hi2 : IntervalIntegrable (fun σ ↦ p.a * (k x₀ σ * spaceDeriv u_hat σ t₀))
          volume x₀ (l t₀) :=
        ((hi_k.mul (hux_slice.mono hsub_icc)).const_mul p.a).intervalIntegrable
      have hi3 : IntervalIntegrable (fun σ ↦ p.g * (k x₀ σ * u_hat σ t₀))
          volume x₀ (l t₀) :=
        ((hi_k.mul (hu_slice.mono hsub_icc)).const_mul p.g).intervalIntegrable
      have hi4 : IntervalIntegrable
          (fun σ ↦ k x₀ σ * p₁ σ (l t₀) * (y₁ t₀ - spaceDeriv u_hat (l t₀) t₀))
          volume x₀ (l t₀) := by
        have hp₁_sub : IntervalIntegrable (fun σ ↦ p₁ σ (l t₀)) volume x₀ (l t₀) :=
          (hp₁_int t₀ ht₀ (hx₀_nn.trans hx₀_le)).mono_set
            (uIcc_subset_uIcc
              (by rw [uIcc_of_le (hx₀_nn.trans hx₀_le)]; exact ⟨hx₀_nn, hx₀_le⟩)
              right_mem_uIcc)
        have hm := hp₁_sub.continuousOn_mul
          (hi_k.mul_const (y₁ t₀ - spaceDeriv u_hat (l t₀) t₀))
        refine ⟨hm.1.congr_fun (fun σ _ ↦ by ring) measurableSet_Ioc,
          hm.2.congr_fun (fun σ _ ↦ by ring) measurableSet_Ioc⟩
      rw [hcongr, intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
        intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have h_negkx_int : (∫ σ in x₀..(l t₀), (-kx x₀ σ) * u_hat σ t₀) =
        -∫ σ in x₀..(l t₀), kx x₀ σ * u_hat σ t₀ := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun σ _ ↦ by ring
    have hdot_X' : dotProduct (φ (x₀ - l t₀)) (X_hat' t₀) =
        dotProduct (φ (x₀ - l t₀)) (plantA p *ᵥ X_hat t₀) +
        spaceDeriv u_hat (l t₀) t₀ * dotProduct (φ (x₀ - l t₀)) (plantB p) +
        dotProduct (φ (x₀ - l t₀)) ((y₁ t₀ - spaceDeriv u_hat (l t₀) t₀) • plantB p) +
        dotProduct (φ (x₀ - l t₀))
          ((y₂ t₀ - dotProduct measC (X_hat t₀)) • observerGainVec l₁ l₂) := by
      simp only [X_hat', dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      ring
    have hk_L : k x₀ (l t₀) = -(1 / p.D) * dotProduct (φ (x₀ - l t₀)) (plantB p) := rfl
    have hkx_L : kx x₀ (l t₀) = -(1 / p.D) * dotProduct (deriv φ (x₀ - l t₀)) (plantB p) := rfl
    have hB_dot : dotProduct (deriv φ (x₀ - l t₀) - (p.a / p.D) • φ (x₀ - l t₀)) (plantB p) =
        dotProduct (deriv φ (x₀ - l t₀)) (plantB p) -
          (p.a / p.D) * dotProduct (φ (x₀ - l t₀)) (plantB p) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      ring
    rw [hwt, h_ut_int, hibp2_step1, hibp2_step2, hibp1, h_negkx_int,
      hpde_h (x₀, t₀) ⟨ht₀, hx₀_nn, hx₀_le⟩, hbcL_h t₀ ht₀,
      hspace1 ht₀ hx₀_nn hx₀_le, hwxx, hdot_X', hB_dot, hk_L, hkx_L]
    dsimp only [w_hat]
    field_simp [hD]
    ring

/-- Guarded derivation of `IsControllerTargetSolGuarded` from `IsObserverSol` under
`controllerBkstFwd`, without requiring `0 ≤ l t` globally. -/
theorem isControllerTargetSol_guarded (p : AxonParams)
    {u u_hat : ℝ → ℝ → ℝ} {X X_hat : ℝ → Fin 2 → ℝ} {l l' : ℝ → ℝ} {p₁ : ℝ → ℝ → ℝ}
    {k₁ k₂ l₁ l₂ gamma₂ : ℝ} {V_t : Set ℝ} (hV_t : IsOpen V_t)
    (hl_V : ∀ t ≥ 0, 0 ≤ l t → t ∈ V_t)
    (hu_hat : IsObserverSol p u_hat X_hat l
      (outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l)
      p₁ l₁ l₂ (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)))
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hu_diff : ∀ t ≥ 0, 0 ≤ l t → DifferentiableAt ℝ (fun x ↦ u x t) (l t))
    (hy₁_cont : ContinuousOn (fun t ↦ spaceDeriv u (l t) t) (V_t ∩ Set.Ici 0))
    (hX_cont : ContinuousOn X (Set.Ici 0))
    (hp₁_int : ∀ t ≥ 0, 0 ≤ l t → IntervalIntegrable (fun x ↦ p₁ x (l t)) volume 0 (l t)) :
    IsControllerTargetSolGuarded p (controllerBkstFwd p k₁ k₂ l u_hat X_hat) X_hat
      (fun x t ↦ u x t - u_hat x t) (fun t ↦ X t - X_hat t) l l'
      (controllerKernelKCorrected p k₁ k₂) p₁ (controllerPhiCorrected p k₁ k₂)
      k₁ k₂ l₁ l₂ gamma₂ := by
  have hy₂_cont : ContinuousOn (fun t ↦ dotProduct measC (X t)) (V_t ∩ Set.Ici 0) := by
    have hXc : ContinuousOn X (V_t ∩ Set.Ici 0) := hX_cont.mono Set.inter_subset_right
    simp only [dotProduct, Fin.sum_univ_two]
    exact (continuousOn_const.mul ((continuousOn_pi.mp hXc) 0)).add
      (continuousOn_const.mul ((continuousOn_pi.mp hXc) 1))
  have hgen := general_controllerBkst_pde_identity_guarded p
    (contDiff_controllerPhiCorrected p k₁ k₂) (controllerPhiCorrected_zero p k₁ k₂)
    hV_t hl_V hu_hat hl_deriv hl'_cont hy₁_cont hy₂_cont hp₁_int
  have hw_pt : ∀ x t, ((u_hat x t - ∫ y in x..l t,
      (-(1 / p.D) * dotProduct (controllerPhiCorrected p k₁ k₂ (x - y)) (plantB p)) * u_hat y t) -
      dotProduct (controllerPhiCorrected p k₁ k₂ (x - l t)) (X_hat t)) =
      controllerBkstFwd p k₁ k₂ l u_hat X_hat x t := fun x t ↦ by
    rw [controllerBkstFwd_apply]
    simp_rw [controllerKernelKCorrected_apply]
  have hw_eq : (fun x t ↦ (u_hat x t - ∫ y in x..l t,
      (-(1 / p.D) * dotProduct (controllerPhiCorrected p k₁ k₂ (x - y)) (plantB p)) * u_hat y t) -
      dotProduct (controllerPhiCorrected p k₁ k₂ (x - l t)) (X_hat t)) =
      controllerBkstFwd p k₁ k₂ l u_hat X_hat :=
    funext fun x ↦ funext fun t ↦ hw_pt x t
  dsimp only at hgen
  simp_rw [hw_eq, hw_pt] at hgen
  have hu_hat_diff : ∀ t ≥ 0, 0 ≤ l t → DifferentiableAt ℝ (fun x ↦ u_hat x t) (l t) := by
    intro t ht hl0
    rcases hu_hat.1 with ⟨U₂, hU₂, hlU₂, hu₂, _⟩
    exact (hasDerivAt_spaceDeriv hU₂ hu₂
      ⟨hlU₂ ⟨ht, hl0, le_rfl⟩, trivial, ht⟩).differentiableAt
  have hsd_tilde : ∀ t ≥ 0, 0 ≤ l t →
      spaceDeriv (fun x s ↦ u x s - u_hat x s) (l t) t =
        spaceDeriv u (l t) t - spaceDeriv u_hat (l t) t := fun t ht hl0 ↦
    ((hu_diff t ht hl0).hasDerivAt.sub (hu_hat_diff t ht hl0).hasDerivAt).deriv
  have hmeas_tilde : ∀ t : ℝ,
      dotProduct measC (X t - X_hat t) = dotProduct measC (X t) - dotProduct measC (X_hat t) := by
    intro t; simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two]; ring
  have hD : p.D ≠ 0 := p.hD.ne'
  have hHB : dotProduct (plantH p) (plantB p) = -p.beta := by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨hgen.1, ?_, hgen.2.1, hgen.2.2.1, ?_⟩
  · intro p₀ hp₀
    have hl0 : 0 ≤ l p₀.2 := hp₀.2.1.trans hp₀.2.2
    have hpde := hgen.2.2.2.2 p₀ hp₀
    have hode := controllerPhiCorrected_ode p k₁ k₂ (p₀.1 - l p₀.2) (X_hat p₀.2)
    rw [hsd_tilde p₀.2 hp₀.1 hl0, hmeas_tilde p₀.2]
    simp_rw [controllerKernelKCorrected_apply]
    linarith [hode]
  · intro t ht hl0
    have hode_h := hu_hat.2.2.2.2 t ht
    have hwxL := hgen.2.2.2.1 t ht hl0
    rw [deriv_controllerPhiCorrected_zero] at hwxL
    have heq : plantA p *ᵥ X_hat t + spaceDeriv u (l t) t • plantB p +
        (dotProduct measC (X t) - dotProduct measC (X_hat t)) • observerGainVec l₁ l₂ =
        closedLoopMat p k₁ k₂ *ᵥ X_hat t +
          spaceDeriv (controllerBkstFwd p k₁ k₂ l u_hat X_hat) (l t) t • plantB p +
          spaceDeriv (fun x s ↦ u x s - u_hat x s) (l t) t • plantB p +
          dotProduct measC (X t - X_hat t) • observerGainVec l₁ l₂ := by
      rw [hsd_tilde t ht hl0, hmeas_tilde t, hwxL, hHB, closedLoopMat_def]
      ext i
      fin_cases i
      · simp [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
        field_simp [hD]; ring
      · simp [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
    exact hode_h.congr_deriv heq

/-- Derivation of the closed-loop observer target system `IsControllerTargetSol`
(`\eqref{eqn:targetwhat-t}`–`\eqref{eqn:whbound2}`) from `IsObserverSol` under the direct
controller backstepping transformation `controllerBkstFwd`. -/
theorem isControllerTargetSol_of_isObserverSol (p : AxonParams)
    {u u_hat : ℝ → ℝ → ℝ} {X X_hat : ℝ → Fin 2 → ℝ} {l l' : ℝ → ℝ} {p₁ : ℝ → ℝ → ℝ}
    {k₁ k₂ l₁ l₂ gamma₂ : ℝ}
    (hu_hat : IsObserverSol p u_hat X_hat l
      (outputFeedbackControlCorrected p k₁ k₂ gamma₂ u_hat X_hat l)
      p₁ l₁ l₂ (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)))
    (hl_deriv : ∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t)
    (hl'_cont : ContinuousOn l' (Set.Ici 0))
    (hl_nonneg : ∀ t ≥ 0, 0 ≤ l t)
    (hu_diff : ∀ t ≥ 0, DifferentiableAt ℝ (fun x ↦ u x t) (l t))
    (hy₁_cont : ContinuousOn (fun t ↦ spaceDeriv u (l t) t) (Set.Ici 0))
    (hX_cont : ContinuousOn X (Set.Ici 0))
    (hp₁_int : ∀ t ≥ 0, IntervalIntegrable (fun x ↦ p₁ x (l t)) volume 0 (l t)) :
    IsControllerTargetSol p (controllerBkstFwd p k₁ k₂ l u_hat X_hat) X_hat
      (fun x t ↦ u x t - u_hat x t) (fun t ↦ X t - X_hat t) l l'
      (controllerKernelKCorrected p k₁ k₂) p₁ (controllerPhiCorrected p k₁ k₂)
      k₁ k₂ l₁ l₂ gamma₂ := by
  have hg := isControllerTargetSol_guarded p isOpen_univ (fun _ _ _ ↦ trivial) hu_hat
    hl_deriv hl'_cont (fun t ht _ ↦ hu_diff t ht) (hy₁_cont.mono Set.inter_subset_right)
    hX_cont (fun t ht _ ↦ hp₁_int t ht)
  exact ⟨hg.1, hg.2.1, fun t ht ↦ hg.2.2.1 t ht (hl_nonneg t ht), hg.2.2.2.1,
    fun t ht ↦ hg.2.2.2.2 t ht (hl_nonneg t ht)⟩

end ControllerTargetDerivation

/-! ### 3. Two-Sided Spatial `H¹` + Euclidean `|X_hat|²` Norm Equivalence -/

section ControllerSpatialH1Equivalence

private lemma contDiffOn_volterra_add_dotProduct_Icc
    {K Kx : ℝ → ℝ → ℝ} {φ : ℝ → Fin 2 → ℝ} {f : ℝ → ℝ} {X : Fin 2 → ℝ} {L : ℝ}
    (hL_pos : 0 < L)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 L ×ˢ Icc 0 L))
    (hKx_cont : ContinuousOn (Function.uncurry Kx) (Icc 0 L ×ˢ Icc 0 L))
    (hK_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ K z y) (Kx x y) (Icc 0 L) x)
    (hφ : ContDiff ℝ 1 φ)
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    ContDiffOn ℝ 1 (fun x ↦ f x + (∫ y in x..L, K x y * f y) + dotProduct (φ (x - L)) X)
      (Icc 0 L) := by
  have hv := contDiffOn_volterra_shift_Icc hL_pos.le hK_cont hKx_cont hK_deriv hf
  have harg : ContDiff ℝ 1 (fun x : ℝ ↦ x - L) := contDiff_id.sub contDiff_const
  have hw : ContDiff ℝ 1 (fun x ↦ dotProduct (φ (x - L)) X) := by
    have heq : (fun x ↦ dotProduct (φ (x - L)) X) =
        fun x ↦ φ (x - L) 0 * X 0 + φ (x - L) 1 * X 1 := by
      ext x; simp [dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact (((contDiff_pi.mp hφ 0).comp harg).mul contDiff_const).add
      (((contDiff_pi.mp hφ 1).comp harg).mul contDiff_const)
  exact hv.add hw.contDiffOn

private lemma spatialH1NormSq_volterra_add_dotProduct_le
    {K Kx : ℝ → ℝ → ℝ} {φ : ℝ → Fin 2 → ℝ} {f : ℝ → ℝ} {X : Fin 2 → ℝ} {L l_bar M : ℝ}
    (hL0 : 0 ≤ L) (hL_le : L ≤ l_bar)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 L ×ˢ Icc 0 L))
    (hKx_cont : ContinuousOn (Function.uncurry Kx) (Icc 0 L ×ˢ Icc 0 L))
    (hK_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ K z y) (Kx x y) (Icc 0 L) x)
    (hK_le : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |K x y| ≤ M)
    (hKx_le : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |Kx x y| ≤ M)
    (hφ : ContDiff ℝ 2 φ)
    (hφ_le : ∀ ξ ∈ Icc (-l_bar) l_bar, ∀ i : Fin 2, |φ ξ i| ≤ M ∧ |deriv φ ξ i| ≤ M)
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) :
    spatialH1NormSq (fun x ↦ f x + (∫ y in x..L, K x y * f y) + dotProduct (φ (x - L)) X) L +
        (∑ i : Fin 2, X i ^ 2) ≤
      (2 * (6 + 9 * M ^ 2 * (1 + l_bar ^ 2)) + 8 * M ^ 2 * l_bar + 1) *
        (spatialH1NormSq f L + (∑ i : Fin 2, X i ^ 2)) := by
  by_cases hL_eq : L = 0
  · subst hL_eq
    simp only [spatialH1NormSq_zero, zero_add]
    have hX_nn : 0 ≤ ∑ i : Fin 2, X i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : 0 ≤ M ^ 2 * (1 + l_bar ^ 2) := by positivity
    have h2 : 0 ≤ M ^ 2 * l_bar := mul_nonneg (sq_nonneg M) (hL0.trans hL_le)
    nlinarith
  have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL_eq)
  have hIcc_eq : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL0
  let v : ℝ → ℝ := fun x ↦ f x + ∫ y in x..L, K x y * f y
  let w : ℝ → ℝ := fun x ↦ dotProduct (φ (x - L)) X
  have hv_cd : ContDiffOn ℝ 1 v (Icc 0 L) :=
    contDiffOn_volterra_shift_Icc hL0 hK_cont hKx_cont hK_deriv hf
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hw_cd : ContDiff ℝ 1 w := by
    have harg : ContDiff ℝ 1 (fun x : ℝ ↦ x - L) := contDiff_id.sub contDiff_const
    have heq : w = fun x ↦ φ (x - L) 0 * X 0 + φ (x - L) 1 * X 1 := by
      ext x; simp [w, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact (((contDiff_pi.mp hφ1 0).comp harg).mul contDiff_const).add
      (((contDiff_pi.mp hφ1 1).comp harg).mul contDiff_const)
  have hvw_le : spatialH1NormSq (fun x ↦ v x + w x) L ≤
      2 * spatialH1NormSq v L + 2 * spatialH1NormSq w L := by
    have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp [measure_singleton])
    have haeL : ∀ᵐ x ∂volume, x ≠ L := mem_ae_iff.mpr (by simp [measure_singleton])
    have hvw_cd : ContDiffOn ℝ 1 (fun x ↦ v x + w x) (Icc 0 L) :=
      contDiffOn_volterra_add_dotProduct_Icc hL_pos hK_cont hKx_cont hK_deriv hφ1 hf
    have hsp_eq : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g (Icc 0 L) →
        spatialH1NormSq g L = ∫ x in (0 : ℝ)..L, (g x ^ 2 + derivWithin g (Icc 0 L) x ^ 2) := by
      intro g hg
      rw [spatialH1NormSq_def]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae0, haeL] with x hx0 hxL hx
      rw [uIoc_of_le hL0] at hx
      have hx_ioo : x ∈ Ioo 0 L := ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
      have hd_eq : deriv g x = derivWithin g (Icc 0 L) x :=
        (((hg.differentiableOn one_ne_zero x
          (Ioo_subset_Icc_self hx_ioo)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).deriv
      rw [hd_eq]
    have hdv_w_cont : ContinuousOn (derivWithin v (Icc 0 L)) (Icc 0 L) :=
      (((show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) v (Icc 0 L) from hv_cd)).derivWithin
        (uniqueDiffOn_Icc hL_pos) (le_refl _)).continuousOn
    have hdvw_w_cont : ContinuousOn (derivWithin (fun x ↦ v x + w x) (Icc 0 L)) (Icc 0 L) :=
      (((show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (fun x ↦ v x + w x) (Icc 0 L) from
        hvw_cd)).derivWithin (uniqueDiffOn_Icc hL_pos) (le_refl _)).continuousOn
    have hdw_cont : Continuous (deriv w) :=
      ((show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) w from hw_cd)).deriv'.continuous
    have hv_int : IntervalIntegrable (fun x ↦ v x ^ 2 + derivWithin v (Icc 0 L) x ^ 2) volume 0 L :=
      ((hv_cd.continuousOn.pow 2).add (hdv_w_cont.pow 2)).intervalIntegrable_of_Icc hL0
    have hw_int : IntervalIntegrable (fun x ↦ w x ^ 2 + deriv w x ^ 2) volume 0 L :=
      ((hw_cd.continuous.pow 2).add (hdw_cont.pow 2)).intervalIntegrable 0 L
    have hsum_int : IntervalIntegrable
        (fun x ↦ (v x + w x) ^ 2 + derivWithin (fun y ↦ v y + w y) (Icc 0 L) x ^ 2) volume 0 L :=
      (((hv_cd.continuousOn.add hw_cd.continuous.continuousOn).pow 2).add
        (hdvw_w_cont.pow 2)).intervalIntegrable_of_Icc hL0
    rw [hsp_eq hvw_cd, hsp_eq hv_cd, spatialH1NormSq_def]
    have hmono := intervalIntegral.integral_mono_on hL0 hsum_int
      ((hv_int.const_mul 2).add (hw_int.const_mul 2)) fun x hx ↦ by
        have hdv : HasDerivWithinAt v (derivWithin v (Icc 0 L) x) (Icc 0 L) x :=
          (hv_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
        have hdw : HasDerivWithinAt w (deriv w x) (Icc 0 L) x :=
          (hw_cd.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
        have hd_sum : derivWithin (fun y ↦ v y + w y) (Icc 0 L) x =
            derivWithin v (Icc 0 L) x + deriv w x :=
          (hdv.fun_add hdw).derivWithin (uniqueDiffOn_Icc hL_pos x hx)
        rw [hd_sum]
        nlinarith [sq_nonneg (v x - w x), sq_nonneg (derivWithin v (Icc 0 L) x - deriv w x)]
    rw [intervalIntegral.integral_add (hv_int.const_mul 2) (hw_int.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hv_bound := volterra_shift_spatialH1NormSq_le hL0 hL_le hK_cont hKx_cont hK_deriv
    hK_le hKx_le hf
  have hw_bound : spatialH1NormSq w L ≤ 4 * M ^ 2 * l_bar * ∑ i : Fin 2, X i ^ 2 := by
    rw [spatialH1NormSq_def]
    have hdw_eq : ∀ x : ℝ, deriv w x = dotProduct (deriv φ (x - L)) X := fun x ↦
      (hasDerivAt_dotProduct_phi_shift hφ1 X L x).deriv
    have hdw_cont : Continuous (deriv w) :=
      ((show ContDiff ℝ ((0 : WithTop ℕ∞) + 1) w from hw_cd)).deriv'.continuous
    have hw_int : IntervalIntegrable (fun x ↦ w x ^ 2 + deriv w x ^ 2) volume 0 L :=
      ((hw_cd.continuous.pow 2).add (hdw_cont.pow 2)).intervalIntegrable 0 L
    have hpt : ∀ x ∈ Icc 0 L, w x ^ 2 + deriv w x ^ 2 ≤ 4 * M ^ 2 * ∑ i : Fin 2, X i ^ 2 := by
      intro x hx
      have hmem : x - L ∈ Icc (-l_bar) l_bar :=
        ⟨by linarith [hx.1, hx.2, hL_le], by linarith [hx.2, hL0, hL_le]⟩
      have h0 := hφ_le (x - L) hmem 0
      have h1 := hφ_le (x - L) hmem 1
      have hw_sq : w x ^ 2 ≤ 2 * M ^ 2 * ∑ i : Fin 2, X i ^ 2 := by
        dsimp only [w]
        simp only [dotProduct, Fin.sum_univ_two]
        have ha : φ (x - L) 0 ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0.1 2
        have hb : φ (x - L) 1 ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.1 2
        nlinarith [sq_nonneg (φ (x - L) 0 * X 0 - φ (x - L) 1 * X 1),
          sq_nonneg (X 0), sq_nonneg (X 1)]
      have hdw_sq : deriv w x ^ 2 ≤ 2 * M ^ 2 * ∑ i : Fin 2, X i ^ 2 := by
        rw [hdw_eq x]
        simp only [dotProduct, Fin.sum_univ_two]
        have ha : deriv φ (x - L) 0 ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0.2 2
        have hb : deriv φ (x - L) 1 ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.2 2
        nlinarith [sq_nonneg (deriv φ (x - L) 0 * X 0 - deriv φ (x - L) 1 * X 1),
          sq_nonneg (X 0), sq_nonneg (X 1)]
      linarith
    have hmono := intervalIntegral.integral_mono_on hL0 hw_int intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hL_mul : L * (4 * M ^ 2 * ∑ i : Fin 2, X i ^ 2) ≤
        4 * M ^ 2 * l_bar * ∑ i : Fin 2, X i ^ 2 := by
      have hnn : 0 ≤ 4 * M ^ 2 * ∑ i : Fin 2, X i ^ 2 := by
        have hX_nn : 0 ≤ ∑ i : Fin 2, X i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        positivity
      exact (mul_le_mul_of_nonneg_right hL_le hnn).trans_eq (by ring)
    exact hmono.trans hL_mul
  have hX_nn : 0 ≤ ∑ i : Fin 2, X i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH1_nn : 0 ≤ spatialH1NormSq f L := spatialH1NormSq_nonneg hL0
  have hcoeff1 : 2 * (6 + 9 * M ^ 2 * (1 + l_bar ^ 2)) ≤
      2 * (6 + 9 * M ^ 2 * (1 + l_bar ^ 2)) + 8 * M ^ 2 * l_bar + 1 := by
    have : 0 ≤ l_bar := hL0.trans hL_le
    nlinarith [sq_nonneg M]
  have hcoeff2 : 2 * (4 * M ^ 2 * l_bar) + 1 ≤
      2 * (6 + 9 * M ^ 2 * (1 + l_bar ^ 2)) + 8 * M ^ 2 * l_bar + 1 := by
    nlinarith [sq_nonneg M, sq_nonneg l_bar]
  nlinarith

/-- Two-sided spatial `H¹` + Euclidean `|X_hat|²` norm equivalence between `(u_hat, X_hat)` and
`(w_hat, X_hat)` on `[0, l t]` for `0 ≤ l t ≤ l_bar`. -/
theorem controller_spatialH1NormSq_equiv (p : AxonParams) (k₁ k₂ l_bar : ℝ) :
    ∃ C_fwd C_inv : ℝ, 0 < C_fwd ∧ 0 < C_inv ∧
      ∀ {l : ℝ → ℝ} {u_hat : ℝ → ℝ → ℝ} {X_hat : ℝ → Fin 2 → ℝ} {t : ℝ},
        0 ≤ l t → l t ≤ l_bar →
        ContDiffOn ℝ 1 (fun x ↦ u_hat x t) (Icc 0 (l t)) →
        spatialH1NormSq (fun x ↦ controllerBkstFwd p k₁ k₂ l u_hat X_hat x t) (l t) +
            (∑ i : Fin 2, X_hat t i ^ 2) ≤
          C_fwd * (spatialH1NormSq (fun x ↦ u_hat x t) (l t) +
            (∑ i : Fin 2, X_hat t i ^ 2)) ∧
        spatialH1NormSq (fun x ↦ u_hat x t) (l t) +
            (∑ i : Fin 2, X_hat t i ^ 2) ≤
          C_inv * (spatialH1NormSq (fun x ↦ controllerBkstFwd p k₁ k₂ l u_hat X_hat x t) (l t) +
            (∑ i : Fin 2, X_hat t i ^ 2)) := by
  by_cases hl : 0 ≤ l_bar
  swap
  · push Not at hl
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro l _ _ t hl0 hl_le _
    linarith
  obtain ⟨M, hM, hbox_k, hbox_φ⟩ := controllerKernel_box_bounds p k₁ k₂ l_bar
  set C : ℝ := 2 * (6 + 9 * M ^ 2 * (1 + l_bar ^ 2)) + 8 * M ^ 2 * l_bar + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, C, hC_pos, hC_pos, ?_⟩
  intro l u_hat X_hat t hl0 hl_le hu
  set L : ℝ := l t
  by_cases hL_eq : L = 0
  · simp only [L, hL_eq, spatialH1NormSq_zero, zero_add]
    have hX_nn : 0 ≤ ∑ i : Fin 2, X_hat t i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hC1 : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg M]
    exact ⟨by nlinarith, by nlinarith⟩
  have hL_pos : 0 < L := lt_of_le_of_ne hl0 (Ne.symm hL_eq)
  have hsub : Icc 0 L ×ˢ Icc 0 L ⊆ Icc 0 l_bar ×ˢ Icc 0 l_bar :=
    prod_mono (Icc_subset_Icc_right hl_le) (Icc_subset_Icc_right hl_le)
  let k := controllerKernelKCorrected p k₁ k₂
  let q := controllerKernelQ p k₁ k₂
  let φ := controllerPhiCorrected p k₁ k₂
  let ψ := controllerVarphi p k₁ k₂
  have hk2 : ContDiff ℝ 2 (Function.uncurry k) := contDiff_controllerKernelKCorrected p k₁ k₂
  have hq2 : ContDiff ℝ 2 (Function.uncurry q) := contDiff_controllerKernelQ p k₁ k₂
  have hk1 : ContDiff ℝ 1 (Function.uncurry k) := hk2.of_le (by norm_num)
  have hq1 : ContDiff ℝ 1 (Function.uncurry q) := hq2.of_le (by norm_num)
  have hkx1 : ContDiff ℝ 1 (partialFst (Function.uncurry k)) :=
    contDiffOn_univ.mp (hk2.contDiffOn.partialFst isOpen_univ)
  have hqx1 : ContDiff ℝ 1 (partialFst (Function.uncurry q)) :=
    contDiffOn_univ.mp (hq2.contDiffOn.partialFst isOpen_univ)
  have hk_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ -k z y) (-partialFst (Function.uncurry k) (x, y)) (Icc 0 L) x :=
    fun x _ y _ ↦
      ((hk1.differentiable one_ne_zero (x, y)).hasFDerivAt.hasDerivAt_fst.neg.congr_deriv
        (by rw [(hk1.differentiable one_ne_zero
          (x, y)).hasFDerivAt.partialFst_eq])).hasDerivWithinAt
  have hq_deriv : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      HasDerivWithinAt (fun z ↦ q z y) (partialFst (Function.uncurry q) (x, y)) (Icc 0 L) x :=
    fun x _ y _ ↦
      ((hq1.differentiable one_ne_zero (x, y)).hasFDerivAt.hasDerivAt_fst.congr_deriv
        (by rw [(hq1.differentiable one_ne_zero
          (x, y)).hasFDerivAt.partialFst_eq])).hasDerivWithinAt
  have hfwd_eq : (fun x ↦ controllerBkstFwd p k₁ k₂ l u_hat X_hat x t) =
      fun x ↦ u_hat x t + (∫ y in x..L, (-k x y) * u_hat y t) +
        dotProduct (φ (x - L)) (fun i ↦ -X_hat t i) := by
    ext x; rw [controllerBkstFwd_apply]; simp_rw [neg_mul, intervalIntegral.integral_neg]
    dsimp only [φ, k, L]; simp only [dotProduct, Fin.sum_univ_two, ← sub_eq_add_neg]; ring
  have hX_neg_sq : (∑ i : Fin 2, (-X_hat t i) ^ 2) = ∑ i : Fin 2, X_hat t i ^ 2 := by
    simp only [Fin.sum_univ_two, neg_sq]
  have hfwd : spatialH1NormSq (fun x ↦ controllerBkstFwd p k₁ k₂ l u_hat X_hat x t) L +
      (∑ i : Fin 2, X_hat t i ^ 2) ≤
      C * (spatialH1NormSq (fun x ↦ u_hat x t) L + (∑ i : Fin 2, X_hat t i ^ 2)) := by
    rw [hfwd_eq, ← hX_neg_sq]
    exact spatialH1NormSq_volterra_add_dotProduct_le hl0 hl_le
      hk1.continuous.continuousOn.neg
      (hkx1.continuous.continuousOn.neg.congr fun r _ ↦ rfl)
      hk_deriv
      (fun x hx y hy ↦ by rw [abs_neg]; exact (hbox_k (x, y) (hsub ⟨hx, hy⟩)).1)
      (fun x hx y hy ↦ by rw [abs_neg]; exact (hbox_k (x, y) (hsub ⟨hx, hy⟩)).2.1)
      (contDiff_controllerPhiCorrected p k₁ k₂)
      (fun ξ hξ i ↦ ⟨(hbox_φ ξ hξ i).1, (hbox_φ ξ hξ i).2.1⟩)
      hu
  refine ⟨hfwd, ?_⟩
  set w_hat := controllerBkstFwd p k₁ k₂ l u_hat X_hat
  have hw_cd : ContDiffOn ℝ 1 (fun x ↦ w_hat x t) (Icc 0 L) := by
    rw [hfwd_eq]
    exact contDiffOn_volterra_add_dotProduct_Icc hL_pos
      hk1.continuous.continuousOn.neg
      (hkx1.continuous.continuousOn.neg.congr fun r _ ↦ rfl)
      hk_deriv
      ((contDiff_controllerPhiCorrected p k₁ k₂).of_le (by norm_num))
      hu
  have hinv_eq : (fun x ↦ controllerBkstInv p k₁ k₂ l w_hat X_hat x t) =
      fun x ↦ w_hat x t + (∫ y in x..L, q x y * w_hat y t) + dotProduct (ψ (x - L)) (X_hat t) := by
    ext x; rw [controllerBkstInv_apply]
  have hinv : spatialH1NormSq (fun x ↦ controllerBkstInv p k₁ k₂ l w_hat X_hat x t) L +
      (∑ i : Fin 2, X_hat t i ^ 2) ≤
      C * (spatialH1NormSq (fun x ↦ w_hat x t) L + (∑ i : Fin 2, X_hat t i ^ 2)) := by
    rw [hinv_eq]
    exact spatialH1NormSq_volterra_add_dotProduct_le hl0 hl_le
      hq1.continuous.continuousOn
      (hqx1.continuous.continuousOn.congr fun r _ ↦ rfl)
      hq_deriv
      (fun x hx y hy ↦ (hbox_k (x, y) (hsub ⟨hx, hy⟩)).2.2.2.2.1)
      (fun x hx y hy ↦ (hbox_k (x, y) (hsub ⟨hx, hy⟩)).2.2.2.2.2.1)
      (contDiff_controllerVarphi p k₁ k₂)
      (fun ξ hξ i ↦ ⟨(hbox_φ ξ hξ i).2.2.2.1, (hbox_φ ξ hξ i).2.2.2.2⟩)
      hw_cd
  have hcongr : spatialH1NormSq (fun x ↦ controllerBkstInv p k₁ k₂ l w_hat X_hat x t) L =
      spatialH1NormSq (fun x ↦ u_hat x t) L := by
    rw [spatialH1NormSq_def, spatialH1NormSq_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := mem_ae_iff.mpr (by simp [measure_singleton])
    have haeL : ∀ᵐ x ∂volume, x ≠ L := mem_ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hae0, haeL] with x hx0 hxL hx
    have hx_ioo : x ∈ Ioo 0 L := by
      rw [uIoc_of_le hl0] at hx
      exact ⟨lt_of_le_of_ne hx.1.le (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
    have hx_icc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx_ioo
    have hu_eq : ∀ y ∈ Icc 0 L, controllerBkstInv p k₁ k₂ l w_hat X_hat y t = u_hat y t :=
      fun y hy ↦ controllerBkstInv_controllerBkstFwd p k₁ k₂
        (hu.continuousOn.mono (uIcc_subset_Icc hy ⟨hl0, le_rfl⟩))
    have hd_eq : deriv (fun y ↦ controllerBkstInv p k₁ k₂ l w_hat X_hat y t) x =
        deriv (fun y ↦ u_hat y t) x := by
      have hnhd : Icc 0 L ∈ 𝓝 x := Icc_mem_nhds hx_ioo.1 hx_ioo.2
      exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem hnhd hu_eq)
    rw [hu_eq x hx_icc, hd_eq]
  rwa [hcongr] at hinv

end ControllerSpatialH1Equivalence

end Papers.arxiv_2203_16733
