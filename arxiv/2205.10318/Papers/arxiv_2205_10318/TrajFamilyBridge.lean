module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ryan, "When action is not least for
   systems with action-dependent Lagrangians", arXiv:2205.10318,
   https://arxiv.org/abs/2205.10318, DOI: https://doi.org/10.1063/5.0099612. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10318.Defs
public import Papers.arxiv_2205_10318.Variations
public import Papers.arxiv_2205_10318.EigenvalueAnalysis

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Local Herglotz Action Families and 1D Trajectory-Family Jacobi Bridge

Existence of `C¹` Herglotz action families along smooth 1D trajectory variations and the rigorous
Jacobi Sturm–Liouville bridge from Joseph Ryan, *"When action is not
least for systems with action-dependent Lagrangians"* (`arXiv:2205.10318`), proved under standard
Lean axioms:

* `exists_herglotzAction_of_trajFamily`: given a `C²` trajectory family `X(v, t)` with an action
  solution `S₀` at `v₀`, produces a local `C¹` Herglotz action family `S(v, t)` for
  `v ∈ (v₀ - δ₁, v₀ + δ₁)` using smooth bump cutoffs and `ODE.nonautFlow`.
* `herglotz1D_trajFamily_jacobi_bridge`: proves that the velocity variation
  `w(t) = (∂X / ∂v)(v₀, t)` gauge-transforms via `η_w = paperGaugeEta L (X v₀) S₀ tf w` to a
  Sturm–Liouville solution `ODE.IsSturmLiouvilleSolOn P (Q' - R) η_w (P * η_w') (Icc 0 tf)`
  with `η_w 0 = 0`, `u₁ 0 = P 0 * (∂/∂v)|_{v=v₀} (D_{[0,tf]} (X v) 0)`, and `η_w t = 0 ↔ w t = 0`.

## Main declarations

* `Papers.arxiv_2205_10318.exists_herglotzAction_of_trajFamily`
* `Papers.arxiv_2205_10318.herglotz1D_trajFamily_jacobi_bridge`

## Source correspondence

Read against `aiptemplate.tex` (`arXiv:2205.10318`), lines
214–220 and 336–342.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_10318

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
  Variational
open scoped ContDiff Gradient Interval InnerProductSpace Topology

/-! ### 1. Calculus, Mixed-Partial, and Cut-Off ODE Flow Helpers -/

section BridgeHelpers

private lemma hasDerivWithinAt_exp_integral {B : ℝ → ℝ} {tf c : ℝ}
    (hB : ContinuousOn B (Icc 0 tf)) {t : ℝ} (ht : t ∈ Icc 0 tf) :
    HasDerivWithinAt (fun u ↦ Real.exp (c * ∫ s in (0 : ℝ)..u, B s))
      (c * B t * Real.exp (c * ∫ s in (0 : ℝ)..t, B s)) (Icc 0 tf) t := by
  have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
  have hprim : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, B s) (B t) (Icc 0 tf) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hB.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hB.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hB t ht)
  exact ((hprim.const_mul c).exp).congr_deriv (by ring)

private lemma herglotzP_eq_1D (L : ℝ × ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ × ℝ) (w₁ w₂ : ℝ) :
    herglotzP L z w₁ w₂ =
      deriv (fun v ↦ deriv (fun v' ↦ L (z.1, z.2.1, v', z.2.2.2)) v) z.2.2.1 * w₁ * w₂ := by
  rw [herglotzP_def, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_succ,
    iteratedDeriv_one, smul_eq_mul]; ring

private lemma herglotzR0_eq_1D {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 2 L) (z : ℝ × ℝ × ℝ × ℝ)
    (u w : ℝ) :
    herglotzR0 L z u w = (deriv (fun q ↦ deriv (fun q' ↦ L (z.1, q', z.2.2.1, z.2.2.2)) q) z.2.1 +
      2 * deriv (fun q ↦ herglotzDerivS L (z.1, q, z.2.2.1, z.2.2.2)) z.2.1 *
        deriv (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1 +
      deriv (fun s ↦ herglotzDerivS L (z.1, z.2.1, z.2.2.1, s)) z.2.2.2 *
        deriv (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1 ^ 2) * u * w := by
  have hLq : ContDiff ℝ 2 (fun q : ℝ ↦ L (z.1, q, z.2.2.1, z.2.2.2)) :=
    hL.comp (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
  have h2q : fderiv ℝ (fderiv ℝ (fun q ↦ L (z.1, q, z.2.2.1, z.2.2.2))) z.2.1 u w =
      deriv (fun q ↦ deriv (fun q' ↦ L (z.1, q', z.2.2.1, z.2.2.2)) q) z.2.1 * u * w := by
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one,
      smul_eq_mul]; ring
  have hgv : ⟪herglotzGradV L z, u⟫_ℝ = u * deriv (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1 :=
    by rw [herglotzGradV_def, inner_gradient_left, fderiv_eq_smul_deriv, smul_eq_mul]
  have hgv_w : ⟪herglotzGradV L z, w⟫_ℝ =
      w * deriv (fun v ↦ L (z.1, z.2.1, v, z.2.2.2)) z.2.2.1 := by
    rw [herglotzGradV_def, inner_gradient_left, fderiv_eq_smul_deriv, smul_eq_mul]
  rw [herglotzR0_def]; dsimp only
  simp only [add_apply, smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [h2q, hgv, hgv_w, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv]
  simp only [smul_eq_mul]; ring

private lemma mixed_partial_comm_at {F : ℝ × ℝ → ℝ} {v₀ t₀ : ℝ}
    (hF : ContDiffAt ℝ 2 F (v₀, t₀)) :
    HasDerivAt (fun v ↦ deriv (fun τ ↦ F (v, τ)) t₀)
        (fderiv ℝ (fderiv ℝ F) (v₀, t₀) (0, 1) (1, 0)) v₀ ∧
      HasDerivAt (fun τ ↦ deriv (fun v ↦ F (v, τ)) v₀)
        (fderiv ℝ (fderiv ℝ F) (v₀, t₀) (0, 1) (1, 0)) t₀ := by
  have hev_diff : ∀ᶠ p in 𝓝 (v₀, t₀), DifferentiableAt ℝ F p :=
    (hF.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero
  have hev1 : ∀ᶠ v in 𝓝 v₀, deriv (fun τ ↦ F (v, τ)) t₀ = fderiv ℝ F (v, t₀) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hev_diff] with v hv
    exact (hv.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ v).prodMk (hasDerivAt_id' t₀))).deriv
  have hev2 : ∀ᶠ τ in 𝓝 t₀, deriv (fun v ↦ F (v, τ)) v₀ = fderiv ℝ F (v₀, τ) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hev_diff] with τ hτ
    exact (hτ.hasFDerivAt.comp_hasDerivAt v₀
      ((hasDerivAt_id' v₀).prodMk (hasDerivAt_const v₀ τ))).deriv
  have hd1 : HasDerivAt (fun v ↦ fderiv ℝ F (v, t₀) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (v₀, t₀) (1, 0) (0, 1)) v₀ := by
    have h := (hF.hasFDerivAt_fderiv_apply le_rfl ((0 : ℝ), (1 : ℝ))).comp_hasDerivAt v₀
      ((hasDerivAt_id' v₀).prodMk (hasDerivAt_const v₀ t₀))
    exact h.congr_deriv (by simp)
  have hd2 : HasDerivAt (fun τ ↦ fderiv ℝ F (v₀, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (v₀, t₀) (0, 1) (1, 0)) t₀ := by
    have h := (hF.hasFDerivAt_fderiv_apply le_rfl ((1 : ℝ), (0 : ℝ))).comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ v₀).prodMk (hasDerivAt_id' t₀))
    exact h.congr_deriv (by simp)
  have hsym : fderiv ℝ (fderiv ℝ F) (v₀, t₀) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (v₀, t₀) (0, 1) (1, 0) :=
    (hF.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  exact ⟨(hd1.congr_of_eventuallyEq hev1).congr_deriv hsym, hd2.congr_of_eventuallyEq hev2⟩

private lemma deriv_comm_2d {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (a b : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ ψ (x, y)) b) a =
      deriv (fun y ↦ deriv (fun x ↦ ψ (x, y)) a) b := by
  obtain ⟨h1, h2⟩ := mixed_partial_comm_at (hψ.contDiffAt (x := (a, b)))
  exact h1.deriv.trans h2.deriv.symm

private lemma hasDerivAt_add_integral_Ioo {tf a b v₀ g₀ : ℝ} {G F F' : ℝ → ℝ → ℝ}
    (hv₀ : v₀ ∈ Ioo a b) (hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioo a b ×ˢ Icc 0 tf))
    (hF'_c : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Ioo a b ×ˢ Icc 0 tf))
    (hG_int : ∀ r ∈ Ioo a b, ∀ t ∈ Icc 0 tf, G r t = G r 0 + ∫ τ in (0 : ℝ)..t, F r τ)
    (hG0 : HasDerivAt (fun r ↦ G r 0) g₀ v₀)
    (hpt : ∀ r ∈ Ioo a b, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun u ↦ F u τ) (F' r τ) r)
    {t : ℝ} (ht : t ∈ Icc 0 tf) :
    HasDerivAt (fun r ↦ G r t) (g₀ + ∫ τ in (0 : ℝ)..t, F' v₀ τ) v₀ := by
  let c₀ := (a + v₀) / 2; let c₁ := (v₀ + b) / 2
  have hc_sub : Icc c₀ c₁ ⊆ Ioo a b := fun _ hr ↦
    ⟨by dsimp [c₀] at hr; linarith [hr.1, hv₀.1], by dsimp [c₁] at hr; linarith [hr.2, hv₀.2]⟩
  have hc_nhds : Icc c₀ c₁ ∈ 𝓝 v₀ :=
    Icc_mem_nhds (by dsimp [c₀]; linarith [hv₀.1]) (by dsimp [c₁]; linarith [hv₀.2])
  have hF_cc := hF_c.mono (prod_mono_left hc_sub)
  have hF'_cc := hF'_c.mono (prod_mono_left hc_sub)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cc.norm
  have hsub : Icc 0 t ⊆ Icc 0 tf := Icc_subset_Icc_right ht.2
  have hint {H : ℝ → ℝ → ℝ} (hH : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc c₀ c₁ ×ˢ Icc 0 tf))
      r (hr : r ∈ Icc c₀ c₁) : IntervalIntegrable (H r) volume 0 t :=
    (hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨hr, hsub hτ⟩).intervalIntegrable_of_Icc ht.1
  have hI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (x₀ := v₀) (s := Icc c₀ c₁) (bound := fun _ ↦ M) hc_nhds
    (Filter.eventually_of_mem hc_nhds fun r hr ↦ by
      simpa only [uIoc_of_le ht.1] using (hint hF_cc r hr).1.aestronglyMeasurable)
    (hint hF_cc v₀ (mem_of_mem_nhds hc_nhds))
    (by simpa only [uIoc_of_le ht.1] using
      (hint hF'_cc v₀ (mem_of_mem_nhds hc_nhds)).1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ hτ r hr ↦ hM (mem_image_of_mem
      (fun w : ℝ × ℝ ↦ ‖F' w.1 w.2‖)
      (mk_mem_prod hr (hsub (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hτ))))))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ hτ r hr ↦ hpt r (hc_sub hr) τ
      ⟨(uIoc_of_le ht.1 ▸ hτ).1.le, (uIoc_of_le ht.1 ▸ hτ).2.trans ht.2⟩)).2
  exact (hG0.add hI).congr_of_eventuallyEq
    (Filter.eventually_of_mem hc_nhds fun r hr ↦ hG_int r (hc_sub hr) t ht)

private def trajCutG (χ x₀ V₀ : ℝ → ℝ) (X V : ℝ → ℝ → ℝ) (τ v : ℝ) : ℝ × ℝ :=
  (x₀ τ + χ v * (X v τ - x₀ τ), V₀ τ + χ v * (V v τ - V₀ τ))

private def trajCutDG (χ x₀ V₀ : ℝ → ℝ) (X V Xv Vv : ℝ → ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ →L[ℝ] ℝ × ℝ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight
    (deriv χ p.2 * (X p.2 p.1 - x₀ p.1) + χ p.2 * Xv p.2 p.1,
     deriv χ p.2 * (V p.2 p.1 - V₀ p.1) + χ p.2 * Vv p.2 p.1)

private lemma trajCutG_hasFDerivAt {tf v₀ r₀ : ℝ} {O₁ : Set ℝ}
    (hball : closedBall v₀ (2 * r₀) ⊆ O₁) {χ x₀ V₀ : ℝ → ℝ} {X V Xv Vv : ℝ → ℝ → ℝ}
    (hχ_cd : ContDiff ℝ 1 χ) (hχ_zero : ∀ v, 2 * r₀ ≤ |v - v₀| → χ v = 0)
    (hX_d : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun r ↦ X r τ) (Xv v τ) v)
    (hV_d : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun r ↦ V r τ) (Vv v τ) v)
    {τ : ℝ} (hτ : τ ∈ Icc 0 tf) (v : ℝ) :
    HasFDerivAt (trajCutG χ x₀ V₀ X V τ) (trajCutDG χ x₀ V₀ X V Xv Vv (τ, v)) v := by
  by_cases hv : v ∈ O₁
  · have hχ_d : HasDerivAt χ (deriv χ v) v := (hχ_cd.differentiable one_ne_zero v).hasDerivAt
    have hp1 : HasDerivAt (fun r ↦ x₀ τ + χ r * (X r τ - x₀ τ))
        (deriv χ v * (X v τ - x₀ τ) + χ v * Xv v τ) v :=
      ((hasDerivAt_const v (x₀ τ)).add
        (hχ_d.mul ((hX_d v hv τ hτ).sub_const (x₀ τ)))).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun r ↦ V₀ τ + χ r * (V r τ - V₀ τ))
        (deriv χ v * (V v τ - V₀ τ) + χ v * Vv v τ) v :=
      ((hasDerivAt_const v (V₀ τ)).add
        (hχ_d.mul ((hV_d v hv τ hτ).sub_const (V₀ τ)))).congr_deriv (by ring)
    refine (hp1.prodMk hp2).hasFDerivAt.congr_fderiv ?_
    simp only [trajCutDG]
    ext <;> simp
  · have hv_out : v ∈ (closedBall v₀ (2 * r₀))ᶜ := fun h ↦ hv (hball h)
    have hnb : (closedBall v₀ (2 * r₀))ᶜ ∈ 𝓝 v :=
      isClosed_closedBall.isOpen_compl.mem_nhds hv_out
    have hχ0 : χ v = 0 := hχ_zero v
      (by simpa [Real.dist_eq] using hv_out : 2 * r₀ < |v - v₀|).le
    have hev_χ : χ =ᶠ[𝓝 v] 0 := Filter.eventually_of_mem hnb fun s hs ↦
      hχ_zero s (by simpa [Real.dist_eq] using hs : 2 * r₀ < |s - v₀|).le
    have hdχ0 : deriv χ v = 0 := hev_χ.deriv_eq.trans (deriv_const v (0 : ℝ))
    refine ((hasFDerivAt_const (x₀ τ, V₀ τ) v).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnb fun r hr ↦ ?_)).congr_fderiv ?_
    · have hle : 2 * r₀ ≤ |r - v₀| := (by simpa [Real.dist_eq] using hr : 2 * r₀ < |r - v₀|).le
      simp [trajCutG, hχ_zero r hle]
    · ext <;> simp [trajCutDG, hχ0, hdχ0]

private lemma trajCutG_continuousOn {tf v₀ r₀ : ℝ} {O₁ : Set ℝ} (hO₁ : IsOpen O₁)
    (hball : closedBall v₀ (2 * r₀) ⊆ O₁) {χ x₀ V₀ : ℝ → ℝ} {X V : ℝ → ℝ → ℝ}
    (hχ_cd : ContDiff ℝ 1 χ) (hχ_zero : ∀ v, 2 * r₀ ≤ |v - v₀| → χ v = 0)
    (hx0 : ContinuousOn x₀ (Icc 0 tf)) (hV0 : ContinuousOn V₀ (Icc 0 tf))
    (hX_c : ContinuousOn X.uncurry (O₁ ×ˢ Icc 0 tf))
    (hV_c : ContinuousOn V.uncurry (O₁ ×ˢ Icc 0 tf)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ trajCutG χ x₀ V₀ X V p.1 p.2) (Icc 0 tf ×ˢ univ) := by
  intro ⟨τ, v⟩ ⟨hτ, _⟩
  by_cases hv : v ∈ O₁
  · have hnb : Icc 0 tf ×ˢ O₁ ∈ 𝓝[Icc 0 tf ×ˢ univ] (τ, v) :=
      mem_nhdsWithin.2 ⟨univ ×ˢ O₁, isOpen_univ.prod hO₁, ⟨trivial, hv⟩,
        fun _ hp ↦ ⟨hp.2.1, hp.1.2⟩⟩
    have hX_sw : ContinuousOn (fun p : ℝ × ℝ ↦ X p.2 p.1) (Icc 0 tf ×ˢ O₁) :=
      hX_c.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hV_sw : ContinuousOn (fun p : ℝ × ℝ ↦ V p.2 p.1) (Icc 0 tf ×ˢ O₁) :=
      hV_c.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hx0_1 := hx0.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ hp.1
    have hV0_1 := hV0.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ hp.1
    have hχ_2 := hχ_cd.continuous.comp_continuousOn (continuousOn_snd (s := Icc 0 tf ×ˢ O₁))
    exact ((hx0_1.add (hχ_2.mul (hX_sw.sub hx0_1))).prodMk
      (hV0_1.add (hχ_2.mul (hV_sw.sub hV0_1))) (τ, v) ⟨hτ, hv⟩).mono_of_mem_nhdsWithin hnb
  · have hnb : Icc 0 tf ×ˢ (closedBall v₀ (2 * r₀))ᶜ ∈ 𝓝[Icc 0 tf ×ˢ univ] (τ, v) :=
      mem_nhdsWithin.2 ⟨univ ×ˢ (closedBall v₀ (2 * r₀))ᶜ,
        isOpen_univ.prod isClosed_closedBall.isOpen_compl,
        ⟨trivial, fun h ↦ hv (hball h)⟩, fun _ hp ↦ ⟨hp.2.1, hp.1.2⟩⟩
    have h_eq : EqOn (fun p : ℝ × ℝ ↦ trajCutG χ x₀ V₀ X V p.1 p.2)
        (fun p ↦ (x₀ p.1, V₀ p.1)) (Icc 0 tf ×ˢ (closedBall v₀ (2 * r₀))ᶜ) := fun p hp ↦ by
      have hle : 2 * r₀ ≤ |p.2 - v₀| :=
        (by simpa [Real.dist_eq] using hp.2 : 2 * r₀ < |p.2 - v₀|).le
      simp [trajCutG, hχ_zero p.2 hle]
    refine ((hx0.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 tf ×ˢ univ) ↦ hp.1).prodMk
      (hV0.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 tf ×ˢ univ) ↦ hp.1)
      (τ, v) ⟨hτ, trivial⟩).congr_of_eventuallyEq
      (Eventually.mono hnb fun _ hp ↦ h_eq hp) (h_eq ⟨hτ, fun h ↦ hv (hball h)⟩)

private lemma trajCutDG_continuousOn {tf v₀ r₀ : ℝ} {O₁ : Set ℝ} (hO₁ : IsOpen O₁)
    (hball : closedBall v₀ (2 * r₀) ⊆ O₁) {χ x₀ V₀ : ℝ → ℝ} {X V Xv Vv : ℝ → ℝ → ℝ}
    (hχ_cd : ContDiff ℝ 1 χ) (hχ_zero : ∀ v, 2 * r₀ ≤ |v - v₀| → χ v = 0)
    (hx0 : ContinuousOn x₀ (Icc 0 tf)) (hV0 : ContinuousOn V₀ (Icc 0 tf))
    (hX_c : ContinuousOn X.uncurry (O₁ ×ˢ Icc 0 tf))
    (hV_c : ContinuousOn V.uncurry (O₁ ×ˢ Icc 0 tf))
    (hXv_c : ContinuousOn Xv.uncurry (O₁ ×ˢ Icc 0 tf))
    (hVv_c : ContinuousOn Vv.uncurry (O₁ ×ˢ Icc 0 tf)) :
    ContinuousOn (trajCutDG χ x₀ V₀ X V Xv Vv) (Icc 0 tf ×ˢ univ) := by
  intro ⟨τ, v⟩ ⟨hτ, _⟩
  by_cases hv : v ∈ O₁
  · have hnb : Icc 0 tf ×ˢ O₁ ∈ 𝓝[Icc 0 tf ×ˢ univ] (τ, v) :=
      mem_nhdsWithin.2 ⟨univ ×ˢ O₁, isOpen_univ.prod hO₁, ⟨trivial, hv⟩,
        fun _ hp ↦ ⟨hp.2.1, hp.1.2⟩⟩
    have hX_sw := hX_c.comp (continuousOn_snd.prodMk continuousOn_fst)
      fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ ⟨hp.2, hp.1⟩
    have hV_sw := hV_c.comp (continuousOn_snd.prodMk continuousOn_fst)
      fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ ⟨hp.2, hp.1⟩
    have hXv_sw := hXv_c.comp (continuousOn_snd.prodMk continuousOn_fst)
      fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ ⟨hp.2, hp.1⟩
    have hVv_sw := hVv_c.comp (continuousOn_snd.prodMk continuousOn_fst)
      fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ ⟨hp.2, hp.1⟩
    have hx0_1 := hx0.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ hp.1
    have hV0_1 := hV0.comp continuousOn_fst fun _ (hp : _ ∈ Icc 0 tf ×ˢ O₁) ↦ hp.1
    have hχ_2 := hχ_cd.continuous.comp_continuousOn (continuousOn_snd (s := Icc 0 tf ×ˢ O₁))
    have hdχ_2 := (hχ_cd.continuous_deriv le_rfl).comp_continuousOn
      (continuousOn_snd (s := Icc 0 tf ×ˢ O₁))
    have hvec : ContinuousOn (fun p : ℝ × ℝ ↦
        (deriv χ p.2 * (X p.2 p.1 - x₀ p.1) + χ p.2 * Xv p.2 p.1,
         deriv χ p.2 * (V p.2 p.1 - V₀ p.1) + χ p.2 * Vv p.2 p.1)) (Icc 0 tf ×ˢ O₁) :=
      ((hdχ_2.mul (hX_sw.sub hx0_1)).add (hχ_2.mul hXv_sw)).prodMk
        ((hdχ_2.mul (hV_sw.sub hV0_1)).add (hχ_2.mul hVv_sw))
    have hL_sr : Continuous (smulRightL ℝ ℝ (ℝ × ℝ) (1 : ℝ →L[ℝ] ℝ)) :=
      (smulRightL ℝ ℝ (ℝ × ℝ) (1 : ℝ →L[ℝ] ℝ)).continuous
    exact ((hL_sr.comp_continuousOn hvec) (τ, v) ⟨hτ, hv⟩).mono_of_mem_nhdsWithin hnb
  · have hnb : Icc 0 tf ×ˢ (closedBall v₀ (2 * r₀))ᶜ ∈ 𝓝[Icc 0 tf ×ˢ univ] (τ, v) :=
      mem_nhdsWithin.2 ⟨univ ×ˢ (closedBall v₀ (2 * r₀))ᶜ,
        isOpen_univ.prod isClosed_closedBall.isOpen_compl,
        ⟨trivial, fun h ↦ hv (hball h)⟩, fun _ hp ↦ ⟨hp.2.1, hp.1.2⟩⟩
    have h_eq : EqOn (trajCutDG χ x₀ V₀ X V Xv Vv) (fun _ ↦ 0)
        (Icc 0 tf ×ˢ (closedBall v₀ (2 * r₀))ᶜ) := fun p hp ↦ by
      have hle : 2 * r₀ ≤ |p.2 - v₀| :=
        (by simpa [Real.dist_eq] using hp.2 : 2 * r₀ < |p.2 - v₀|).le
      have hχ0 : χ p.2 = 0 := hχ_zero p.2 hle
      have hev_χ : χ =ᶠ[𝓝 p.2] 0 := Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds hp.2) fun s hs ↦
          hχ_zero s (by simpa [Real.dist_eq] using hs : 2 * r₀ < |s - v₀|).le
      have hdχ0 : deriv χ p.2 = 0 := hev_χ.deriv_eq.trans (deriv_const p.2 (0 : ℝ))
      ext <;> simp [trajCutDG, hχ0, hdχ0]
    exact continuousWithinAt_const.congr_of_eventuallyEq
      (Eventually.mono hnb fun _ hp ↦ h_eq hp) (h_eq ⟨hτ, fun h ↦ hv (hball h)⟩)

private def trajFlowF (L : ℝ × ℝ × ℝ × ℝ → ℝ) (S₀ χ : ℝ → ℝ) (β₀ : ContDiffBump (0 : ℝ))
    (G : ℝ → ℝ → ℝ × ℝ) (τ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (0, χ w.1 * β₀ (w.2 - S₀ τ) * L (τ, (G τ w.1).1, (G τ w.1).2, w.2))

private lemma continuousOn_clm_comp {X A B C : Type*} [TopologicalSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {s : Set X}
    {f : X → B →L[ℝ] C} {g : X → A →L[ℝ] B} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun q ↦ (f q).comp (g q)) s :=
  ((compL ℝ A B C).continuous.comp_continuousOn hf).clm_apply hg

private lemma continuousOn_clm_prod {X A B C : Type*} [TopologicalSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {s : Set X}
    {f : X → A →L[ℝ] B} {g : X → A →L[ℝ] C} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun q ↦ (f q).prod (g q)) s :=
  (prodL ℝ : ((A →L[ℝ] B) × (A →L[ℝ] C)) ≃L[ℝ]
    (A →L[ℝ] B × C)).continuous.comp_continuousOn (hf.prodMk hg)

private lemma trajFlowF_fderiv_continuousOn {tf : ℝ} {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {S₀ χ : ℝ → ℝ} {β₀ : ContDiffBump (0 : ℝ)} {G : ℝ → ℝ → ℝ × ℝ}
    {dG : ℝ × ℝ → ℝ →L[ℝ] ℝ × ℝ}
    (hG_d : ∀ τ ∈ Icc 0 tf, ∀ v : ℝ, HasFDerivAt (G τ) (dG (τ, v)) v)
    (hG_c : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc 0 tf ×ˢ univ))
    (hdG_c : ContinuousOn dG (Icc 0 tf ×ˢ univ))
    (hS₀_c : ContinuousOn S₀ (Icc 0 tf)) (hχ_cd : ContDiff ℝ 1 χ) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (trajFlowF L S₀ χ β₀ G q.1) q.2)
      (Icc 0 tf ×ˢ univ) := by
  have hβ₀_cd : ContDiff ℝ 1 β₀ := β₀.contDiff (n := 1)
  let Φ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun q ↦
    let τ := q.1; let w := q.2; let g := G τ w.1
    let vχ : ℝ := χ w.1; let vβ : ℝ := β₀ (w.2 - S₀ τ)
    let vL : ℝ := L (τ, g.1, g.2, w.2)
    let dfχ : (ℝ × ℝ) →L[ℝ] ℝ := (fderiv ℝ χ w.1).comp (fst ℝ ℝ ℝ)
    let dfβ : (ℝ × ℝ) →L[ℝ] ℝ := (fderiv ℝ β₀ (w.2 - S₀ τ)).comp (snd ℝ ℝ ℝ)
    let dfG : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (dG (τ, w.1)).comp (fst ℝ ℝ ℝ)
    let dfZ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
      (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (((fst ℝ ℝ ℝ).comp dfG).prod
        (((snd ℝ ℝ ℝ).comp dfG).prod (snd ℝ ℝ ℝ)))
    let dfL : (ℝ × ℝ) →L[ℝ] ℝ := (fderiv ℝ L (τ, g.1, g.2, w.2)).comp dfZ
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (vL • (vβ • dfχ + vχ • dfβ) + (vχ * vβ) • dfL)
  have hΦ_eq : ∀ q ∈ Icc 0 tf ×ˢ univ, fderiv ℝ (trajFlowF L S₀ χ β₀ G q.1) q.2 = Φ q :=
    fun ⟨τ, w⟩ ⟨hτ, _⟩ ↦ by
      have hg_d := (hG_d τ hτ w.1).comp w (hasFDerivAt_fst (𝕜 := ℝ))
      have hZ_d : HasFDerivAt (fun p : ℝ × ℝ ↦ (τ, (G τ p.1).1, (G τ p.1).2, p.2))
          ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (((fst ℝ ℝ ℝ).comp ((dG (τ, w.1)).comp (fst ℝ ℝ ℝ))).prod
            (((snd ℝ ℝ ℝ).comp ((dG (τ, w.1)).comp (fst ℝ ℝ ℝ))).prod (snd ℝ ℝ ℝ)))) w :=
        (hasFDerivAt_const τ w).prodMk
          ((((hasFDerivAt_fst (𝕜 := ℝ)).comp w hg_d).prodMk
            (((hasFDerivAt_snd (𝕜 := ℝ)).comp w hg_d).prodMk (hasFDerivAt_snd (𝕜 := ℝ)))))
      have hL_d := (hL.differentiable two_ne_zero _).hasFDerivAt.comp w hZ_d
      have hχ_d := (hχ_cd.differentiable one_ne_zero _).hasFDerivAt.comp w
        (hasFDerivAt_fst (𝕜 := ℝ))
      have hβ_d := (hβ₀_cd.differentiable one_ne_zero _).hasFDerivAt.comp w
        ((hasFDerivAt_snd (𝕜 := ℝ)).sub_const (S₀ τ))
      have hF_d := (hasFDerivAt_const (0 : ℝ) w).prodMk ((hχ_d.mul hβ_d).mul hL_d)
      refine hF_d.fderiv.trans ?_
      refine ContinuousLinearMap.ext fun p ↦ Prod.ext rfl ?_
      dsimp only [Φ]
      simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul]
      ring
  refine ContinuousOn.congr ?_ hΦ_eq
  have hq21 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) (Icc 0 tf ×ˢ univ) :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hq22 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) (Icc 0 tf ×ˢ univ) :=
    continuous_snd.comp_continuousOn continuousOn_snd
  have hg_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.1 q.2.1) (Icc 0 tf ×ˢ univ) :=
    hG_c.comp (continuousOn_fst.prodMk hq21) fun _ h ↦ ⟨h.1, trivial⟩
  have hdg_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ dG (q.1, q.2.1)) (Icc 0 tf ×ˢ univ) :=
    hdG_c.comp (continuousOn_fst.prodMk hq21) fun _ h ↦ ⟨h.1, trivial⟩
  have hS_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ S₀ q.1) (Icc 0 tf ×ˢ univ) :=
    hS₀_c.comp continuousOn_fst fun _ h ↦ h.1
  have hZ_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
      (q.1, (G q.1 q.2.1).1, (G q.1 q.2.1).2, q.2.2)) (Icc 0 tf ×ˢ univ) :=
    continuousOn_fst.prodMk ((continuous_fst.comp_continuousOn hg_c).prodMk
      ((continuous_snd.comp_continuousOn hg_c).prodMk hq22))
  have hχ_c := hχ_cd.continuous.comp_continuousOn hq21
  have hdχ_c := (hχ_cd.continuous_fderiv one_ne_zero).comp_continuousOn hq21
  have hβ_c := hβ₀_cd.continuous.comp_continuousOn (hq22.sub hS_c)
  have hdβ_c := (hβ₀_cd.continuous_fderiv one_ne_zero).comp_continuousOn (hq22.sub hS_c)
  have hL_c := hL.continuous.comp_continuousOn hZ_c
  have hdL_c := (hL.continuous_fderiv (by norm_num)).comp_continuousOn hZ_c
  have hdfχ_c := continuousOn_clm_comp hdχ_c (continuousOn_const (c := fst ℝ ℝ ℝ))
  have hdfβ_c := continuousOn_clm_comp hdβ_c (continuousOn_const (c := snd ℝ ℝ ℝ))
  have hdfG_c := continuousOn_clm_comp hdg_c (continuousOn_const (c := fst ℝ ℝ ℝ))
  have hdfZ_c := continuousOn_clm_prod (continuousOn_const (c := (0 : (ℝ × ℝ) →L[ℝ] ℝ)))
    (continuousOn_clm_prod
      (continuousOn_clm_comp (continuousOn_const (c := fst ℝ ℝ ℝ)) hdfG_c)
      (continuousOn_clm_prod
        (continuousOn_clm_comp (continuousOn_const (c := snd ℝ ℝ ℝ)) hdfG_c)
        (continuousOn_const (c := snd ℝ ℝ ℝ))))
  have hdfL_c := continuousOn_clm_comp hdL_c hdfZ_c
  exact continuousOn_clm_prod (continuousOn_const (c := (0 : (ℝ × ℝ) →L[ℝ] ℝ)))
    ((hL_c.smul ((hβ_c.smul hdfχ_c).add (hχ_c.smul hdfβ_c))).add
      ((hχ_c.mul hβ_c).smul hdfL_c))

private lemma trajFlowF_lipschitz {tf v₀ r₀ : ℝ} {L : ℝ × ℝ × ℝ × ℝ → ℝ}
    {S₀ χ : ℝ → ℝ} {β₀ : ContDiffBump (0 : ℝ)} (hβ₀_out : β₀.rOut = 2)
    (hχ_zero : ∀ v, 2 * r₀ ≤ |v - v₀| → χ v = 0)
    (hS₀_c : ContinuousOn S₀ (Icc 0 tf)) {G : ℝ → ℝ → ℝ × ℝ}
    (hF_smooth : ∀ τ ∈ Icc 0 tf, ContDiff ℝ 1 (trajFlowF L S₀ χ β₀ G τ))
    (hdfF_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (trajFlowF L S₀ χ β₀ G q.1) q.2)
      (Icc 0 tf ×ˢ univ)) :
    ∃ K ≥ 0, ∀ τ ∈ Icc 0 tf, ∀ w₁ w₂ : ℝ × ℝ,
      ‖trajFlowF L S₀ χ β₀ G τ w₁ - trajFlowF L S₀ χ β₀ G τ w₂‖ ≤ K * ‖w₁ - w₂‖ := by
  obtain ⟨M_S, hM_S⟩ := isCompact_Icc.bddAbove_image hS₀_c.norm
  let K_box : Set (ℝ × ℝ) := closedBall v₀ (2 * r₀) ×ˢ closedBall (0 : ℝ) (M_S + 2)
  let fnorm : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ ‖fderiv ℝ (trajFlowF L S₀ χ β₀ G q.1) q.2‖
  have hfnorm_c : ContinuousOn fnorm (Icc 0 tf ×ˢ K_box) :=
    hdfF_c.norm.mono (prod_mono_right (subset_univ _))
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod
    ((isCompact_closedBall v₀ (2 * r₀)).prod (isCompact_closedBall (0 : ℝ) (M_S + 2)))
    ).bddAbove_image hfnorm_c
  let K : ℝ := max K₀ 0
  refine ⟨K, le_max_right _ _, fun τ hτ w₁ w₂ ↦ ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ ((hF_smooth τ hτ).differentiable one_ne_zero w))
    (fun w _ ↦ ?_) (mem_univ w₂) (mem_univ w₁)
  by_cases hw : w ∈ K_box
  · have hmem : fnorm (τ, w) ∈ fnorm '' (Icc 0 tf ×ˢ K_box) := ⟨(τ, w), ⟨hτ, hw⟩, rfl⟩
    exact (hK₀ hmem).trans (le_max_left _ _)
  · have hev : trajFlowF L S₀ χ β₀ G τ =ᶠ[𝓝 w] 0 := by
      filter_upwards [((isClosed_closedBall.prod isClosed_closedBall :
        IsClosed K_box).isOpen_compl).mem_nhds hw] with w' hw'
      simp only [mem_compl_iff, mem_prod, mem_closedBall, not_and_or, not_le] at hw'
      have hzero : χ w'.1 * β₀ (w'.2 - S₀ τ) = 0 := by
        rcases hw' with h1 | h2
        · rw [hχ_zero w'.1 (by simpa [Real.dist_eq] using h1.le), zero_mul]
        · have h2' : 2 ≤ |w'.2 - S₀ τ| := by
            have hle : |w'.2| - |S₀ τ| ≤ |w'.2 - S₀ τ| := abs_sub_abs_le_abs_sub w'.2 (S₀ τ)
            linarith [hM_S (mem_image_of_mem (fun t ↦ ‖S₀ t‖) hτ), Real.norm_eq_abs (S₀ τ),
              show M_S + 2 < |w'.2| by simpa [Real.dist_eq] using h2]
          rw [β₀.zero_of_le_dist (x := w'.2 - S₀ τ)
            (by simpa [Real.dist_eq, hβ₀_out] using h2'), mul_zero]
      change trajFlowF L S₀ χ β₀ G τ w' = (0, 0)
      simp only [trajFlowF, hzero, zero_mul]
    rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

end BridgeHelpers

/-! ### 2. Local Herglotz Action Family Along Smooth Trajectory Families -/

/-- Existence and `C¹` parameter regularity of a local Herglotz action family `S(v, t)` along
any `C²` 1D trajectory family `X(v, t)` initialized at `S₀` when `v = v₀`. -/
theorem exists_herglotzAction_of_trajFamily {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    {X : ℝ → ℝ → ℝ} {S₀ : ℝ → ℝ} {v₀ s₀ tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hX : ContDiffOn ℝ 2 X.uncurry (Ioo (v₀ - δ) (v₀ + δ) ×ˢ Icc 0 tf))
    (hS₀ : IsPaperHerglotzAction L (X v₀) tf s₀ S₀) :
    ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∃ S : ℝ → ℝ → ℝ, S v₀ = S₀ ∧
      (∀ v ∈ Ioo (v₀ - δ₁) (v₀ + δ₁), IsPaperHerglotzAction L (X v) tf s₀ (S v)) ∧
      (∀ t ∈ Icc 0 tf, ContDiff ℝ 1 (fun v ↦ S v t)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Ioo (v₀ - δ₁) (v₀ + δ₁) ×ˢ Icc 0 tf) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
        (Ioo (v₀ - δ₁) (v₀ + δ₁) ×ˢ Icc 0 tf) := by
  let O₁ : Set ℝ := Ioo (v₀ - δ) (v₀ + δ)
  let U : Set (ℝ × ℝ) := O₁ ×ˢ Icc 0 tf
  have hu_t := uniqueDiffOn_Icc htf
  have hU_diff : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod hu_t
  have hv₀ : v₀ ∈ O₁ := ⟨by linarith, by linarith⟩
  let x₀ : ℝ → ℝ := X v₀
  have hx₀_cd : ContDiffOn ℝ 2 x₀ (Icc 0 tf) :=
    hX.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ ht ↦ ⟨hv₀, ht⟩
  let V : ℝ → ℝ → ℝ := fun v τ ↦ fderivWithin ℝ X.uncurry U (v, τ) (0, 1)
  let V₀ : ℝ → ℝ := derivWithin x₀ (Icc 0 tf)
  have hV_deriv : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, V v τ = derivWithin (X v) (Icc 0 tf) τ := by
    intro v hv τ hτ
    have hdX := (hX.differentiableOn (by norm_num) (v, τ) ⟨hv, hτ⟩).hasFDerivWithinAt
    have hd_slice : HasDerivWithinAt (X v) (V v τ) (Icc 0 tf) τ :=
      (hdX.comp_hasDerivWithinAt τ ((hasDerivWithinAt_const τ (Icc 0 tf) v).prodMk
        (hasDerivWithinAt_id τ (Icc 0 tf))) (fun _ h ↦ ⟨hv, h⟩)).congr_deriv
        (by dsimp only [V, U, O₁])
    exact (hd_slice.derivWithin (hu_t τ hτ)).symm
  have hV_cd : ContDiffOn ℝ 1 V.uncurry U :=
    ((hX.fderivWithin (m := 1) hU_diff (by norm_num)).clm_apply contDiffOn_const)
  let Xv : ℝ → ℝ → ℝ := fun v τ ↦ fderivWithin ℝ X.uncurry U (v, τ) (1, 0)
  let Vv : ℝ → ℝ → ℝ := fun v τ ↦ fderivWithin ℝ V.uncurry U (v, τ) (1, 0)
  have hXv_c : ContinuousOn Xv.uncurry U :=
    ((hX.fderivWithin (m := 1) hU_diff (by norm_num)).continuousOn.clm_apply continuousOn_const)
  have hVv_c : ContinuousOn Vv.uncurry U :=
    ((hV_cd.fderivWithin (m := 0) hU_diff le_rfl).continuousOn.clm_apply continuousOn_const)
  have hX_d : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun r ↦ X r τ) (Xv v τ) v := by
    intro v hv τ hτ
    have hdX := (hX.differentiableOn (by norm_num) (v, τ) ⟨hv, hτ⟩).hasFDerivWithinAt
    have hmaps : MapsTo (fun r ↦ (r, τ)) O₁ U := fun _ hr ↦ ⟨hr, hτ⟩
    exact (hdX.comp_hasDerivWithinAt v ((hasDerivWithinAt_id v O₁).prodMk
      (hasDerivWithinAt_const v O₁ τ)) hmaps).hasDerivAt (isOpen_Ioo.mem_nhds hv)
  have hV_d : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun r ↦ V r τ) (Vv v τ) v := by
    intro v hv τ hτ
    have hdV := (hV_cd.differentiableOn one_ne_zero (v, τ) ⟨hv, hτ⟩).hasFDerivWithinAt
    have hmaps : MapsTo (fun r ↦ (r, τ)) O₁ U := fun _ hr ↦ ⟨hr, hτ⟩
    exact (hdV.comp_hasDerivWithinAt v ((hasDerivWithinAt_id v O₁).prodMk
      (hasDerivWithinAt_const v O₁ τ)) hmaps).hasDerivAt (isOpen_Ioo.mem_nhds hv)
  have hV₀_c : ContinuousOn V₀ (Icc 0 tf) := hx₀_cd.continuousOn_derivWithin hu_t one_le_two
  have hS₀_cont : ContinuousOn S₀ (Icc 0 tf) :=
    (isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 hS₀)).2.1
  let r₀ : ℝ := δ / 4
  have hr₀ : 0 < r₀ := by positivity
  let β₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℝ → ℝ := fun v ↦ β₀ ((v - v₀) / r₀)
  have hχ_cd : ContDiff ℝ 1 χ :=
    (β₀.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const r₀)
  have hχ_one : ∀ v ∈ closedBall v₀ r₀, χ v = 1 := fun v hv ↦ β₀.one_of_mem_closedBall <| by
    simpa [Real.dist_eq, abs_div, abs_of_pos hr₀, div_le_one hr₀, β₀] using hv
  have hχ_zero : ∀ v, 2 * r₀ ≤ |v - v₀| → χ v = 0 := fun v hv ↦ β₀.zero_of_le_dist <| by
    have h2 : 2 ≤ |(v - v₀) / r₀| := by rw [abs_div, abs_of_pos hr₀, le_div_iff₀ hr₀]; exact hv
    simpa [Real.dist_eq, β₀, abs_div, abs_of_pos hr₀] using h2
  have hball_sub : closedBall v₀ (2 * r₀) ⊆ O₁ := fun v hv ↦ by
    have h1 : |v - v₀| ≤ 2 * r₀ := by simpa [Real.dist_eq] using hv
    have h2 := abs_le.1 h1
    exact ⟨by dsimp [r₀] at h2; linarith [h2.1], by dsimp [r₀] at h2; linarith [h2.2]⟩
  let G := trajCutG χ x₀ V₀ X V
  let dG := trajCutDG χ x₀ V₀ X V Xv Vv
  have hG_deriv : ∀ τ ∈ Icc 0 tf, ∀ v : ℝ, HasFDerivAt (G τ) (dG (τ, v)) v := fun τ hτ v ↦
    trajCutG_hasFDerivAt hball_sub hχ_cd hχ_zero hX_d hV_d hτ v
  have hG_c_joint : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc 0 tf ×ˢ univ) :=
    trajCutG_continuousOn isOpen_Ioo hball_sub hχ_cd hχ_zero (hx₀_cd.of_le one_le_two).continuousOn
      hV₀_c hX.continuousOn hV_cd.continuousOn
  have hdG_c_joint : ContinuousOn dG (Icc 0 tf ×ˢ univ) :=
    trajCutDG_continuousOn isOpen_Ioo hball_sub hχ_cd hχ_zero
      (hx₀_cd.of_le one_le_two).continuousOn hV₀_c hX.continuousOn hV_cd.continuousOn
      hXv_c hVv_c
  have hG_cd : ∀ τ ∈ Icc 0 tf, ContDiff ℝ 1 (G τ) := fun τ hτ ↦
    contDiff_one_iff_fderiv.2 ⟨fun v ↦ (hG_deriv τ hτ v).differentiableAt,
      (continuousOn_univ.1 (hdG_c_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ _ ↦ ⟨hτ, trivial⟩)).congr fun v ↦ (hG_deriv τ hτ v).fderiv.symm⟩
  let F := trajFlowF L S₀ χ β₀ G
  have hβ₀_cd : ContDiff ℝ 1 β₀ := β₀.contDiff (n := 1)
  have hF_smooth : ∀ τ ∈ Icc 0 tf, ContDiff ℝ 1 (F τ) := fun τ hτ ↦ by
    have hL_part : ContDiff ℝ 1 (fun w : ℝ × ℝ ↦ L (τ, (G τ w.1).1, (G τ w.1).2, w.2)) :=
      (hL.of_le (by norm_num)).comp (contDiff_const.prodMk
        (((contDiff_fst.comp (hG_cd τ hτ)).comp contDiff_fst).prodMk
          (((contDiff_snd.comp (hG_cd τ hτ)).comp contDiff_fst).prodMk contDiff_snd)))
    exact contDiff_const.prodMk (((hχ_cd.comp contDiff_fst).mul
      (hβ₀_cd.comp (contDiff_snd.sub contDiff_const))).mul hL_part)
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 tf ×ˢ univ) := by
    have hq21 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) (Icc 0 tf ×ˢ univ) :=
      continuous_fst.comp_continuousOn continuousOn_snd
    have hq22 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2) (Icc 0 tf ×ˢ univ) :=
      continuous_snd.comp_continuousOn continuousOn_snd
    have hg_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ G q.1 q.2.1) (Icc 0 tf ×ˢ univ) :=
      hG_c_joint.comp (continuousOn_fst.prodMk hq21) fun _ h ↦ ⟨h.1, trivial⟩
    exact continuousOn_const.prodMk
      (((hχ_cd.continuous.comp_continuousOn hq21).mul
        (hβ₀_cd.continuous.comp_continuousOn
          (hq22.sub (hS₀_cont.comp continuousOn_fst fun _ h ↦ h.1)))).mul
        (hL.continuous.comp_continuousOn (continuousOn_fst.prodMk
          ((continuous_fst.comp_continuousOn hg_c).prodMk
            ((continuous_snd.comp_continuousOn hg_c).prodMk hq22)))))
  have hdfF_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (F q.1) q.2)
      (Icc 0 tf ×ˢ univ) :=
    trajFlowF_fderiv_continuousOn hL hG_deriv hG_c_joint hdG_c_joint hS₀_cont hχ_cd
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 → ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (F q.1) q.2) (Icc 0 tf ×ˢ univ) := by
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by
      have : k ≤ 1 := by exact_mod_cast hk
      omega
    rcases hk' with rfl | rfl
    · simp only [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
        hF_cont
    · exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
        hdfF_cont).congr fun q _ ↦ ContinuousMultilinearMap.ext fun m ↦ by
          simp [iteratedFDeriv_one_apply]
  obtain ⟨K, hK_nn, hF_lip⟩ := trajFlowF_lipschitz (rfl : β₀.rOut = 2) hχ_zero hS₀_cont
    hF_smooth hdfF_cont
  have h0_mem : (0 : ℝ) ∈ Icc 0 tf := left_mem_Icc.2 htf.le
  let Φ : (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun p ↦ ODE.nonautFlow F 0 tf 0 p
  have hG_v₀ : ∀ τ ∈ Icc 0 tf, G τ v₀ = (x₀ τ, V₀ τ) := fun τ hτ ↦ by
    simp only [G, trajCutG, hχ_one v₀ (mem_closedBall_self hr₀.le)]
    simp [x₀, V₀, hV_deriv v₀ hv₀ τ hτ]
  have hS₀_ode : ∀ τ ∈ Icc 0 tf,
      HasDerivWithinAt (fun t ↦ (v₀, S₀ t)) (F τ (v₀, S₀ τ)) (Icc 0 tf) τ := fun τ hτ ↦ by
    refine ((hasDerivWithinAt_const τ (Icc 0 tf) v₀).prodMk
      ((isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 hS₀)).2.2 τ hτ)).congr_deriv ?_
    have hL_eq : F τ (v₀, S₀ τ) = (0, χ v₀ * β₀ 0 * L (τ, (G τ v₀).1, (G τ v₀).2, S₀ τ)) := by
      simp [F, trajFlowF]
    rw [hL_eq, hχ_one v₀ (mem_closedBall_self hr₀.le), β₀.one_of_mem_closedBall (mem_closedBall_self
      (by norm_num [β₀])), hG_v₀ τ hτ]; simp [x₀, V₀]
  have hΦ0 : EqOn (fun τ ↦ (v₀, S₀ τ)) (Φ (v₀, s₀)) (Icc 0 tf) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt h0_mem hF_cont hF_lip
      (continuousOn_const.prodMk hS₀_cont)
      (by simp [(isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 hS₀)).1]) hS₀_ode
  have hΦ_fst : ∀ v : ℝ, ∀ t ∈ Icc 0 tf, (Φ (v, s₀) t).1 = v := fun v t ht ↦ by
    have hint := ODE.nonautFlow_eq_integral h0_mem hF_cont hF_lip (v, s₀) ht
    have hFc : ContinuousOn (fun s ↦ F s (Φ (v, s₀) s)) (Icc 0 t) :=
      (hF_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow h0_mem hF_cont hF_lip
        (v, s₀))) fun _ h ↦ ⟨h, mem_univ _⟩).mono (Icc_subset_Icc_right ht.2)
    have hlin := (fst ℝ ℝ ℝ).intervalIntegral_comp_comm
      (hFc.intervalIntegrable_of_Icc (μ := volume) ht.1)
    have h0 : (∫ s in (0 : ℝ)..t, fst ℝ ℝ ℝ (F s (Φ (v, s₀) s))) = 0 := by simp [F, trajFlowF]
    have h1 := congrArg Prod.fst hint; simp only [Prod.fst_add] at h1
    change (Φ (v, s₀) t).1 = v + (fst ℝ ℝ ℝ) (∫ s in (0 : ℝ)..t, F s (Φ (v, s₀) s)) at h1
    rw [← hlin, h0, add_zero] at h1; exact h1
  let δ₁ : ℝ := min r₀ (Real.exp (-(K * tf)))
  have hδ₁ : 0 < δ₁ := lt_min hr₀ (Real.exp_pos _)
  have hδ₁_le : δ₁ ≤ δ := (min_le_left _ _).trans (by dsimp [r₀]; linarith)
  let S : ℝ → ℝ → ℝ := fun v t ↦ if t ∈ Icc 0 tf then (Φ (v, s₀) t).2 else S₀ t
  have hS_at : ∀ v t, t ∈ Icc 0 tf → S v t = (Φ (v, s₀) t).2 := fun v t ht ↦ by
    simp only [S, ht, ↓reduceIte]
  let Φ_path : ℝ → C(Icc 0 tf, ℝ × ℝ) := fun v ↦ ⟨fun t : Icc 0 tf ↦ Φ (v, s₀) t,
    (ODE.continuousOn_nonautFlow h0_mem hF_cont hF_lip (v, s₀)).comp_continuous
      continuous_subtype_val fun t ↦ t.2⟩
  have hΦ_path : ContDiff ℝ 1 Φ_path :=
    (ODE.contDiff_nonautFlow_path (n := 0) h0_mem hF_cont hF_smooth hF_iter hF_lip).comp
      (contDiff_id.prodMk contDiff_const)
  have hSv₀ : S v₀ = S₀ := by
    ext t; by_cases ht : t ∈ Icc 0 tf
    · rw [hS_at v₀ t ht, ← hΦ0 ht]
    · simp only [S, ht, ↓reduceIte]
  have hS_sol : ∀ v ∈ Ioo (v₀ - δ₁) (v₀ + δ₁), IsPaperHerglotzAction L (X v) tf s₀ (S v) := by
    intro v hv
    have hv_r₀ : |v - v₀| ≤ r₀ :=
      (abs_lt.2 ⟨by linarith [hv.1, min_le_left r₀ (Real.exp (-(K * tf)))],
        by linarith [hv.2, min_le_left r₀ (Real.exp (-(K * tf)))]⟩).le
    have hv_exp : |v - v₀| ≤ Real.exp (-(K * tf)) :=
      (abs_lt.2 ⟨by linarith [hv.1, min_le_right r₀ (Real.exp (-(K * tf)))],
        by linarith [hv.2, min_le_right r₀ (Real.exp (-(K * tf)))]⟩).le
    have hv_O₁ : v ∈ O₁ := hball_sub (by simpa [Real.dist_eq] using hv_r₀.trans (by linarith))
    refine isPaperHerglotzAction_iff.2 (isHerglotzActionSolOn_iff.2 ⟨?_, ?_, fun t ht ↦ ?_⟩)
    · rw [hS_at v 0 h0_mem]; simp [Φ, ODE.nonautFlow_init F h0_mem]
    · exact (continuous_snd.comp_continuousOn
        (ODE.continuousOn_nonautFlow h0_mem hF_cont hF_lip (v, s₀))).congr
        fun t ht ↦ hS_at v t ht
    · have hS_bd : |S v t - S₀ t| ≤ 1 := by
        have hΦ0_snd : (Φ (v₀, s₀) t).2 = S₀ t := (congrArg Prod.snd (hΦ0 ht)).symm
        rw [hS_at v t ht, ← hΦ0_snd]
        calc |(Φ (v, s₀) t).2 - (Φ (v₀, s₀) t).2|
          _ ≤ ‖Φ (v, s₀) t - Φ (v₀, s₀) t‖ := by
              simpa [Real.norm_eq_abs] using norm_snd_le (Φ (v, s₀) t - Φ (v₀, s₀) t)
          _ ≤ dist (v, s₀) (v₀, s₀) * Real.exp (K * |t - 0|) := by
              simpa [dist_eq_norm, Φ] using
                ODE.dist_nonautFlow_self_le h0_mem ht hF_cont hF_lip (v, s₀) (v₀, s₀)
          _ ≤ |v - v₀| * Real.exp (K * tf) := by
              gcongr; · simp [Prod.dist_eq, Real.dist_eq]
              · rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
          _ ≤ Real.exp (-(K * tf)) * Real.exp (K * tf) := by gcongr
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hd := ((snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (ODE.hasDerivWithinAt_nonautFlow h0_mem hF_cont hF_lip (v, s₀) ht)).congr
        (fun r hr ↦ hS_at v r hr) (hS_at v t ht)
      refine hd.congr_deriv ?_
      change (F t (Φ (v, s₀) t)).2 = L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S v t)
      rw [← Prod.mk.eta (p := Φ (v, s₀) t), hΦ_fst v t ht, ← hS_at v t ht]
      dsimp only [F, trajFlowF]
      have hχ1 : χ v = 1 := hχ_one v (by simpa [Real.dist_eq] using hv_r₀)
      have hβ1 : β₀ (S v t - S₀ t) = 1 := β₀.one_of_mem_closedBall
        (by simpa [Real.dist_eq, β₀] using hS_bd)
      have hG_eq : G t v = (X v t, derivWithin (X v) (Icc 0 tf) t) := by
        simp only [G, trajCutG, hχ1, hV_deriv v hv_O₁ t ht]; simp
      rw [hχ1, hβ1, one_mul, one_mul, hG_eq]
  have hS_cd : ∀ t ∈ Icc 0 tf, ContDiff ℝ 1 (fun v ↦ S v t) := fun t ht ↦ by
    have hev : (fun v : ℝ ↦ S v t) = ((snd ℝ ℝ ℝ).comp (ContinuousMap.evalCLM (R := ℝ) ⟨t, ht⟩))
        ∘ Φ_path := by ext v; exact hS_at v t ht
    rw [hev]; exact ContinuousLinearMap.contDiff _ |>.comp hΦ_path
  have hS_c : ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2) (Ioo (v₀ - δ₁) (v₀ + δ₁) ×ˢ Icc 0 tf) := by
    have heval : Continuous (fun p : ℝ × Icc 0 tf ↦ (Φ_path p.1 p.2).2) :=
      continuous_snd.comp (continuous_eval.comp (hΦ_path.continuous.comp continuous_fst |>.prodMk
        continuous_snd))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (heval.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ (mem_prod.1 p.2).2))).congr
      fun p ↦ (hS_at p.1.1 p.1.2 p.2.2).symm
  have hS'_c : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ S r p.2) p.1)
      (Ioo (v₀ - δ₁) (v₀ + δ₁) ×ˢ Icc 0 tf) := by
    have heval : Continuous (fun p : ℝ × Icc 0 tf ↦ ((deriv Φ_path p.1) p.2).2) :=
      continuous_snd.comp (continuous_eval.comp
        (((hΦ_path.continuous_deriv le_rfl).comp continuous_fst).prodMk continuous_snd))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (heval.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ (mem_prod.1 p.2).2))).congr
      fun p ↦ ?_
    simp only [Set.domRestrict_apply, Function.comp_apply]
    let ev : C(Icc 0 tf, ℝ × ℝ) →L[ℝ] ℝ :=
      (snd ℝ ℝ ℝ).comp (ContinuousMap.evalCLM (R := ℝ) ⟨p.1.2, p.2.2⟩)
    have hfun : (fun r ↦ S r p.1.2) = ev ∘ Φ_path := by ext r; exact hS_at r p.1.2 p.2.2
    rw [hfun]
    exact ((ev.hasFDerivAt.comp_hasDerivAt p.1.1
      ((hΦ_path.differentiable one_ne_zero p.1.1).hasDerivAt)).deriv).symm
  exact ⟨δ₁, hδ₁, hδ₁_le, S, hSv₀, hS_sol, hS_cd, hS_c, hS'_c⟩

/-! ### 3. 1D Trajectory-Family → Jacobi Sturm–Liouville Bridge -/

private lemma fderiv_quad_zero_apply {H : ℝ × ℝ × ℝ × ℝ → ℝ} {t q v s a b c : ℝ}
    (hH : DifferentiableAt ℝ H (t, q, v, s)) :
    fderiv ℝ H (t, q, v, s) (0, a, b, c) =
      deriv (fun q' ↦ H (t, q', v, s)) q * a +
        deriv (fun v' ↦ H (t, q, v', s)) v * b +
        deriv (fun s' ↦ H (t, q, v, s')) s * c := by
  have hq : deriv (fun q' ↦ H (t, q', v, s)) q = fderiv ℝ H (t, q, v, s) (0, 1, 0, 0) :=
    (hH.hasFDerivAt.comp_hasDerivAt q ((hasDerivAt_const q t).prodMk
      ((hasDerivAt_id' q).prodMk ((hasDerivAt_const q v).prodMk (hasDerivAt_const q s))))).deriv
  have hv : deriv (fun v' ↦ H (t, q, v', s)) v = fderiv ℝ H (t, q, v, s) (0, 0, 1, 0) :=
    (hH.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v t).prodMk
      ((hasDerivAt_const v q).prodMk ((hasDerivAt_id' v).prodMk (hasDerivAt_const v s))))).deriv
  have hs : deriv (fun s' ↦ H (t, q, v, s')) s = fderiv ℝ H (t, q, v, s) (0, 0, 0, 1) :=
    (hH.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk
      ((hasDerivAt_const s q).prodMk ((hasDerivAt_const s v).prodMk (hasDerivAt_id' s))))).deriv
  have hvec : ((0 : ℝ), a, b, c) =
      a • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        c • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hq, hv, hs]; ring

private lemma hasDerivAt_comp_quad {H : ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ}
    {X V S Xv Vv Sv : ℝ → ℝ → ℝ} {r : ℝ} (hH : ContDiff ℝ 1 H)
    (hX : HasDerivAt (fun u ↦ X u τ) (Xv r τ) r)
    (hV : HasDerivAt (fun u ↦ V u τ) (Vv r τ) r)
    (hS : HasDerivAt (fun u ↦ S u τ) (Sv r τ) r) :
    HasDerivAt (fun u ↦ H (τ, X u τ, V u τ, S u τ))
      (fderiv ℝ H (τ, X r τ, V r τ, S r τ) (0, Xv r τ, Vv r τ, Sv r τ)) r :=
  ((hH.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r τ).prodMk (hX.prodMk (hV.prodMk hS)))).congr_deriv (by simp)

/-- **1D trajectory-family → Jacobi Sturm–Liouville bridge** (`\label{eq:kinetic_focus}`,
lines 214–220 and 336–342): for any `C²` family of 1D Herglotz extremals `X(v, t)` with fixed
initial position `X(v, 0) = x₀` and Legendre positivity `0 < P(t)` along `[0, tf]`, the velocity
variation `w(t) = (∂X / ∂v)(v₀, t)` gauge-transforms via `η_w = paperGaugeEta L (X v₀) S₀ tf w`
to a solution `(η_w, P η_w')` of the self-adjoint Sturm–Liouville Jacobi ODE
`ODE.IsSturmLiouvilleSolOn P (Q' - R) η_w (P * η_w') (Icc 0 tf)` with `η_w 0 = 0`,
`P(0) η_w'(0) = P(0) (∂/∂v)|_{v=v₀} (D_{[0,tf]} (X v) 0)`, and `η_w t = 0 ↔ w t = 0`. -/
theorem herglotz1D_trajFamily_jacobi_bridge {L : ℝ × ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 3 L)
    {X : ℝ → ℝ → ℝ} {S₀ : ℝ → ℝ} {v₀ x₀ s₀ tf δ : ℝ} (htf : 0 < tf) (hδ : 0 < δ)
    (hX : ContDiffOn ℝ 2 X.uncurry (Ioo (v₀ - δ) (v₀ + δ) ×ˢ Icc 0 tf))
    (hX_init : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), X v 0 = x₀)
    (hS₀ : IsPaperHerglotzAction L (X v₀) tf s₀ S₀)
    (hP_pos : ∀ t ∈ Icc 0 tf,
      0 < herglotzP L (t, X v₀ t, derivWithin (X v₀) (Icc 0 tf) t, S₀ t) 1 1)
    (hEL : ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), ∃ S_v : ℝ → ℝ,
      IsPaperHerglotzAction L (X v) tf s₀ S_v ∧
      ∀ t ∈ Icc 0 tf,
        derivWithin (fun τ ↦ herglotzGradV L
          (τ, X v τ, derivWithin (X v) (Icc 0 tf) τ, S_v τ)) (Icc 0 tf) t =
        herglotzGradQ L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) +
          herglotzDerivS L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t) •
            herglotzGradV L (t, X v t, derivWithin (X v) (Icc 0 tf) t, S_v t)) :
    let x := X v₀
    let z := fun τ ↦ (τ, x τ, derivWithin x (Icc 0 tf) τ, S₀ τ)
    let P := fun t ↦ herglotzP L (z t) 1 1
    let Q := fun t ↦ herglotzQ L (z t) 1 1
    let R := fun t ↦ herglotzR L x S₀ 0 tf t 1 1
    let q := fun t ↦ derivWithin Q (Icc 0 tf) t - R t
    let w := fun t ↦ deriv (fun v ↦ X v t) v₀
    let η := paperGaugeEta L x S₀ tf w
    let u₁ := fun t ↦ P t * derivWithin η (Icc 0 tf) t
    ContDiffOn ℝ 2 x (Icc 0 tf) ∧ ContDiffOn ℝ 1 S₀ (Icc 0 tf) ∧
      ContDiffOn ℝ 1 w (Icc 0 tf) ∧ w 0 = 0 ∧
      ContDiffOn ℝ 1 η (Icc 0 tf) ∧ η 0 = 0 ∧
      ContDiffOn ℝ 1 P (Icc 0 tf) ∧ ContinuousOn q (Icc 0 tf) ∧
      ODE.IsSturmLiouvilleSolOn P q η u₁ (Icc 0 tf) ∧
      u₁ 0 = P 0 * deriv (fun v ↦ derivWithin (X v) (Icc 0 tf) 0) v₀ ∧
      (∀ t ∈ Icc 0 tf, DifferentiableAt ℝ (fun v ↦ X v t) v₀) ∧
      (∀ t ∈ Icc 0 tf, η t = 0 ↔ w t = 0) := by
  intro x z P Q R q w η u₁
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by norm_num)
  have hL1 : ContDiff ℝ 1 L := hL.of_le (by norm_num)
  have hu := uniqueDiffOn_Icc htf
  let O₁ : Set ℝ := Ioo (v₀ - δ) (v₀ + δ)
  let U : Set (ℝ × ℝ) := O₁ ×ˢ Icc 0 tf
  have hU_diff : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod hu
  have hv₀ : v₀ ∈ O₁ := ⟨by linarith, by linarith⟩
  have hx_cd : ContDiffOn ℝ 2 x (Icc 0 tf) :=
    hX.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ ht ↦ ⟨hv₀, ht⟩
  have hS₀_cd : ContDiffOn ℝ 1 S₀ (Icc 0 tf) :=
    (isPaperHerglotzAction_iff.1 hS₀).contDiffOn hL1.continuous htf (hx_cd.of_le one_le_two)
  obtain ⟨δ₁, hδ₁, hδ₁_le, S, hSv₀, hS_sol, hS_cd, hS_c, hS'_c⟩ :=
    exists_herglotzAction_of_trajFamily hL2 htf hδ hX hS₀
  let O₂ : Set ℝ := Ioo (v₀ - δ₁) (v₀ + δ₁)
  let U₂ : Set (ℝ × ℝ) := O₂ ×ˢ Icc 0 tf
  have hO₂_sub : O₂ ⊆ O₁ := fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hv₀_2 : v₀ ∈ O₂ := ⟨by linarith, by linarith⟩
  let V : ℝ → ℝ → ℝ := fun v τ ↦ derivWithin (X v) (Icc 0 tf) τ
  have hV_eq : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, V v τ = fderivWithin ℝ X.uncurry U (v, τ) (0, 1) := by
    intro v hv τ hτ
    have hdX := (hX.differentiableOn (by norm_num) (v, τ) ⟨hv, hτ⟩).hasFDerivWithinAt
    exact (hdX.comp_hasDerivWithinAt τ ((hasDerivWithinAt_const τ (Icc 0 tf) v).prodMk
      (hasDerivWithinAt_id τ (Icc 0 tf))) (fun _ h ↦ ⟨hv, h⟩)).derivWithin (hu τ hτ)
  have hV_cd : ContDiffOn ℝ 1 V.uncurry U :=
    ((hX.fderivWithin (m := 1) hU_diff (by norm_num)).clm_apply contDiffOn_const).congr
      fun ⟨v, τ⟩ h ↦ hV_eq v h.1 τ h.2
  let Xv : ℝ → ℝ → ℝ := fun v τ ↦ deriv (fun r ↦ X r τ) v
  let Vv : ℝ → ℝ → ℝ := fun v τ ↦ deriv (fun r ↦ V r τ) v
  let Sv : ℝ → ℝ → ℝ := fun v τ ↦ deriv (fun r ↦ S r τ) v
  have hX_v_d : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun r ↦ X r τ) (Xv v τ) v ∧
      Xv v τ = fderivWithin ℝ X.uncurry U (v, τ) (1, 0) := by
    intro v hv τ hτ
    have hdX := (hX.differentiableOn (by norm_num) (v, τ) ⟨hv, hτ⟩).hasFDerivWithinAt
    have hmaps : MapsTo (fun r ↦ (r, τ)) O₁ U := fun _ hr ↦ ⟨hr, hτ⟩
    have hd := (hdX.comp_hasDerivWithinAt v ((hasDerivWithinAt_id v O₁).prodMk
      (hasDerivWithinAt_const v O₁ τ)) hmaps).hasDerivAt (isOpen_Ioo.mem_nhds hv)
    exact ⟨hd.congr_deriv hd.deriv.symm, hd.deriv⟩
  have hV_v_d : ∀ v ∈ O₁, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun r ↦ V r τ) (Vv v τ) v ∧
      Vv v τ = fderivWithin ℝ V.uncurry U (v, τ) (1, 0) := by
    intro v hv τ hτ
    have hdV := (hV_cd.differentiableOn one_ne_zero (v, τ) ⟨hv, hτ⟩).hasFDerivWithinAt
    have hmaps : MapsTo (fun r ↦ (r, τ)) O₁ U := fun _ hr ↦ ⟨hr, hτ⟩
    have hd := (hdV.comp_hasDerivWithinAt v ((hasDerivWithinAt_id v O₁).prodMk
      (hasDerivWithinAt_const v O₁ τ)) hmaps).hasDerivAt (isOpen_Ioo.mem_nhds hv)
    exact ⟨hd.congr_deriv hd.deriv.symm, hd.deriv⟩
  have hXv_c : ContinuousOn Xv.uncurry U :=
    ((hX.fderivWithin (m := 1) hU_diff (by norm_num)).continuousOn.clm_apply
      continuousOn_const).congr fun ⟨v, τ⟩ h ↦ (hX_v_d v h.1 τ h.2).2
  have hVv_c : ContinuousOn Vv.uncurry U :=
    ((hV_cd.fderivWithin (m := 0) hU_diff le_rfl).continuousOn.clm_apply
      continuousOn_const).congr fun ⟨v, τ⟩ h ↦ (hV_v_d v h.1 τ h.2).2
  have hw_cd : ContDiffOn ℝ 1 w (Icc 0 tf) :=
    (((hX.fderivWithin (m := 1) hU_diff (by norm_num)).clm_apply contDiffOn_const).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ h ↦ ⟨hv₀, h⟩).congr
      fun τ hτ ↦ (hX_v_d v₀ hv₀ τ hτ).2
  have hw0 : w 0 = 0 := by
    have hconst : EqOn (fun v ↦ X v 0) (fun _ ↦ x₀) O₁ := hX_init
    exact (hconst.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv₀)).deriv_eq.trans
      (deriv_const v₀ x₀)
  let w' : ℝ → ℝ := derivWithin w (Icc 0 tf)
  have hw'_eq_Vv : ∀ τ ∈ Icc 0 tf, Vv v₀ τ = w' τ := by
    have h_ioo : EqOn (Vv v₀) w' (Ioo 0 tf) := fun τ hτ ↦ by
      have hU_open : O₁ ×ˢ Ioo 0 tf ∈ 𝓝 (v₀, τ) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hv₀, hτ⟩
      have hX_at : ContDiffAt ℝ 2 X.uncurry (v₀, τ) :=
        (hX.contDiffWithinAt ⟨hv₀, Ioo_subset_Icc_self hτ⟩).contDiffAt
          (mem_of_superset hU_open (prod_mono_right Ioo_subset_Icc_self))
      obtain ⟨h1, h2⟩ := mixed_partial_comm_at hX_at
      have hV_eq_d : ∀ᶠ v in 𝓝 v₀, V v τ = deriv (fun s ↦ X v s) τ :=
        Filter.Eventually.of_forall fun _ ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)
      have hVv_eq : Vv v₀ τ = fderiv ℝ (fderiv ℝ X.uncurry) (v₀, τ) (0, 1) (1, 0) :=
        (h1.congr_of_eventuallyEq hV_eq_d).deriv
      have hw'_eq : w' τ = fderiv ℝ (fderiv ℝ X.uncurry) (v₀, τ) (0, 1) (1, 0) := by
        dsimp only [w']; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]; exact h2.deriv
      exact hVv_eq.trans hw'_eq.symm
    have hVv_c' : ContinuousOn (Vv v₀) (Icc 0 tf) :=
      hVv_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ h ↦ ⟨hv₀, h⟩
    have hw'_c : ContinuousOn w' (Icc 0 tf) := hw_cd.continuousOn_derivWithin hu le_rfl
    exact fun τ hτ ↦ (EqOn.of_subset_closure h_ioo hVv_c' hw'_c Ioo_subset_Icc_self
      (closure_Ioo htf.ne).ge) hτ
  have hhz : ContDiffOn ℝ 1 z (Icc 0 tf) :=
    contDiffOn_id.prodMk ((hx_cd.of_le one_le_two).prodMk
      ((hx_cd.derivWithin hu le_rfl).prodMk hS₀_cd))
  let B : ℝ → ℝ := fun τ ↦ herglotzDerivS L (z τ)
  let p₀ : ℝ → ℝ := fun τ ↦ herglotzGradV L (z τ)
  let q₀ : ℝ → ℝ := fun τ ↦ herglotzGradQ L (z τ)
  have hB_cd : ContDiffOn ℝ 1 B (Icc 0 tf) :=
    (contDiff_herglotzDerivS (m := 1) hL2).comp_contDiffOn hhz
  have hp₀_cd : ContDiffOn ℝ 1 p₀ (Icc 0 tf) :=
    (contDiff_herglotzGradV (m := 1) hL2).comp_contDiffOn hhz
  have hq₀_c : ContinuousOn q₀ (Icc 0 tf) :=
    (contDiff_herglotzGradQ (m := 0) hL1).continuous.comp_continuousOn hhz.continuousOn
  have hP_op : ContDiffOn ℝ 1 (fun τ ↦ herglotzP L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzP (m := 1) hL).comp_contDiffOn hhz
  have hQ_op : ContDiffOn ℝ 1 (fun τ ↦ herglotzQ L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzQ (m := 1) hL).comp_contDiffOn hhz
  have hR0_op : ContDiffOn ℝ 1 (fun τ ↦ herglotzR0 L (z τ)) (Icc 0 tf) :=
    (contDiff_herglotzR0 (m := 1) hL).comp_contDiffOn hhz
  have hP_cd : ContDiffOn ℝ 1 P (Icc 0 tf) :=
    (hP_op.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hQ_cd : ContDiffOn ℝ 1 Q (Icc 0 tf) :=
    (hQ_op.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hBP : ContDiffOn ℝ 1 (fun τ ↦ B τ • herglotzP L (z τ)) (Icc 0 tf) := by
    have heq : (fun τ ↦ B τ • herglotzP L (z τ)) = fun τ ↦
        ((lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ)) (B τ)).comp (herglotzP L (z τ)) := by
      ext; rfl
    rw [heq]
    exact (((lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      hB_cd).clm_comp hP_op)
  have hR_c : ContinuousOn R (Icc 0 tf) := by
    have heq : R = fun τ ↦ herglotzR0 L (z τ) 1 1 + B τ * Q τ + (1 / 4 : ℝ) * B τ ^ 2 * P τ -
        (1 / 2 : ℝ) * derivWithin (fun u ↦ B u • herglotzP L (z u)) (Icc 0 tf) τ 1 1 := by
      ext τ; simp only [R, Q, P, B, herglotzR_def, sub_apply, add_apply, smul_apply, flip_apply,
        smul_eq_mul, z]; ring
    rw [heq]
    exact ((((hR0_op.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      (hB_cd.continuousOn.mul hQ_cd.continuousOn)).add
      ((continuousOn_const.mul (hB_cd.continuousOn.pow 2)).mul hP_cd.continuousOn)).sub
      (continuousOn_const.mul (((hBP.continuousOn_derivWithin hu le_rfl).clm_apply
        continuousOn_const).clm_apply continuousOn_const))
  have hq_c : ContinuousOn q (Icc 0 tf) := (hQ_cd.continuousOn_derivWithin hu le_rfl).sub hR_c
  have hS_v_diff : ∀ r ∈ O₂, ∀ τ ∈ Icc 0 tf, HasDerivAt (fun u ↦ S u τ) (Sv r τ) r :=
    fun r _ τ hτ ↦ ((hS_cd τ hτ).differentiable one_ne_zero r).hasDerivAt
  have hZ_c : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, X p.1 p.2, V p.1 p.2, S p.1 p.2)) U₂ :=
    continuousOn_snd.prodMk ((hX.continuousOn.mono (prod_mono_left hO₂_sub)).prodMk
      ((hV_cd.continuousOn.mono (prod_mono_left hO₂_sub)).prodMk hS_c))
  have hZ_v_c : ContinuousOn (fun p : ℝ × ℝ ↦
      ((0 : ℝ), Xv p.1 p.2, Vv p.1 p.2, Sv p.1 p.2)) U₂ :=
    continuousOn_const.prodMk ((hXv_c.mono (prod_mono_left hO₂_sub)).prodMk
      ((hVv_c.mono (prod_mono_left hO₂_sub)).prodMk hS'_c))
  -- Step B: `σ t = Sv v₀ t` equals `p₀ t * w t` on `[0, tf]`
  let σ : ℝ → ℝ := Sv v₀
  have hσ_c : ContinuousOn σ (Icc 0 tf) :=
    hS'_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ h ↦ ⟨hv₀_2, h⟩
  have hS_int : ∀ r ∈ O₂, ∀ t ∈ Icc 0 tf,
      S r t = S r 0 + ∫ τ in (0 : ℝ)..t, L (τ, X r τ, V r τ, S r τ) := fun r hr t ht ↦ by
    have hsol := isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 (hS_sol r hr))
    have hF_rc : ContinuousOn (fun τ ↦ L (τ, X r τ, V r τ, S r τ)) (Icc 0 t) :=
      (hL1.continuous.comp_continuousOn (hZ_c.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hτ ↦ ⟨hr, hτ⟩)).mono (Icc_subset_Icc_right ht.2)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hsol.2.1.mono (Icc_subset_Icc_right ht.2)) (fun τ hτ ↦ by
        have hτ' : τ ∈ Icc 0 tf := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
        exact (hsol.2.2 τ hτ').hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)))
      (hF_rc.intervalIntegrable_of_Icc ht.1)
    linarith
  have hσ_eq : ∀ t ∈ Icc 0 tf, σ t = p₀ t * w t := by
    let F_S : ℝ → ℝ → ℝ := fun r τ ↦ L (τ, X r τ, V r τ, S r τ)
    let F_S' : ℝ → ℝ → ℝ := fun r τ ↦
      fderiv ℝ L (τ, X r τ, V r τ, S r τ) (0, Xv r τ, Vv r τ, Sv r τ)
    have hF_S_c : ContinuousOn (fun p : ℝ × ℝ ↦ F_S p.1 p.2) U₂ :=
      hL1.continuous.comp_continuousOn hZ_c
    have hF_S'_c : ContinuousOn (fun p : ℝ × ℝ ↦ F_S' p.1 p.2) U₂ :=
      ((hL1.continuous_fderiv one_ne_zero).comp_continuousOn hZ_c).clm_apply hZ_v_c
    have hS0_d : HasDerivAt (fun r ↦ S r 0) 0 v₀ :=
      (hasDerivAt_const v₀ s₀).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds hv₀_2) fun r hr ↦
          (isHerglotzActionSolOn_iff.1 (isPaperHerglotzAction_iff.1 (hS_sol r hr))).1)
    have hσ_int : ∀ t ∈ Icc 0 tf, σ t = ∫ τ in (0 : ℝ)..t, F_S' v₀ τ := fun t ht ↦ by
      have hd := hasDerivAt_add_integral_Ioo hv₀_2 hF_S_c hF_S'_c hS_int hS0_d
        (fun r hr τ hτ ↦ hasDerivAt_comp_quad hL1 (hX_v_d r (hO₂_sub hr) τ hτ).1
          (hV_v_d r (hO₂_sub hr) τ hτ).1 (hS_v_diff r hr τ hτ)) ht
      simpa only [zero_add] using (hS_v_diff v₀ hv₀_2 t ht).deriv.symm.trans hd.deriv
    have hF_S'_0c : ContinuousOn (F_S' v₀) (Icc 0 tf) :=
      hF_S'_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ h ↦ ⟨hv₀_2, h⟩
    have hσ_deriv : ∀ t ∈ Icc 0 tf, HasDerivWithinAt σ (F_S' v₀ t) (Icc 0 tf) t := fun t ht ↦
      have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
      (intervalIntegral.integral_hasDerivWithinAt_right
        ((hF_S'_0c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (hF_S'_0c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hF_S'_0c t ht)).congr hσ_int (hσ_int t ht)
    obtain ⟨S_v₀, hSv₀_sol, hEL_v₀⟩ := hEL v₀ hv₀
    have hSv₀_eq : EqOn S_v₀ S₀ (Icc 0 tf) :=
      (isPaperHerglotzAction_iff.1 hSv₀_sol).eqOn_Icc_of_contDiff hL1 htf
        (hx_cd.of_le one_le_two) (isPaperHerglotzAction_iff.1 hS₀)
    have hp₀_deriv : ∀ t ∈ Icc 0 tf, HasDerivWithinAt p₀ (q₀ t + B t * p₀ t) (Icc 0 tf) t := by
      intro t ht
      have hd := (hp₀_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have heq_p : EqOn (fun τ ↦ herglotzGradV L (τ, x τ, derivWithin x (Icc 0 tf) τ, S_v₀ τ))
          p₀ (Icc 0 tf) := fun τ hτ ↦ by dsimp [p₀, z, x]; rw [hSv₀_eq hτ]
      have hdv : derivWithin p₀ (Icc 0 tf) t = q₀ t + B t * p₀ t := by
        rw [← derivWithin_congr heq_p (heq_p ht), hEL_v₀ t ht, hSv₀_eq ht]; simp [q₀, B, p₀, z, x]
      exact hdv ▸ hd
    have h_diff_ode : ∀ t ∈ Icc 0 tf,
        HasDerivWithinAt (fun τ ↦ σ τ - p₀ τ * w τ)
          (0 + B t * (σ t - p₀ t * w t)) (Icc 0 tf) t := by
      intro t ht
      have h1 : F_S' v₀ t = q₀ t * w t + p₀ t * w' t + B t * σ t := by
        dsimp only [F_S']
        rw [hSv₀, fderiv_quad_zero_apply (hL1.differentiable one_ne_zero _)]
        have hV0 : V v₀ t = derivWithin x (Icc 0 tf) t := rfl
        have hq_d : deriv (fun q' ↦ L (t, q', V v₀ t, S₀ t)) (X v₀ t) = q₀ t := by
          dsimp [q₀, z, x]; rw [herglotzGradQ_def, gradient_eq_deriv', hV0]
        have hp_d : deriv (fun v' ↦ L (t, X v₀ t, v', S₀ t)) (V v₀ t) = p₀ t := by
          dsimp [p₀, z, x]; rw [herglotzGradV_def, gradient_eq_deriv', hV0]
        have hB_d : deriv (fun s' ↦ L (t, X v₀ t, V v₀ t, s')) (S₀ t) = B t := by
          dsimp [B, z, x]; rw [herglotzDerivS_def, hV0]
        rw [hq_d, hp_d, hB_d, hw'_eq_Vv t ht]
      have hw_d := (hw_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      exact ((hσ_deriv t ht).sub ((hp₀_deriv t ht).mul hw_d)).congr_deriv (by rw [h1]; ring)
    have h0_diff : σ 0 - p₀ 0 * w 0 = 0 := by
      rw [hσ_int 0 (left_mem_Icc.2 htf.le), intervalIntegral.integral_same, hw0, mul_zero,
        sub_zero]
    intro t ht
    have hsol := eq_exp_integral_mul_add_integral_of_hasDerivWithinAt htf continuousOn_const
      hB_cd.continuousOn (hσ_c.sub (hp₀_cd.continuousOn.mul hw_cd.continuousOn)) h_diff_ode t ht
    simp only [Pi.sub_apply, Pi.mul_apply] at hsol
    rw [h0_diff, zero_add] at hsol
    simp only [zero_mul, intervalIntegral.integral_zero, mul_zero] at hsol
    exact sub_eq_zero.1 hsol
  -- Step C: Differentiate `p_fam v t = p_fam v 0 + ∫_0^t qEL_fam v τ` w.r.t. `v` at `v₀`
  let p_fam : ℝ → ℝ → ℝ := fun r τ ↦ herglotzGradV L (τ, X r τ, V r τ, S r τ)
  let qEL_fam : ℝ → ℝ → ℝ := fun r τ ↦
    herglotzGradQ L (τ, X r τ, V r τ, S r τ) + herglotzDerivS L (τ, X r τ, V r τ, S r τ) *
      p_fam r τ
  let p₁ : ℝ → ℝ := fun τ ↦
    fderiv ℝ (herglotzGradV L) (z τ) (0, w τ, w' τ, p₀ τ * w τ)
  let p_v : ℝ → ℝ → ℝ := fun r τ ↦
    fderiv ℝ (herglotzGradV L) (τ, X r τ, V r τ, S r τ) (0, Xv r τ, Vv r τ, Sv r τ)
  let qEL_v : ℝ → ℝ → ℝ := fun r τ ↦
    fderiv ℝ (fun w₀ ↦ herglotzGradQ L w₀ + herglotzDerivS L w₀ * herglotzGradV L w₀)
      (τ, X r τ, V r τ, S r τ) (0, Xv r τ, Vv r τ, Sv r τ)
  have hgv_cd : ContDiff ℝ 2 (herglotzGradV L) := contDiff_herglotzGradV (m := 2) hL
  have hgq_cd : ContDiff ℝ 2 (herglotzGradQ L) := contDiff_herglotzGradQ (m := 2) hL
  have hB_glob_cd : ContDiff ℝ 2 (herglotzDerivS L) := contDiff_herglotzDerivS (m := 2) hL
  have hqEL_cd : ContDiff ℝ 2
      (fun w₀ ↦ herglotzGradQ L w₀ + herglotzDerivS L w₀ * herglotzGradV L w₀) :=
    hgq_cd.add (hB_glob_cd.mul hgv_cd)
  have hp_int : ∀ r ∈ O₂, ∀ t ∈ Icc 0 tf,
      p_fam r t = p_fam r 0 + ∫ τ in (0 : ℝ)..t, qEL_fam r τ := fun r hr t ht ↦ by
    have hr' := hO₂_sub hr
    obtain ⟨S_r, hSr_sol, hEL_r⟩ := hEL r hr'
    have hXr_cd : ContDiffOn ℝ 2 (X r) (Icc 0 tf) :=
      hX.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ h ↦ ⟨hr', h⟩
    have hSr_eq : EqOn S_r (S r) (Icc 0 tf) :=
      (isPaperHerglotzAction_iff.1 hSr_sol).eqOn_Icc_of_contDiff hL1 htf
        (hXr_cd.of_le one_le_two) (isPaperHerglotzAction_iff.1 (hS_sol r hr))
    have hS_r_cd : ContDiffOn ℝ 1 (S r) (Icc 0 tf) :=
      (isPaperHerglotzAction_iff.1 (hS_sol r hr)).contDiffOn hL1.continuous htf
        (hXr_cd.of_le one_le_two)
    have hVr_cd : ContDiffOn ℝ 1 (V r) (Icc 0 tf) :=
      hV_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hτ ↦ ⟨hr', hτ⟩
    have hpf_cd : ContDiffOn ℝ 1 (p_fam r) (Icc 0 tf) :=
      (hgv_cd.of_le one_le_two).comp_contDiffOn (contDiffOn_id.prodMk
        ((hXr_cd.of_le one_le_two).prodMk (hVr_cd.prodMk hS_r_cd)))
    have hpf_congr : EqOn (fun τ ↦ herglotzGradV L (τ, X r τ, derivWithin (X r) (Icc 0 tf) τ,
        S_r τ)) (p_fam r) (Icc 0 tf) := fun τ hτ ↦ by
      dsimp only [p_fam, V]; rw [hSr_eq hτ]
    have hq_rc : ContinuousOn (qEL_fam r) (Icc 0 tf) :=
      hqEL_cd.continuous.comp_continuousOn (hZ_c.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hr, hτ⟩)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hpf_cd.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun τ hτ ↦ by
        have hτ' : τ ∈ Icc 0 tf := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
        have hd := (hpf_cd.differentiableOn one_ne_zero τ hτ').hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
        refine hd.congr_deriv ?_
        rw [← (hpf_cd.differentiableOn one_ne_zero τ hτ').hasDerivWithinAt.derivWithin (hu τ hτ'),
          ← derivWithin_congr hpf_congr (hpf_congr hτ'), hEL_r τ hτ', hSr_eq hτ']
        dsimp only [qEL_fam, p_fam, V]; rw [smul_eq_mul])
      ((hq_rc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    linarith
  have hp_v_eq : ∀ t ∈ Icc 0 tf, p_v v₀ t = p₁ t := fun t ht ↦ by
    have hσt := hσ_eq t ht; dsimp only [σ] at hσt
    dsimp only [p_v, p₁, z, x]
    rw [hSv₀, hw'_eq_Vv t ht, hσt]
  have hp₁_form : ∀ t ∈ Icc 0 tf, p₁ t = P t * w' t + Q t * w t := fun t _ ↦ by
    dsimp only [p₁]
    rw [fderiv_quad_zero_apply (hgv_cd.differentiable (by norm_num) _)]
    have hP_d : deriv (fun v' ↦ herglotzGradV L (t, x t, v', S₀ t)) (derivWithin x (Icc 0 tf) t) =
        P t := by
      dsimp only [P, z]
      rw [herglotzP_eq_1D, mul_one, mul_one]
      congr 1; ext v'; rw [herglotzGradV_def, gradient_eq_deriv']
    have hQ_d : deriv (fun q' ↦ herglotzGradV L (t, q', derivWithin x (Icc 0 tf) t, S₀ t)) (x t) +
        deriv (fun s' ↦ herglotzGradV L (t, x t, derivWithin x (Icc 0 tf) t, s')) (S₀ t) * p₀ t =
        Q t := by
      dsimp only [Q, p₀, z]
      rw [herglotzQ_eq_1D hL2 (z t) 1 1]
      simp only [herglotzGradV_def, gradient_eq_deriv', mul_one]; rfl
    rw [hP_d]; linear_combination w t * hQ_d
  have hqEL_form : ∀ t ∈ Icc 0 tf, qEL_v v₀ t =
      Q t * w' t + herglotzR0 L (z t) 1 1 * w t + B t * p₁ t := fun t ht ↦ by
    have hZ0 : (t, X v₀ t, V v₀ t, S v₀ t) = z t := by simp [z, x, V, hSv₀]
    have hσt : Sv v₀ t = p₀ t * w t := hσ_eq t ht
    have hd_prod : HasDerivAt (fun u ↦ qEL_fam u t)
        (fderiv ℝ (herglotzGradQ L) (z t) (0, w t, w' t, p₀ t * w t) +
          (fderiv ℝ (herglotzDerivS L) (z t) (0, w t, w' t, p₀ t * w t) * p₀ t +
            B t * p₁ t)) v₀ := by
      have h1 := hasDerivAt_comp_quad (hgq_cd.of_le one_le_two)
        (hX_v_d v₀ hv₀ t ht).1 (hV_v_d v₀ hv₀ t ht).1 (hS_v_diff v₀ hv₀_2 t ht)
      have h2 := hasDerivAt_comp_quad (hB_glob_cd.of_le one_le_two)
        (hX_v_d v₀ hv₀ t ht).1 (hV_v_d v₀ hv₀ t ht).1 (hS_v_diff v₀ hv₀_2 t ht)
      have h3 := hasDerivAt_comp_quad (hgv_cd.of_le one_le_two)
        (hX_v_d v₀ hv₀ t ht).1 (hV_v_d v₀ hv₀ t ht).1 (hS_v_diff v₀ hv₀_2 t ht)
      have hp_eq : fderiv ℝ (herglotzGradV L) (z t) (0, Xv v₀ t, Vv v₀ t, Sv v₀ t) = p₁ t := by
        dsimp only [p₁]; rw [hw'_eq_Vv t ht, hσt]
      rw [hZ0, hw'_eq_Vv t ht, hσt] at h1 h2
      rw [hZ0] at h3; rw [hp_eq] at h3
      exact (h1.add (h2.mul h3)).congr_deriv (by dsimp only [p₀, B]; rw [hZ0])
    have hd_comp := hasDerivAt_comp_quad (hqEL_cd.of_le one_le_two)
      (hX_v_d v₀ hv₀ t ht).1 (hV_v_d v₀ hv₀ t ht).1 (hS_v_diff v₀ hv₀_2 t ht)
    have hq_eq : qEL_v v₀ t =
        fderiv ℝ (herglotzGradQ L) (z t) (0, w t, w' t, p₀ t * w t) +
        fderiv ℝ (herglotzDerivS L) (z t) (0, w t, w' t, p₀ t * w t) * p₀ t + B t * p₁ t := by
      have h1 := hd_comp.unique hd_prod
      dsimp only [qEL_v]; rw [hZ0, hw'_eq_Vv t ht, hσt]
      rw [hZ0, hw'_eq_Vv t ht, hσt, ← add_assoc] at h1; exact h1
    rw [hq_eq, fderiv_quad_zero_apply (hgq_cd.differentiable (by norm_num) _),
      fderiv_quad_zero_apply (hB_glob_cd.differentiable (by norm_num) _)]
    let ψqv : ℝ × ℝ → ℝ := fun p ↦ L (t, p.1, p.2, S₀ t)
    let ψqs : ℝ × ℝ → ℝ := fun p ↦ L (t, p.1, derivWithin x (Icc 0 tf) t, p.2)
    let ψvs : ℝ × ℝ → ℝ := fun p ↦ L (t, x t, p.1, p.2)
    have hψqv : ContDiff ℝ 2 ψqv :=
      hL2.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
    have hψqs : ContDiff ℝ 2 ψqs :=
      hL2.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    have hψvs : ContDiff ℝ 2 ψvs :=
      hL2.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
    have hc1 := deriv_comm_2d hψqv (x t) (derivWithin x (Icc 0 tf) t)
    have hc2 := deriv_comm_2d hψqs (x t) (S₀ t)
    have hc3 := deriv_comm_2d hψvs (derivWithin x (Icc 0 tf) t) (S₀ t)
    have heq_Q : deriv (fun v' ↦ herglotzGradQ L (t, x t, v', S₀ t)) (derivWithin x (Icc 0 tf) t) +
        deriv (fun v' ↦ herglotzDerivS L (t, x t, v', S₀ t)) (derivWithin x (Icc 0 tf) t) * p₀ t =
        Q t := by
      dsimp only [Q, p₀, z]
      rw [herglotzQ_eq_1D hL2 (z t) 1 1]
      simp only [herglotzGradQ_def, herglotzGradV_def, herglotzDerivS_def, gradient_eq_deriv',
        mul_one]
      change deriv (fun v' ↦ deriv (fun q' ↦ ψqv (q', v')) (x t)) (derivWithin x (Icc 0 tf) t) +
        deriv (fun v' ↦ deriv (fun s' ↦ ψvs (v', s')) (S₀ t)) (derivWithin x (Icc 0 tf) t) *
          deriv (fun v ↦ L (t, x t, v, S₀ t)) (derivWithin x (Icc 0 tf) t) = _
      rw [← hc1, hc3]
    have heq_R0 : deriv (fun q' ↦ herglotzGradQ L (t, q', derivWithin x (Icc 0 tf) t, S₀ t)) (x t) +
        deriv (fun s' ↦ herglotzGradQ L (t, x t, derivWithin x (Icc 0 tf) t, s')) (S₀ t) * p₀ t +
        (deriv (fun q' ↦ herglotzDerivS L (t, q', derivWithin x (Icc 0 tf) t, S₀ t)) (x t) +
          deriv (fun s' ↦ herglotzDerivS L (t, x t, derivWithin x (Icc 0 tf) t, s')) (S₀ t) *
            p₀ t) * p₀ t = herglotzR0 L (z t) 1 1 := by
      rw [herglotzR0_eq_1D hL2 (z t) 1 1]
      simp only [herglotzGradQ_def, herglotzGradV_def, gradient_eq_deriv', mul_one, p₀, z]
      change _ + deriv (fun s' ↦ deriv (fun q' ↦ ψqs (q', s')) (x t)) (S₀ t) * _ + _ = _
      rw [← hc2]; simp only [ψqs, herglotzDerivS_def]; ring
    linear_combination w' t * heq_Q + w t * heq_R0
  have hp₁_deriv : ∀ t ∈ Icc 0 tf, HasDerivWithinAt p₁
      (Q t * w' t + herglotzR0 L (z t) 1 1 * w t + B t * p₁ t) (Icc 0 tf) t := by
    have hqEL_c : ContinuousOn (fun p : ℝ × ℝ ↦ qEL_fam p.1 p.2) U₂ :=
      hqEL_cd.continuous.comp_continuousOn hZ_c
    have hqEL'_c : ContinuousOn (fun p : ℝ × ℝ ↦ qEL_v p.1 p.2) U₂ :=
      ((hqEL_cd.of_le one_le_two).continuous_fderiv one_ne_zero).comp_continuousOn hZ_c |>.clm_apply
        hZ_v_c
    have hp_int_p1 : ∀ t ∈ Icc 0 tf, p₁ t = p₁ 0 + ∫ τ in (0 : ℝ)..t, qEL_v v₀ τ := fun t ht ↦ by
      have hd1 := hasDerivAt_add_integral_Ioo hv₀_2 hqEL_c hqEL'_c hp_int
        (hasDerivAt_comp_quad (hgv_cd.of_le one_le_two) (hX_v_d v₀ hv₀ 0 (left_mem_Icc.2 htf.le)).1
          (hV_v_d v₀ hv₀ 0 (left_mem_Icc.2 htf.le)).1
          (hS_v_diff v₀ hv₀_2 0 (left_mem_Icc.2 htf.le)))
        (fun r hr τ hτ ↦ hasDerivAt_comp_quad (hqEL_cd.of_le one_le_two)
          (hX_v_d r (hO₂_sub hr) τ hτ).1 (hV_v_d r (hO₂_sub hr) τ hτ).1
          (hS_v_diff r hr τ hτ)) ht
      have hd2 := hasDerivAt_comp_quad (hgv_cd.of_le one_le_two)
        (hX_v_d v₀ hv₀ t ht).1 (hV_v_d v₀ hv₀ t ht).1 (hS_v_diff v₀ hv₀_2 t ht)
      rw [← hp_v_eq 0 (left_mem_Icc.2 htf.le), ← hp_v_eq t ht]
      exact (hd2.unique hd1)
    have hqEL'_0c : ContinuousOn (qEL_v v₀) (Icc 0 tf) :=
      hqEL'_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ h ↦ ⟨hv₀_2, h⟩
    intro t ht
    have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
    have hprim : HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, qEL_v v₀ τ)
        (qEL_v v₀ t) (Icc 0 tf) t :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hqEL'_0c.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (hqEL'_0c.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hqEL'_0c t ht)
    exact ((hprim.const_add (p₁ 0)).congr (fun u hu_icc ↦ hp_int_p1 u hu_icc)
      (hp_int_p1 t ht)).congr_deriv (hqEL_form t ht)
  -- Step D: Exponential gauge transform `η` solves `IsSturmLiouvilleSolOn P q η u₁ (Icc 0 tf)`
  let E_neg : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, B s)
  have hE_d : ∀ t ∈ Icc 0 tf,
      HasDerivWithinAt E_neg (-(1 / 2 : ℝ) * B t * E_neg t) (Icc 0 tf) t := fun t ht ↦
    hasDerivWithinAt_exp_integral hB_cd.continuousOn ht
  have hE_cd : ContDiffOn ℝ 1 E_neg (Icc 0 tf) :=
    (contDiffOn_one_iff_derivWithin hu).2 ⟨fun t ht ↦ (hE_d t ht).differentiableWithinAt,
      ((continuousOn_const.mul hB_cd.continuousOn).mul (fun t ht ↦
        (hE_d t ht).continuousWithinAt)).congr fun t ht ↦ (hE_d t ht).derivWithin (hu t ht)⟩
  have hη_eq : η = fun t ↦ E_neg t * w t := funext fun t ↦ by
    dsimp only [η]; rw [paperGaugeEta_apply, smul_eq_mul]
  have hη_cd : ContDiffOn ℝ 1 η (Icc 0 tf) := hη_eq ▸ hE_cd.mul hw_cd
  have hη0 : η 0 = 0 := by rw [hη_eq]; simp [hw0]
  have hη_deriv : ∀ t ∈ Icc 0 tf,
      HasDerivWithinAt η (E_neg t * (w' t - (1 / 2 : ℝ) * B t * w t)) (Icc 0 tf) t := by
    intro t ht
    rw [hη_eq]
    exact ((hE_d t ht).mul (hw_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr_deriv
      (by ring)
  have hu₁_eq : ∀ t ∈ Icc 0 tf, u₁ t = E_neg t * (p₁ t - (Q t + (1 / 2 : ℝ) * B t * P t) * w t) :=
    fun t ht ↦ by
      dsimp only [u₁]
      rw [(hη_deriv t ht).derivWithin (hu t ht), hp₁_form t ht]; ring
  have hu₁_0 : u₁ 0 = P 0 * deriv (fun v ↦ derivWithin (X v) (Icc 0 tf) 0) v₀ := by
    have hVv0 : Vv v₀ 0 = deriv (fun v ↦ derivWithin (X v) (Icc 0 tf) 0) v₀ := rfl
    dsimp only [u₁]
    rw [(hη_deriv 0 (left_mem_Icc.2 htf.le)).derivWithin (hu 0 (left_mem_Icc.2 htf.le)),
      hw0, mul_zero, sub_zero, show E_neg 0 = 1 by simp [E_neg], one_mul,
      ← hw'_eq_Vv 0 (left_mem_Icc.2 htf.le), hVv0]
  have hSL : ODE.IsSturmLiouvilleSolOn P q η u₁ (Icc 0 tf) := by
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t ht
    have hP_pos_t : 0 < P t := hP_pos t ht
    have hη_left : HasDerivWithinAt η (u₁ t / P t) (Icc 0 tf) t := by
      have hu₁_d : u₁ t / P t = derivWithin η (Icc 0 tf) t := by
        dsimp only [u₁]; rw [mul_div_cancel_left₀ _ hP_pos_t.ne']
      rw [hu₁_d]
      exact (hη_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hBP_1d : derivWithin (fun τ ↦ B τ * P τ) (Icc 0 tf) t =
        derivWithin (fun τ ↦ B τ • herglotzP L (z τ)) (Icc 0 tf) t 1 1 := by
      let ev : (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
          (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ))
      have hev : ev ∘ (fun τ ↦ B τ • herglotzP L (z τ)) = fun τ ↦ B τ * P τ := by
        ext τ; simp [ev, P, smul_eq_mul]
      have h1 := ((ev.hasFDerivAt.comp_hasDerivWithinAt t
        ((hBP.differentiableOn one_ne_zero t ht).hasDerivWithinAt)).derivWithin (hu t ht))
      rw [hev] at h1; simpa [ev] using h1
    have hK_d : HasDerivWithinAt (fun τ ↦ Q τ + (1 / 2 : ℝ) * B τ * P τ)
        (derivWithin Q (Icc 0 tf) t +
          (1 / 2 : ℝ) * derivWithin (fun τ ↦ B τ • herglotzP L (z τ)) (Icc 0 tf) t 1 1)
        (Icc 0 tf) t := by
      have hBP_mul : ContDiffOn ℝ 1 (fun τ ↦ B τ * P τ) (Icc 0 tf) := hB_cd.mul hP_cd
      have h1 := (hQ_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have h2 := ((hBP_mul.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_mul
        (1 / 2 : ℝ))
      refine (h1.add h2).congr (fun τ _ ↦ by simp only [Pi.add_apply]; ring)
        (by simp only [Pi.add_apply]; ring) |>.congr_deriv ?_
      rw [hBP_1d]
    have h_br : HasDerivWithinAt (fun τ ↦ p₁ τ - (Q τ + (1 / 2 : ℝ) * B τ * P τ) * w τ)
        (Q t * w' t + herglotzR0 L (z t) 1 1 * w t + B t * p₁ t -
          ((derivWithin Q (Icc 0 tf) t +
            (1 / 2 : ℝ) * derivWithin (fun τ ↦ B τ • herglotzP L (z τ)) (Icc 0 tf) t 1 1) * w t +
            (Q t + (1 / 2 : ℝ) * B t * P t) * w' t)) (Icc 0 tf) t :=
      (hp₁_deriv t ht).sub (hK_d.mul (hw_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt)
    have hu₁_right : HasDerivWithinAt u₁ (-(q t * η t)) (Icc 0 tf) t := by
      refine (((hE_d t ht).mul h_br).congr (fun τ hτ ↦ hu₁_eq τ hτ)
        (hu₁_eq t ht)).congr_deriv ?_
      have hR_val : R t = herglotzR0 L (z t) 1 1 + B t * Q t + (1 / 4 : ℝ) * B t ^ 2 * P t -
          (1 / 2 : ℝ) * derivWithin (fun τ ↦ B τ • herglotzP L (z τ)) (Icc 0 tf) t 1 1 := by
        simp only [R, Q, P, B, herglotzR_def, sub_apply, add_apply, smul_apply, flip_apply,
          smul_eq_mul, z]; ring
      have hp1t := hp₁_form t ht
      have hηt : η t = E_neg t * w t := by rw [hη_eq]
      dsimp only [q]
      rw [hR_val, hηt, hp1t]
      ring
    exact ⟨hP_pos_t, hη_left, hu₁_right⟩
  exact ⟨hx_cd, hS₀_cd, hw_cd, hw0, hη_cd, hη0, hP_cd, hq_c, hSL, hu₁_0,
    fun t ht ↦ (hX_v_d v₀ hv₀ t ht).1.differentiableAt, fun t _ ↦ by
      rw [hη_eq, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']⟩

end Papers.arxiv_2205_10318

end
