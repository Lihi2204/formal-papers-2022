module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v1), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.CondatVuPPA
public import Papers.arxiv_2203_00252.Merit

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convergence Analysis of Bregman Condat–Vũ Splitting (Section 5.2)

Formalizes Section 5.2 of Xin Jiang and Lieven Vandenberghe,
*"Bregman three-operator splitting methods"* (`arXiv:2203.00252`), proved under standard Lean
axioms:

* One-iteration inequalities `unifiedBregmanCVStep_one_iter` `(e-bcv-conv-i)`,
  `bregmanPrimalCVStep_one_iter`, `bregmanDualCVStep_one_iter`, and
  `unifiedBregmanCVStep_one_iter_le`.
* Cesàro average `ergodicAvg` `(e-bcv-avg)`, `O(1/k)` ergodic bounds
  `unifiedBregmanCVSeq_ergodic_le` `(e-bcv-conv)`, saddle-point specialization, and
  `unifiedBregmanCVSeq_meritFun_ergodic_le` / `_saddle_le`.
* Fejér monotonicity `unifiedBregmanCVSeq_fejer` `(e-bcv-fejer)`, iterate boundedness
  `(e-bcv-bounded)`, finite-sum bound, summability, and residual convergence to zero.
* Finite-dimensional iterate convergence `unifiedBregmanCVSeq_tendsto_optimal`.
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Filter Set Topology
open TauCeti (IsDualNormPair fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section PrivateHelpers

private lemma convexOn_tangent_le_cv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {D : Set E} {h : E → ℝ} (hh : ConvexOn ℝ D h) {x y : E} (hx : x ∈ D)
    (hy : y ∈ D) (hd : DifferentiableAt ℝ h x) : h x + ⟪gradient h x, y - x⟫_ℝ ≤ h y := by
  let g : ℝ → ℝ := fun t ↦ h (x + t • (y - x))
  have hg : HasDerivAt g ⟪gradient h x, y - x⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf' : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasDerivAt g (fderiv ℝ h x (y - x)) 0 := hf'.comp_hasDerivAt 0 hline
    rwa [hd.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at hcomp
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, slope g 0 t ≤ h y - h x := fun t ht ↦ by
    have hm := hh.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hm
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero, smul_eq_mul] at hm ⊢
    rw [div_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    hg.hasDerivWithinAt) (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)]

private lemma sum_Icc_one_eq_range {G : Type*} [AddCommMonoid G] (u : ℕ → G) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, u i = ∑ j ∈ Finset.range k, u (j + 1) := by
  induction k with | zero => simp | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma sum_Icc_inv_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_inv_cancel₀ hk_pos.ne']

private lemma pdDistVariant_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φP : E → EReal} {φD : F → EReal}
    {p pStar : E → ℝ} {q qStar : F → ℝ} (hp : IsDualNormPair p pStar)
    (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u)
    (hP : IsBregmanStrongConvex φP p) (hD : IsBregmanStrongConvex φD q) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : 0 < σ) (hcond : σ * τ * (dualPairOpNorm p q A) ^ 2 ≤ 1) (variant : BregmanCVVariant)
    {x x' : E} {z z' : F} (hx : x ∈ effDom φP) (hx' : x' ∈ interior (effDom φP))
    (hz : z ∈ effDom φD) (hz' : z' ∈ interior (effDom φD)) :
    0 ≤ pdDistVariant variant φP φD A τ σ x z x' z' := by
  cases variant
  · rw [pdDistVariant_primal]; exact pdDistMinus_nonneg hp hq hbdd hP hD hτ hσ hcond hx hx' hz hz'
  · rw [pdDistVariant_dual]; exact pdDistPlus_nonneg hp hq hbdd hP hD hτ hσ hcond hx hx' hz hz'

private lemma pdTildeDistVariant_nonneg {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φP : E → EReal} {φD : F → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    {q qStar : F → ℝ} (hp : IsDualNormPair p pStar) (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u)
    (hP : IsBregmanStrongConvex φP p) (hD : IsBregmanStrongConvex φD q) {L : ℝ}
    (hL : IsRelativelySmooth φP D h L) {τ σ : ℝ} (hstep : CondatVuStepCond p q A L τ σ)
    (variant : BregmanCVVariant) {x x' : E} {z z' : F} (hx : x ∈ effDom φP)
    (hx' : x' ∈ interior (effDom φP)) (hz : z ∈ effDom φD) (hz' : z' ∈ interior (effDom φD)) :
    0 ≤ pdTildeDistVariant variant φP φD h A τ σ x z x' z' := by
  cases variant
  · rw [pdTildeDistVariant_primal]
    exact pdDistPrimalCV_nonneg hp hq hbdd hP hD hL hstep hx hx' hz hz'
  · rw [pdTildeDistVariant_dual]
    exact pdDistDualCV_nonneg hp hq hbdd hP hD hL hstep hx hx' hz hz'

private lemma lagrangian_sub_lagrangian_nonneg_of_isOptimalPair {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : E → EReal} {g : F → EReal} {D : Set E}
    {h : E → ℝ} {A : E →L[ℝ] F} (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f g D h A xStar zStar) {x : E} (hx : x ∈ effDom f ∩ D)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g)) :
    0 ≤ lagrangian f g h A x zStar - lagrangian f g h A xStar z := by
  obtain ⟨hxS_D, hsub_f, hsub_g⟩ := isOptimalPair_iff.1 hopt
  have hf_inc := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hsub_f
    (mem_effDom_iff.1 hx.1)
  rw [innerₗ_apply_apply, inner_neg_right, inner_add_right, adjoint_inner_right,
    real_inner_comm (gradient h xStar) (x - xStar), real_inner_comm zStar (A (x - xStar)),
    map_sub, inner_sub_right] at hf_inc
  have hg_inc := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ F) hsub_g
    (mem_effDom_iff.1 hz)
  rw [innerₗ_apply_apply, inner_sub_left] at hg_inc
  have hh_tang := convexOn_tangent_le_cv hh_conv hxS_D hx.2 (hh_diff xStar hxS_D)
  rw [lagrangian_apply, lagrangian_apply]; linarith

private lemma bregmanDist_continuousOn_effDom {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → EReal}
    (hcont : ContinuousOn (fun x ↦ (φ x).toReal) (effDom φ)) {y : E}
    (hy : DifferentiableAt ℝ (fun u ↦ (φ u).toReal) y) :
    ContinuousOn (fun x ↦ bregmanDist φ x y) (effDom φ) :=
  (hcont.sub (by fun_prop : Continuous fun x : E ↦
    (φ y).toReal + ⟪gradient (fun u ↦ (φ u).toReal) y, x - y⟫_ℝ).continuousOn).congr fun x _ ↦ by
      dsimp only [Pi.sub_apply]; rw [bregmanDist_eq_inner hy x]; ring

private lemma iSup_sub_iInf_le_coe_of_forall {α β : Type*} {X : Set α} {Z : Set β}
    {u : β → EReal} {v : α → EReal} {c : ℝ}
    (hle : ∀ z' ∈ Z, ∀ x' ∈ X, u z' - v x' ≤ (c : EReal)) :
    (⨆ z' ∈ Z, u z') - (⨅ x' ∈ X, v x') ≤ (c : EReal) := by
  set S := ⨆ z' ∈ Z, u z'; set I := ⨅ x' ∈ X, v x'
  by_cases hI_top : I = ⊤; · rw [hI_top, EReal.sub_top]; exact bot_le
  by_cases hS_bot : S = ⊥; · rw [hS_bot, EReal.bot_sub]; exact bot_le
  obtain ⟨x₀, hx₀X, hx₀_top⟩ : ∃ x' ∈ X, v x' ≠ ⊤ := by_contra fun h ↦ by
    push Not at h; exact hI_top (eq_top_iff.2 (le_iInf₂ fun x hx ↦ (h x hx).ge))
  obtain ⟨z₀, hz₀Z, _⟩ : ∃ z' ∈ Z, u z' ≠ ⊥ := by_contra fun h ↦ by
    push Not at h; exact hS_bot (eq_bot_iff.2 (iSup₂_le fun z hz ↦ (h z hz).le))
  have hne_bot : ∀ x' ∈ X, v x' ≠ ⊥ := fun x' hx' hb ↦ by
    have hzx := hle z₀ hz₀Z x' hx'; rw [hb, sub_eq_add_neg, EReal.neg_bot] at hzx
    cases hz : u z₀ <;> simp_all
  have hS_le : ∀ x' ∈ X, v x' ≠ ⊤ → S ≤ (c : EReal) + v x' := fun x' hx' hvt ↦
    iSup₂_le fun z' hz' ↦ by
      have h' := hle z' hz' x' hx'
      rw [← EReal.coe_toReal hvt (hne_bot x' hx')] at h' ⊢
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).1 h'
  have hS_top : S ≠ ⊤ := fun hSt ↦ EReal.coe_ne_top (c + (v x₀).toReal) (top_le_iff.1 (by
    have h0 := hS_le x₀ hx₀X hx₀_top
    rwa [hSt, ← EReal.coe_toReal hx₀_top (hne_bot x₀ hx₀X), ← EReal.coe_add] at h0))
  have hI_ge : ((S.toReal - c : ℝ) : EReal) ≤ I := le_iInf₂ fun x' hx' ↦ by
    rcases eq_or_ne (v x') ⊤ with hvt | hvt; · rw [hvt]; exact le_top
    have hS_x := hS_le x' hx' hvt; have hvb := hne_bot x' hx'
    rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hvt hvb, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hS_x
    rw [← EReal.coe_toReal hvt hvb, EReal.coe_le_coe_iff]; linarith
  have hI_bot : I ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hI_ge.trans_eq hb))
  rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hI_top hI_bot, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  rw [← EReal.coe_toReal hI_top hI_bot, EReal.coe_le_coe_iff] at hI_ge; linarith

private lemma tendsto_zero_of_dualNorm_sq_le {V : Type*} [NormedAddCommGroup V] {q : V → ℝ}
    {cq c : ℝ} (hcq : 0 < cq) (hq_le : ∀ v, cq * ‖v‖ ≤ q v) (hc : 0 < c) {u : ℕ → V}
    {d : ℕ → ℝ} (hle : ∀ k, c * (q (u k)) ^ 2 ≤ d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hd.const_mul (c * cq ^ 2)⁻¹) (fun _ ↦ sq_nonneg _) fun k ↦ by
        have hq_sq : cq ^ 2 * ‖u k‖ ^ 2 ≤ (q (u k)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (hq_le (u k)) 2
        rw [le_inv_mul_iff₀ (by positivity)]; nlinarith [hle k]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

private lemma norm_le_sqrt_of_dualNorm_sq_le {V : Type*} [NormedAddCommGroup V] {q : V → ℝ}
    {cq c D0 : ℝ} (hcq : 0 < cq) (hq_le : ∀ v, cq * ‖v‖ ≤ q v) (hc : 0 < c) {v : V}
    (hle : c * (q v) ^ 2 ≤ D0) : ‖v‖ ≤ Real.sqrt (D0 / (c * cq ^ 2)) := by
  have hD0 : 0 ≤ D0 := (mul_nonneg hc.le (sq_nonneg _)).trans hle
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), le_div_iff₀ (by positivity)]
  have hq_sq : cq ^ 2 * ‖v‖ ^ 2 ≤ (q v) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) (hq_le v) 2
  nlinarith

end PrivateHelpers

/-! ### One-Iteration Analysis -/

section OneIteration

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Unified one-iteration Lagrangian inequality for Bregman primal and dual Condat–Vũ. -/
theorem unifiedBregmanCVStep_one_iter (variant : BregmanCVVariant)
    {φP f : E → EReal} {φD g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hdom : effDom φP ⊆ D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {x₀ x₁ : E} {z₀ z₁ : F}
    (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
    (hstep : IsUnifiedBregmanCVStep variant φP φD f g h A τ σ x₀ z₀ x₁ z₁)
    {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A x₁ z - lagrangian f g h A x z₁ ≤
      pdDistVariant variant φP φD A τ σ x z x₀ z₀ -
        pdDistVariant variant φP φD A τ σ x z x₁ z₁ -
        pdTildeDistVariant variant φP φD h A τ σ x₁ z₁ x₀ z₀ := by
  obtain ⟨hstep_p, hstep_d⟩ := (isUnifiedBregmanCVStep_def variant ..).1 hstep
  obtain ⟨y₀, hy₀⟩ := hg_prop
  have hp_div : (f x₁).toReal - (f x).toReal ≤
      τ⁻¹ * (bregmanDist φP x x₀ - bregmanDist φP x₁ x₀ - bregmanDist φP x x₁) +
        ⟪adjoint A (cvZtilde variant z₀ z₁), x - x₁⟫_ℝ + ⟪gradient h x₀, x - x₁⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left (bregmanProx_smul_three_point hφP_conv hφP_diff hf_bot
      hf_conv hτ hx₀ hstep_p hx) (inv_nonneg.2 hτ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul, mul_add, real_inner_smul_left,
      ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul, inner_add_left] at hm; linarith
  have hd_div : (fenchelConjugate (innerₗ F) g z₁).toReal -
      (fenchelConjugate (innerₗ F) g z).toReal ≤
      σ⁻¹ * (bregmanDist φD z z₀ - bregmanDist φD z₁ z₀ - bregmanDist φD z z₁) -
        ⟪z - z₁, A (cvXtilde variant x₀ x₁)⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left (bregmanProx_smul_three_point hφD_conv hφD_diff
      (fun v ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀ v)
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g) hσ hz₀ hstep_d hz)
      (inv_nonneg.2 hσ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, mul_add, inner_neg_left,
      real_inner_smul_left, mul_neg, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul] at hm
    linarith [real_inner_comm (A (cvXtilde variant x₀ x₁)) (z - z₁)]
  have hh_tang := convexOn_tangent_le_cv hh_conv (hdom (interior_subset hx₀)) (hdom hx.2)
    (hh_diff x₀ (hdom (interior_subset hx₀)))
  have hh_diff_eq : ⟪gradient h x₀, x - x₁⟫_ℝ =
      ⟪gradient h x₀, x - x₀⟫_ℝ - ⟪gradient h x₀, x₁ - x₀⟫_ℝ := by rw [← inner_sub_right]; abel_nf
  rw [lagrangian_apply, lagrangian_apply]
  cases variant
  · have hcross : ⟪adjoint A (cvZtilde .primal z₀ z₁), x - x₁⟫_ℝ -
          ⟪z - z₁, A (cvXtilde .primal x₀ x₁)⟫_ℝ + ⟪z, A x₁⟫_ℝ - ⟪z₁, A x⟫_ℝ =
        -⟪z - z₀, A (x - x₀)⟫_ℝ + ⟪z - z₁, A (x - x₁)⟫_ℝ + ⟪z₁ - z₀, A (x₁ - x₀)⟫_ℝ := by
      rw [cvZtilde_primal, cvXtilde_primal, adjoint_inner_left, two_nsmul]
      simp only [map_sub, map_add, inner_add_right, inner_sub_left, inner_sub_right]; ring
    rw [pdDistVariant_primal, pdTildeDistVariant_primal, pdDistPrimalCV_def,
      pdDistMinus_def, pdDistMinus_def, pdDistMinus_def]; linarith
  · have hcross : ⟪adjoint A (cvZtilde .dual z₀ z₁), x - x₁⟫_ℝ -
          ⟪z - z₁, A (cvXtilde .dual x₀ x₁)⟫_ℝ + ⟪z, A x₁⟫_ℝ - ⟪z₁, A x⟫_ℝ =
        ⟪z - z₀, A (x - x₀)⟫_ℝ - ⟪z - z₁, A (x - x₁)⟫_ℝ - ⟪z₁ - z₀, A (x₁ - x₀)⟫_ℝ := by
      rw [cvZtilde_dual, cvXtilde_dual, adjoint_inner_left, two_nsmul]
      simp only [map_sub, inner_add_left, inner_sub_left, inner_sub_right]; ring
    rw [pdDistVariant_dual, pdTildeDistVariant_dual, pdDistDualCV_def,
      pdDistPlus_def, pdDistPlus_def, pdDistPlus_def]; linarith

section OneIterPrimalDual

variable {φP f : E → EReal} {φD g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F}
  {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
  (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
  (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
  (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
  (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
  (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hdom : effDom φP ⊆ D) (hh_conv : ConvexOn ℝ D h)
  (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {x₀ x₁ : E} {z₀ z₁ : F}
  (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
include hτ hσ hφP_conv hφP_diff hφD_conv hφD_diff hf_bot hf_conv hg_prop hdom hh_conv hh_diff
  hx₀ hz₀

/-- Explicit one-iteration Lagrangian inequality for the Bregman primal Condat–Vũ step. -/
theorem bregmanPrimalCVStep_one_iter (hstep : IsBregmanPrimalCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁)
    {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A x₁ z - lagrangian f g h A x z₁ ≤
      pdDistMinus φP φD A τ σ x z x₀ z₀ - pdDistMinus φP φD A τ σ x z x₁ z₁ -
        pdDistPrimalCV φP φD h A τ σ x₁ z₁ x₀ z₀ := by
  simpa only [pdDistVariant_primal, pdTildeDistVariant_primal] using
    unifiedBregmanCVStep_one_iter .primal hτ hσ hφP_conv hφP_diff hφD_conv hφD_diff hf_bot hf_conv
      hg_prop hdom hh_conv hh_diff hx₀ hz₀ ((isUnifiedBregmanCVStep_primal_iff ..).2 hstep) hx hz

/-- Explicit one-iteration Lagrangian inequality for the Bregman dual Condat–Vũ step. -/
theorem bregmanDualCVStep_one_iter (hstep : IsBregmanDualCVStep φP φD f g h A τ σ x₀ z₀ x₁ z₁)
    {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A x₁ z - lagrangian f g h A x z₁ ≤
      pdDistPlus φP φD A τ σ x z x₀ z₀ - pdDistPlus φP φD A τ σ x z x₁ z₁ -
        pdDistDualCV φP φD h A τ σ x₁ z₁ x₀ z₀ := by
  simpa only [pdDistVariant_dual, pdTildeDistVariant_dual] using
    unifiedBregmanCVStep_one_iter .dual hτ hσ hφP_conv hφP_diff hφD_conv hφD_diff hf_bot hf_conv
      hg_prop hdom hh_conv hh_diff hx₀ hz₀ ((isUnifiedBregmanCVStep_dual_iff ..).2 hstep) hx hz

end OneIterPrimalDual

/-- Telescoping one-iteration inequality under `CondatVuStepCond`. -/
theorem unifiedBregmanCVStep_one_iter_le (variant : BregmanCVVariant)
    {φP f : E → EReal} {φD g : F → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    {q qStar : F → ℝ} (hp : IsDualNormPair p pStar) (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u) {L τ σ : ℝ}
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hP : IsBregmanStrongConvex φP p) (hD : IsBregmanStrongConvex φD q)
    (hL : IsRelativelySmooth φP D h L) (hstep_cond : CondatVuStepCond p q A L τ σ)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {x₀ x₁ : E} {z₀ z₁ : F}
    (hx₀ : x₀ ∈ interior (effDom φP)) (hz₀ : z₀ ∈ interior (effDom φD))
    (hstep : IsUnifiedBregmanCVStep variant φP φD f g h A τ σ x₀ z₀ x₁ z₁)
    {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A x₁ z - lagrangian f g h A x z₁ ≤
      pdDistVariant variant φP φD A τ σ x z x₀ z₀ -
        pdDistVariant variant φP φD A τ σ x z x₁ z₁ := by
  obtain ⟨hτ, hσ, _⟩ := condatVuStepCond_iff.1 hstep_cond
  have h1 := unifiedBregmanCVStep_one_iter variant hτ hσ hφP_conv hφP_diff hφD_conv hφD_diff
    hf_bot hf_conv hg_prop (isRelativelySmooth_iff.1 hL).1 hh_conv hh_diff hx₀ hz₀ hstep hx hz
  have hint := isUnifiedBregmanCVStep_mem_interior hstep
  linarith [pdTildeDistVariant_nonneg hp hq hbdd hP hD hL hstep_cond variant
    (interior_subset hint.1) hx₀ (interior_subset hint.2) hz₀]

end OneIteration

section ErgodicAndFejer

/-- Cesàro ergodic average `(1 / k) • ∑ i ∈ Icc 1 k, u i` of a sequence `u : ℕ → V`. -/
def ergodicAvg {V : Type*} [AddCommMonoid V] [Module ℝ V] (u : ℕ → V) (k : ℕ) : V :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, u i

theorem ergodicAvg_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (u : ℕ → V) (k : ℕ) :
    ergodicAvg u k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, u i := (rfl)

@[simp, grind =] theorem ergodicAvg_apply {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (u : ℕ → V) (k : ℕ) : ergodicAvg u k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, u i := (rfl)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma ergodicAvg_mem_dom {f : E → EReal} {g : F → EReal} {D : Set E} {φP : E → EReal}
    {φD : F → EReal} {h : E → ℝ} {A : E →L[ℝ] F} {variant : BregmanCVVariant} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hdom : effDom φP ⊆ D)
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hh_conv : ConvexOn ℝ D h)
    {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ xSeq zSeq) {k : ℕ} (hk : 1 ≤ k) :
    ergodicAvg xSeq k ∈ effDom f ∩ D ∧
      ergodicAvg zSeq k ∈ effDom (fenchelConjugate (innerₗ F) g) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg k)
  have hsum_w := sum_Icc_inv_eq_one hk
  have hdom_f : Convex ℝ (effDom f) := by
    simpa [effDom_def] using TauCeti.convex_setOf_ne_top hf_conv
  have hdom_gs : Convex ℝ (effDom (fenchelConjugate (innerₗ F) g)) := by
    simpa [effDom_def] using
      TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) g)
  have hmem := (isUnifiedBregmanCVSeq_mem_interior hseq).2 hτ hσ
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [ergodicAvg_apply, Finset.smul_sum]
  · exact hdom_f.sum_mem (fun _ _ ↦ hk_nn) hsum_w fun i hi ↦ (hmem i (Finset.mem_Icc.1 hi).1).1.1
  · exact hh_conv.1.sum_mem (fun _ _ ↦ hk_nn) hsum_w fun i hi ↦
      hdom (interior_subset (hmem i (Finset.mem_Icc.1 hi).1).1.2)
  · exact hdom_gs.sum_mem (fun _ _ ↦ hk_nn) hsum_w fun i hi ↦ (hmem i (Finset.mem_Icc.1 hi).1).2.1

/-- Fejér monotonicity inequality for unified Bregman Condat–Vũ iterates around any optimal
pair `(xStar, zStar) ∈ effDom φP × effDom φD`. -/
theorem unifiedBregmanCVSeq_fejer {variant : BregmanCVVariant}
    {φP f : E → EReal} {φD g : F → EReal} {D : Set E} {h : E → ℝ} {A : E →L[ℝ] F} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hdom : effDom φP ⊆ D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f g D h A xStar zStar) (hxStar : xStar ∈ effDom φP)
    (hzStar : zStar ∈ effDom φD) {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ xSeq zSeq) (k : ℕ) :
    pdDistVariant variant φP φD A τ σ xStar zStar (xSeq (k + 1)) (zSeq (k + 1)) ≤
      pdDistVariant variant φP φD A τ σ xStar zStar (xSeq k) (zSeq k) -
        pdTildeDistVariant variant φP φD h A τ σ (xSeq (k + 1)) (zSeq (k + 1))
          (xSeq k) (zSeq k) := by
  have hxS := mem_effDom_iff.2
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (isOptimalPair_iff.1 hopt).2.1)
  have hzS := mem_effDom_iff.2
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ F) (isOptimalPair_iff.1 hopt).2.2)
  have hint := (isUnifiedBregmanCVSeq_mem_interior hseq).1
  have hmem := isUnifiedBregmanCVSeq_succ_mem_effDom_inter_interior hτ hσ hseq k
  have h1 := unifiedBregmanCVStep_one_iter variant hτ hσ hφP_conv hφP_diff hφD_conv hφD_diff
    hf_bot hf_conv hg_prop hdom hh_conv hh_diff (hint k).1 (hint k).2
    ((isUnifiedBregmanCVSeq_def ..).1 hseq |>.2.2 k) ⟨hxS, hxStar⟩ ⟨hzS, hzStar⟩
  linarith [lagrangian_sub_lagrangian_nonneg_of_isOptimalPair hh_conv hh_diff hopt
    ⟨hmem.1.1, hdom (interior_subset hmem.1.2)⟩ hmem.2.1]

section StepCondResults

variable {variant : BregmanCVVariant} {φP f : E → EReal} {φD g : F → EReal} {D : Set E}
  {h : E → ℝ} {p pStar : E → ℝ} {q qStar : F → ℝ} (hp : IsDualNormPair p pStar)
  (hq : IsDualNormPair q qStar) {A : E →L[ℝ] F}
  (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, ∀ v : F, ⟪v, A u⟫_ℝ ≤ M * q v * p u) {L τ σ : ℝ}
  (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
  (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
  (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
  (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
  (hP : IsBregmanStrongConvex φP p) (hD : IsBregmanStrongConvex φD q)
  (hL : IsRelativelySmooth φP D h L) (hstep_cond : CondatVuStepCond p q A L τ σ)
  (hf_bot : ∀ u, f u ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
  (hg_prop : ∃ y₀, g y₀ ≠ ⊤) (hh_conv : ConvexOn ℝ D h)
  (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) {xSeq : ℕ → E} {zSeq : ℕ → F}
  (hseq : IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ xSeq zSeq)
include hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP hD hL hstep_cond hf_bot hf_conv
  hg_prop hh_conv hh_diff hseq

section ErgodicRate

variable (hL_nn : 0 ≤ L) {k : ℕ} (hk : 1 ≤ k)
include hL_nn hk

/-- Ergodic `O(1/k)` Lagrangian convergence bound for unified Bregman Condat–Vũ. -/
theorem unifiedBregmanCVSeq_ergodic_le {x : E} (hx : x ∈ effDom f ∩ effDom φP)
    {z : F} (hz : z ∈ effDom (fenchelConjugate (innerₗ F) g) ∩ effDom φD) :
    lagrangian f g h A (ergodicAvg xSeq k) z - lagrangian f g h A x (ergodicAvg zSeq k) ≤
      (2 / (k : ℝ)) * (τ⁻¹ * bregmanDist φP x (xSeq 0) + σ⁻¹ * bregmanDist φD z (zSeq 0)) := by
  obtain ⟨hτ_pos, hσ_pos, _⟩ := condatVuStepCond_iff.1 hstep_cond
  have hcond_A := hstep_cond.mul_opNorm_sq_le_one hL_nn
  have hdom := (isRelativelySmooth_iff.1 hL).1
  have hint := (isUnifiedBregmanCVSeq_mem_interior hseq).1
  have hk_nn : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg k)
  have hsum_w := sum_Icc_inv_eq_one hk
  have hmem := (isUnifiedBregmanCVSeq_mem_interior hseq).2 hτ_pos hσ_pos
  have hjx : lagrangian f g h A (ergodicAvg xSeq k) z ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A (xSeq i) z := by
    have hj := (lagrangian_convex_left (g := g) A hf_bot hf_conv hh_conv z).map_sum_le
      (fun _ _ ↦ hk_nn) hsum_w fun i hi ↦ ⟨(hmem i (Finset.mem_Icc.1 hi).1).1.1,
        hdom (interior_subset (hmem i (Finset.mem_Icc.1 hi).1).1.2)⟩
    rw [ergodicAvg_apply, Finset.smul_sum]
    simpa only [smul_eq_mul, Finset.mul_sum] using hj
  have hjz : (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, lagrangian f g h A x (zSeq i) ≤
      lagrangian f g h A x (ergodicAvg zSeq k) := by
    have hj := (lagrangian_concave_right (f := f) (h := h) A hg_prop x).le_map_sum
      (fun _ _ ↦ hk_nn) hsum_w fun i hi ↦ (hmem i (Finset.mem_Icc.1 hi).1).2.1
    rw [ergodicAvg_apply, Finset.smul_sum]
    simpa only [smul_eq_mul, Finset.mul_sum] using hj
  set Dseq : ℕ → ℝ := fun j ↦ pdDistVariant variant φP φD A τ σ x z (xSeq j) (zSeq j)
  have hsum_le : ∑ i ∈ Finset.Icc 1 k,
      (lagrangian f g h A (xSeq i) z - lagrangian f g h A x (zSeq i)) ≤ Dseq 0 := by
    have ht := (Finset.sum_le_sum fun j _ ↦ unifiedBregmanCVStep_one_iter_le variant hp hq hbdd
      hφP_conv hφP_diff hφD_conv hφD_diff hP hD hL hstep_cond hf_bot hf_conv hg_prop hh_conv
      hh_diff (hint j).1 (hint j).2 ((isUnifiedBregmanCVSeq_def ..).1 hseq |>.2.2 j) hx
      hz).trans_eq (Finset.sum_range_sub' Dseq k)
    have hDk := pdDistVariant_nonneg hp hq hbdd hP hD hτ_pos hσ_pos hcond_A variant hx.2
      (hint k).1 hz.2 (hint k).2
    rw [sum_Icc_one_eq_range]; linarith
  have hD0_le : Dseq 0 ≤
      2 * (τ⁻¹ * bregmanDist φP x (xSeq 0) + σ⁻¹ * bregmanDist φD z (zSeq 0)) := by
    have hdel := abs_inner_le_weighted_bregmanDist hp hq hbdd hP hD hτ_pos hσ_pos zero_lt_one
      zero_lt_one (by simpa using hcond_A) hx.2 (hint 0).1 hz.2 (hint 0).2
    have habs := abs_le.1 (hdel.1.trans hdel.2); simp only [one_div] at habs
    cases variant <;> simp only [Dseq, pdDistVariant_primal, pdDistVariant_dual,
      pdDistMinus_def, pdDistPlus_def] <;> linarith [habs.1, habs.2]
  have hdiff := mul_le_mul_of_nonneg_left hsum_le hk_nn
  rw [Finset.sum_sub_distrib, mul_sub] at hdiff
  linarith [mul_le_mul_of_nonneg_left hD0_le hk_nn,
    show (k : ℝ)⁻¹ * (2 * (τ⁻¹ * bregmanDist φP x (xSeq 0) +
      σ⁻¹ * bregmanDist φD z (zSeq 0))) = (2 / (k : ℝ)) *
      (τ⁻¹ * bregmanDist φP x (xSeq 0) + σ⁻¹ * bregmanDist φD z (zSeq 0)) by ring]

/-- Saddle-point specialization of `unifiedBregmanCVSeq_ergodic_le`. -/
theorem unifiedBregmanCVSeq_ergodic_saddle_le {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar) (hxStar : xStar ∈ effDom φP)
    (hzStar : zStar ∈ effDom φD) :
    0 ≤ lagrangian f g h A (ergodicAvg xSeq k) zStar -
          lagrangian f g h A xStar (ergodicAvg zSeq k) ∧
      lagrangian f g h A (ergodicAvg xSeq k) zStar -
          lagrangian f g h A xStar (ergodicAvg zSeq k) ≤
        (2 / (k : ℝ)) *
          (τ⁻¹ * bregmanDist φP xStar (xSeq 0) + σ⁻¹ * bregmanDist φD zStar (zSeq 0)) := by
  obtain ⟨hτ_pos, hσ_pos, _⟩ := condatVuStepCond_iff.1 hstep_cond
  obtain ⟨hx_avg, hz_avg⟩ := ergodicAvg_mem_dom hτ_pos hσ_pos (isRelativelySmooth_iff.1 hL).1
    hf_conv hh_conv hseq hk
  obtain ⟨hxS_dom, hzS_dom, hmax_z, hmin_x⟩ := isSaddlePoint_iff.1 hsad
  have h1 := hmax_z (ergodicAvg zSeq k); have h2 := hmin_x (ergodicAvg xSeq k)
  rw [erealLagrangian_of_mem_mem hxS_dom hz_avg, erealLagrangian_of_mem_mem hxS_dom hzS_dom,
    EReal.coe_le_coe_iff] at h1
  rw [erealLagrangian_of_mem_mem hxS_dom hzS_dom, erealLagrangian_of_mem_mem hx_avg hzS_dom,
    EReal.coe_le_coe_iff] at h2
  exact ⟨by linarith, unifiedBregmanCVSeq_ergodic_le hp hq hbdd hφP_conv hφP_diff hφD_conv
    hφD_diff hP hD hL hstep_cond hf_bot hf_conv hg_prop hh_conv hh_diff hseq hL_nn hk
    ⟨hxS_dom.1, hxStar⟩ ⟨hzS_dom, hzStar⟩⟩

/-- Restricted merit-function `O(1/k)` convergence bound on compact subsets of `effDom`. -/
theorem unifiedBregmanCVSeq_meritFun_ergodic_le
    (hcontP : ContinuousOn (fun u ↦ (φP u).toReal) (effDom φP))
    (hcontD : ContinuousOn (fun v ↦ (φD v).toReal) (effDom φD))
    {X : Set E} {Z : Set F} (hX_comp : IsCompact X) (hZ_comp : IsCompact Z)
    (hX_sub : X ⊆ effDom φP) (hZ_sub : Z ⊆ effDom φD) :
    meritFun f g D h A X Z (ergodicAvg xSeq k) (ergodicAvg zSeq k) ≤
      (((2 / (k : ℝ)) * (τ⁻¹ * sSup ((fun x ↦ bregmanDist φP x (xSeq 0)) '' X) +
        σ⁻¹ * sSup ((fun z ↦ bregmanDist φD z (zSeq 0)) '' Z)) : ℝ) : EReal) := by
  obtain ⟨hτ_pos, hσ_pos, _⟩ := condatVuStepCond_iff.1 hstep_cond
  have hint_mem := (isUnifiedBregmanCVSeq_mem_interior hseq).1
  have hX_bdd := (hX_comp.image_of_continuousOn ((bregmanDist_continuousOn_effDom hcontP
    (hφP_diff _ (hint_mem 0).1)).mono hX_sub)).bddAbove
  have hZ_bdd := (hZ_comp.image_of_continuousOn ((bregmanDist_continuousOn_effDom hcontD
    (hφD_diff _ (hint_mem 0).2)).mono hZ_sub)).bddAbove
  obtain ⟨hx_avg, hz_avg⟩ := ergodicAvg_mem_dom hτ_pos hσ_pos (isRelativelySmooth_iff.1 hL).1
    hf_conv hh_conv hseq hk
  rw [meritFun_apply]
  refine iSup_sub_iInf_le_coe_of_forall fun z' hz'Z x' hx'X ↦ ?_
  by_cases hz' : z' ∈ effDom (fenchelConjugate (innerₗ F) g)
  · by_cases hx' : x' ∈ effDom f ∩ D
    · rw [erealLagrangian_of_mem_mem hx_avg hz', erealLagrangian_of_mem_mem hx' hz_avg,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have h1 := unifiedBregmanCVSeq_ergodic_le hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff
        hP hD hL hstep_cond hf_bot hf_conv hg_prop hh_conv hh_diff hseq hL_nn hk
        ⟨hx'.1, hX_sub hx'X⟩ ⟨hz', hZ_sub hz'Z⟩
      have hdx := le_csSup hX_bdd ⟨x', hx'X, rfl⟩; have hdz := le_csSup hZ_bdd ⟨z', hz'Z, rfl⟩
      exact h1.trans (by gcongr)
    · rw [erealLagrangian_of_notMem hx', EReal.sub_top]; exact bot_le
  · rw [erealLagrangian_of_mem_notMem hx_avg hz', EReal.bot_sub]; exact bot_le

/-- Restricted merit-function `O(1/k)` convergence with nonnegativity at any saddle point
in `X × Z`. -/
theorem unifiedBregmanCVSeq_meritFun_ergodic_saddle_le
    (hcontP : ContinuousOn (fun u ↦ (φP u).toReal) (effDom φP))
    (hcontD : ContinuousOn (fun v ↦ (φD v).toReal) (effDom φD))
    {X : Set E} {Z : Set F} (hX_comp : IsCompact X) (hZ_comp : IsCompact Z)
    (hX_sub : X ⊆ effDom φP) (hZ_sub : Z ⊆ effDom φD) {xStar : E} {zStar : F}
    (hsad : IsSaddlePoint f g D h A xStar zStar) (hxStar : xStar ∈ X) (hzStar : zStar ∈ Z) :
    0 ≤ meritFun f g D h A X Z (ergodicAvg xSeq k) (ergodicAvg zSeq k) ∧
      meritFun f g D h A X Z (ergodicAvg xSeq k) (ergodicAvg zSeq k) ≤
        (((2 / (k : ℝ)) * (τ⁻¹ * sSup ((fun x ↦ bregmanDist φP x (xSeq 0)) '' X) +
          σ⁻¹ * sSup ((fun z ↦ bregmanDist φD z (zSeq 0)) '' Z)) : ℝ) : EReal) :=
  ⟨meritFun_nonneg_of_mem hsad hxStar hzStar _ _,
    unifiedBregmanCVSeq_meritFun_ergodic_le hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP hD
      hL hstep_cond hf_bot hf_conv hg_prop hh_conv hh_diff hseq hL_nn hk hcontP hcontD hX_comp
      hZ_comp hX_sub hZ_sub⟩

end ErgodicRate

section FejerStepCond

variable {xStar : E} {zStar : F} (hopt : IsOptimalPair f g D h A xStar zStar)
  (hxStar : xStar ∈ effDom φP) (hzStar : zStar ∈ effDom φD)
include hopt hxStar hzStar

/-- Antitonicity of `k ↦ pdDistVariant ... xStar zStar (xSeq k) (zSeq k)` under
`CondatVuStepCond`. -/
theorem unifiedBregmanCVSeq_antitone :
    Antitone (fun k ↦ pdDistVariant variant φP φD A τ σ xStar zStar (xSeq k) (zSeq k)) := by
  obtain ⟨hτ, hσ, _⟩ := condatVuStepCond_iff.1 hstep_cond
  have hint := (isUnifiedBregmanCVSeq_mem_interior hseq).1
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hfej := unifiedBregmanCVSeq_fejer hτ hσ hφP_conv hφP_diff hφD_conv hφD_diff hf_bot hf_conv
    hg_prop (isRelativelySmooth_iff.1 hL).1 hh_conv hh_diff hopt hxStar hzStar hseq k
  linarith [pdTildeDistVariant_nonneg hp hq hbdd hP hD hL hstep_cond variant
    (interior_subset (hint (k + 1)).1) (hint k).1 (interior_subset (hint (k + 1)).2) (hint k).2]

/-- Uniform bound on primal–dual Bregman distance along unified Bregman Condat–Vũ iterates. -/
theorem unifiedBregmanCVSeq_bounded (k : ℕ) :
    pdDistVariant variant φP φD A τ σ xStar zStar (xSeq k) (zSeq k) ≤
      pdDistVariant variant φP φD A τ σ xStar zStar (xSeq 0) (zSeq 0) :=
  unifiedBregmanCVSeq_antitone hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP hD hL hstep_cond
    hf_bot hf_conv hg_prop hh_conv hh_diff hseq hopt hxStar hzStar (Nat.zero_le k)

/-- Finite sum of residual distances `d̃` is bounded by the initial primal–dual distance. -/
theorem unifiedBregmanCVSeq_sum_pdTildeDist_le (hL_nn : 0 ≤ L) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        pdTildeDistVariant variant φP φD h A τ σ (xSeq (i + 1)) (zSeq (i + 1)) (xSeq i) (zSeq i) ≤
      pdDistVariant variant φP φD A τ σ xStar zStar (xSeq 0) (zSeq 0) := by
  obtain ⟨hτ, hσ, _⟩ := condatVuStepCond_iff.1 hstep_cond
  have hint := (isUnifiedBregmanCVSeq_mem_interior hseq).1
  let Dseq : ℕ → ℝ := fun j ↦ pdDistVariant variant φP φD A τ σ xStar zStar (xSeq j) (zSeq j)
  have hsum_step (i : ℕ) : pdTildeDistVariant variant φP φD h A τ σ
      (xSeq (i + 1)) (zSeq (i + 1)) (xSeq i) (zSeq i) ≤ Dseq i - Dseq (i + 1) := by
    have hfej := unifiedBregmanCVSeq_fejer hτ hσ hφP_conv hφP_diff hφD_conv hφD_diff hf_bot hf_conv
      hg_prop (isRelativelySmooth_iff.1 hL).1 hh_conv hh_diff hopt hxStar hzStar hseq i
    dsimp only [Dseq]; linarith
  have hsum := (Finset.sum_le_sum fun i _ ↦ hsum_step i).trans_eq
    (Finset.sum_range_sub' Dseq (k + 1))
  linarith [pdDistVariant_nonneg hp hq hbdd hP hD hτ hσ (hstep_cond.mul_opNorm_sq_le_one hL_nn)
    variant hxStar (hint (k + 1)).1 hzStar (hint (k + 1)).2]

/-- Summability of residual distances `d̃(x_{k+1}, z_{k+1}; x_k, z_k)`. -/
theorem unifiedBregmanCVSeq_summable_pdTildeDist (hL_nn : 0 ≤ L) :
    Summable (fun k ↦ pdTildeDistVariant variant φP φD h A τ σ
      (xSeq (k + 1)) (zSeq (k + 1)) (xSeq k) (zSeq k)) := by
  have hint := (isUnifiedBregmanCVSeq_mem_interior hseq).1
  refine summable_of_sum_range_le
    (c := pdDistVariant variant φP φD A τ σ xStar zStar (xSeq 0) (zSeq 0))
    (fun k ↦ pdTildeDistVariant_nonneg hp hq hbdd hP hD hL hstep_cond variant
      (interior_subset (hint (k + 1)).1) (hint k).1
      (interior_subset (hint (k + 1)).2) (hint k).2) fun | 0 => ?_ | k + 1 => ?_
  · obtain ⟨hτ, hσ, _⟩ := condatVuStepCond_iff.1 hstep_cond
    simpa using pdDistVariant_nonneg hp hq hbdd hP hD hτ hσ
      (hstep_cond.mul_opNorm_sq_le_one hL_nn) variant hxStar (hint 0).1 hzStar (hint 0).2
  · exact unifiedBregmanCVSeq_sum_pdTildeDist_le hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP
      hD hL hstep_cond hf_bot hf_conv hg_prop hh_conv hh_diff hseq hopt hxStar hzStar hL_nn k

/-- Convergence of residual distances `d̃(x_{k+1}, z_{k+1}; x_k, z_k)` to `0`. -/
theorem unifiedBregmanCVSeq_tendsto_pdTildeDist_zero (hL_nn : 0 ≤ L) :
    Tendsto (fun k ↦ pdTildeDistVariant variant φP φD h A τ σ
      (xSeq (k + 1)) (zSeq (k + 1)) (xSeq k) (zSeq k)) atTop (𝓝 0) :=
  (unifiedBregmanCVSeq_summable_pdTildeDist hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP hD
    hL hstep_cond hf_bot hf_conv hg_prop hh_conv hh_diff hseq hopt hxStar hzStar
    hL_nn).tendsto_atTop_zero

end FejerStepCond

end StepCondResults

end ErgodicAndFejer

/-! ### Finite-Dimensional Convergence of Iterates -/

section IterateConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Full iterate convergence** of unified Bregman Condat–Vũ in finite dimensions under
`CondatVuStrictStepCond`, closed Bregman right sublevels, and target-to-sequence convergence. -/
theorem unifiedBregmanCVSeq_tendsto_optimal {variant : BregmanCVVariant}
    {φP f : E → EReal} {φD g : F → EReal} {D : Set E} {h : E → ℝ} {p pStar : E → ℝ}
    {q qStar : F → ℝ} (hp : IsDualNormPair p pStar) (hq : IsDualNormPair q qStar)
    {A : E →L[ℝ] F} {L τ σ : ℝ} (hφP_bot : ∀ u, φP u ≠ ⊥) (hφD_bot : ∀ v, φD v ≠ ⊥)
    (hφP_conv : ConvexOn ℝ (effDom φP) (fun u ↦ (φP u).toReal))
    (hφP_diff : ∀ u ∈ interior (effDom φP), DifferentiableAt ℝ (fun w ↦ (φP w).toReal) u)
    (hφD_conv : ConvexOn ℝ (effDom φD) (fun v ↦ (φD v).toReal))
    (hφD_diff : ∀ v ∈ interior (effDom φD), DifferentiableAt ℝ (fun w ↦ (φD w).toReal) v)
    (hP : IsBregmanStrongConvex φP p) (hD : IsBregmanStrongConvex φD q)
    (hsubP : ∀ x ∈ effDom φP, ∀ γ : ℝ,
      IsClosed {x' ∈ interior (effDom φP) | bregmanDist φP x x' ≤ γ})
    (hsubD : ∀ z ∈ effDom φD, ∀ γ : ℝ,
      IsClosed {z' ∈ interior (effDom φD) | bregmanDist φD z z' ≤ γ})
    (htendP : ∀ x ∈ effDom φP, ∀ u : ℕ → E, (∀ k, u k ∈ interior (effDom φP)) →
      Tendsto u atTop (𝓝 x) → Tendsto (fun k ↦ bregmanDist φP x (u k)) atTop (𝓝 0))
    (htendD : ∀ z ∈ effDom φD, ∀ v : ℕ → F, (∀ k, v k ∈ interior (effDom φD)) →
      Tendsto v atTop (𝓝 z) → Tendsto (fun k ↦ bregmanDist φD z (v k)) atTop (𝓝 0))
    (hf : InGamma0 f) (hg : InGamma0 g) (hD_open : IsOpen D) (hh_conv : ConvexOn ℝ D h)
    (hh_diff : ∀ u ∈ D, DifferentiableAt ℝ h u) (hL : IsRelativelySmooth φP D h L) (hL_nn : 0 ≤ L)
    (hstrict : CondatVuStrictStepCond p q A L τ σ) {xStar : E} {zStar : F}
    (hopt : IsOptimalPair f g D h A xStar zStar) (hxStar : xStar ∈ effDom φP)
    (hzStar : zStar ∈ effDom φD) {xSeq : ℕ → E} {zSeq : ℕ → F}
    (hseq : IsUnifiedBregmanCVSeq variant φP φD f g D h A τ σ xSeq zSeq) :
    ∃ xHat : E, ∃ zHat : F, xHat ∈ interior (effDom φP) ∧ zHat ∈ interior (effDom φD) ∧
      IsOptimalPair f g D h A xHat zHat ∧
        Tendsto xSeq atTop (𝓝 xHat) ∧ Tendsto zSeq atTop (𝓝 zHat) := by
  have hbdd := dualPairOpNorm_bounded hp hq A; have hstep_cond := hstrict.condatVuStepCond
  obtain ⟨hτ, hσ, _⟩ := condatVuStepCond_iff.1 hstep_cond
  have hint := (isUnifiedBregmanCVSeq_mem_interior hseq).1
  obtain ⟨cp, hcp, hcp_le⟩ := dualNormPair_exists_pos_mul_norm_le_left hp
  obtain ⟨cq, hcq, hcq_le⟩ := dualNormPair_exists_pos_mul_norm_le_left hq
  have hdt0 := unifiedBregmanCVSeq_tendsto_pdTildeDist_zero hp hq hbdd hφP_conv hφP_diff hφD_conv
    hφD_diff hP hD hL hstep_cond hf.ne_bot hf.convex_epigraph hg.exists_ne_top hh_conv hh_diff
    hseq hopt hxStar hzStar hL_nn
  obtain ⟨α, hα, hα_le⟩ :=
    exists_pos_pdTildeDistVariant_ge_sq hp hq hbdd hP hD hL hL_nn hstrict variant
  have hα_pt (k : ℕ) := hα_le (xSeq (k + 1)) (interior_subset (hint (k + 1)).1) (xSeq k)
    (hint k).1 (zSeq (k + 1)) (interior_subset (hint (k + 1)).2) (zSeq k) (hint k).2
  have hdx_0 : Tendsto (fun k ↦ xSeq (k + 1) - xSeq k) atTop (𝓝 0) :=
    tendsto_zero_of_dualNorm_sq_le hcp hcp_le (by positivity : 0 < α / (2 * τ))
      (fun k ↦ (le_add_of_le_of_nonneg le_rfl (by positivity)).trans (hα_pt k)) hdt0
  have hdz_0 : Tendsto (fun k ↦ zSeq (k + 1) - zSeq k) atTop (𝓝 0) :=
    tendsto_zero_of_dualNorm_sq_le hcq hcq_le (by positivity : 0 < α / (2 * σ))
      (fun k ↦ (le_add_of_nonneg_of_le (by positivity) le_rfl).trans (hα_pt k)) hdt0
  obtain ⟨β, hβ, hβ_le⟩ := exists_pos_pdDistVariant_ge_sq hp hq hbdd hP hD hτ hσ
    (hstrict.mul_opNorm_sq_lt_one hL_nn) variant
  let D0 := pdDistVariant variant φP φD A τ σ xStar zStar (xSeq 0) (zSeq 0)
  let Rx := ‖xStar‖ + Real.sqrt (D0 / ((β / (2 * τ)) * cp ^ 2))
  let Rz := ‖zStar‖ + Real.sqrt (D0 / ((β / (2 * σ)) * cq ^ 2))
  have hseq_bd (k : ℕ) : (xSeq k, zSeq k) ∈ Metric.closedBall (0 : E × F) (max Rx Rz) := by
    have hbd := unifiedBregmanCVSeq_bounded hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP hD
      hL hstep_cond hf.ne_bot hf.convex_epigraph hg.exists_ne_top hh_conv hh_diff hseq hopt
      hxStar hzStar k
    have hlb := hβ_le xStar hxStar (xSeq k) (hint k).1 zStar hzStar (zSeq k) (hint k).2
    have hx_d := norm_le_sqrt_of_dualNorm_sq_le (D0 := D0) hcp hcp_le (by positivity :
      0 < β / (2 * τ)) ((le_add_of_le_of_nonneg le_rfl (by positivity)).trans (hlb.trans hbd))
    have hz_d := norm_le_sqrt_of_dualNorm_sq_le (D0 := D0) hcq hcq_le (by positivity :
      0 < β / (2 * σ)) ((le_add_of_nonneg_of_le (by positivity) le_rfl).trans (hlb.trans hbd))
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hx_bd : ‖xSeq k‖ ≤ Rx := by
      have htri : ‖xSeq k‖ ≤ ‖xStar‖ + ‖xStar - xSeq k‖ := by
        simpa [sub_sub_cancel] using norm_sub_le xStar (xStar - xSeq k)
      dsimp only [Rx]; linarith
    have hz_bd : ‖zSeq k‖ ≤ Rz := by
      have htri : ‖zSeq k‖ ≤ ‖zStar‖ + ‖zStar - zSeq k‖ := by
        simpa [sub_sub_cancel] using norm_sub_le zStar (zStar - zSeq k)
      dsimp only [Rz]; linarith
    exact max_le (hx_bd.trans (le_max_left _ _)) (hz_bd.trans (le_max_right _ _))
  obtain ⟨⟨xHat, zHat⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : E × F) (max Rx Rz)).tendsto_subseq hseq_bd
  have hx_sub : Tendsto (fun i ↦ xSeq (φ i)) atTop (𝓝 xHat) :=
    (continuous_fst.tendsto (xHat, zHat)).comp hφ_lim
  have hz_sub : Tendsto (fun i ↦ zSeq (φ i)) atTop (𝓝 zHat) :=
    (continuous_snd.tendsto (xHat, zHat)).comp hφ_lim
  have hx_sub1 : Tendsto (fun i ↦ xSeq (φ i + 1)) atTop (𝓝 xHat) := by
    simpa [add_sub_cancel] using hx_sub.add (hdx_0.comp hφ_mono.tendsto_atTop)
  have hz_sub1 : Tendsto (fun i ↦ zSeq (φ i + 1)) atTop (𝓝 zHat) := by
    simpa [add_sub_cancel] using hz_sub.add (hdz_0.comp hφ_mono.tendsto_atTop)
  have hcross_lim : Tendsto (fun i ↦ ⟪zStar - zSeq (φ i), A (xStar - xSeq (φ i))⟫_ℝ) atTop
      (𝓝 ⟪zStar - zHat, A (xStar - xHat)⟫_ℝ) := (tendsto_const_nhds.sub hz_sub).inner
    ((A.continuous.tendsto _).comp (tendsto_const_nhds.sub hx_sub))
  obtain ⟨M, _, hM_le⟩ := (hcross_lim.cauchySeq.isBounded_range).exists_pos_norm_le
  have hsub_bd (i : ℕ) : τ⁻¹ * bregmanDist φP xStar (xSeq (φ i)) ≤ D0 + M ∧
      σ⁻¹ * bregmanDist φD zStar (zSeq (φ i)) ≤ D0 + M := by
    have hbd : pdDistVariant variant φP φD A τ σ xStar zStar (xSeq (φ i)) (zSeq (φ i)) ≤ D0 :=
      unifiedBregmanCVSeq_bounded hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP hD
        hL hstep_cond hf.ne_bot hf.convex_epigraph hg.exists_ne_top hh_conv hh_diff hseq hopt
        hxStar hzStar (φ i)
    have hP_nn : 0 ≤ bregmanDist φP xStar (xSeq (φ i)) := (mul_nonneg (by positivity)
      (sq_nonneg _)).trans (isBregmanStrongConvex_iff.1 hP xStar hxStar _ (hint (φ i)).1)
    have hD_nn : 0 ≤ bregmanDist φD zStar (zSeq (φ i)) := (mul_nonneg (by positivity)
      (sq_nonneg _)).trans (isBregmanStrongConvex_iff.1 hD zStar hzStar _ (hint (φ i)).2)
    have h_abs := abs_le.1 (by simpa only [Real.norm_eq_abs] using hM_le _ ⟨i, rfl⟩)
    cases variant <;> simp only [pdDistVariant_primal, pdDistVariant_dual,
      pdDistMinus_def, pdDistPlus_def] at hbd <;>
      exact ⟨by nlinarith [inv_nonneg.2 hσ.le], by nlinarith [inv_nonneg.2 hτ.le]⟩
  have hxHat_int : xHat ∈ interior (effDom φP) :=
    ((hsubP xStar hxStar (τ * (D0 + M))).mem_of_tendsto hx_sub
      (Filter.Eventually.of_forall fun i ↦ ⟨(hint (φ i)).1, by
        have hτm := mul_le_mul_of_nonneg_left (hsub_bd i).1 hτ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul] at hτm⟩)).1
  have hzHat_int : zHat ∈ interior (effDom φD) :=
    ((hsubD zStar hzStar (σ * (D0 + M))).mem_of_tendsto hz_sub
      (Filter.Eventually.of_forall fun i ↦ ⟨(hint (φ i)).2, by
        have hσm := mul_le_mul_of_nonneg_left (hsub_bd i).2 hσ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at hσm⟩)).1
  have hdom_sub := (isRelativelySmooth_iff.1 hL).1
  have hgradP_at := (PaperLib.Optimization.continuousOn_gradient_of_convexOn_isOpen isOpen_interior
    (hφP_conv.subset interior_subset hφP_conv.1.interior) hφP_diff).continuousAt
    (isOpen_interior.mem_nhds hxHat_int)
  have hgradD_at := (PaperLib.Optimization.continuousOn_gradient_of_convexOn_isOpen isOpen_interior
    (hφD_conv.subset interior_subset hφD_conv.1.interior) hφD_diff).continuousAt
    (isOpen_interior.mem_nhds hzHat_int)
  have hgradh_at := (PaperLib.Optimization.continuousOn_gradient_of_convexOn_isOpen hD_open hh_conv
    hh_diff).continuousAt (hD_open.mem_nhds (hdom_sub (interior_subset hxHat_int)))
  have hppa_seq := (isBregmanPPASeq_pdTildeKernelVariant_iff variant hτ hσ hφP_bot hφD_bot
    hφP_conv hφD_conv hφP_diff hφD_diff hdom_sub hh_diff hf.ne_bot hf.convex_epigraph
    hg.exists_ne_top xSeq zSeq).2 hseq
  let gPD (k : ℕ) := gradient (fun w : WithLp 2 (E × F) ↦
    (pdTildeKernelVariant variant φP φD h A τ σ w).toReal) (WithLp.toLp 2 (xSeq k, zSeq k))
  have hgrad_pd (k : ℕ) : gPD k = match variant with
      | .primal => WithLp.toLp 2 (τ⁻¹ • gradient (fun u ↦ (φP u).toReal) (xSeq k) -
          adjoint A (zSeq k) - gradient h (xSeq k),
          σ⁻¹ • gradient (fun v ↦ (φD v).toReal) (zSeq k) - A (xSeq k))
      | .dual => WithLp.toLp 2 (τ⁻¹ • gradient (fun u ↦ (φP u).toReal) (xSeq k) +
          adjoint A (zSeq k) - gradient h (xSeq k),
          σ⁻¹ • gradient (fun v ↦ (φD v).toReal) (zSeq k) + A (xSeq k)) := by
    have hp_d := hφP_diff _ (hint k).1; have hd_d := hφD_diff _ (hint k).2
    have hh_d := hh_diff _ (hdom_sub (interior_subset (hint k).1))
    cases variant <;> simp only [gPD, pdTildeKernelVariant_primal, pdTildeKernelVariant_dual]
    · exact (hasGradientAt_pdKernelPrimalCV_toReal (u := WithLp.toLp 2 (xSeq k, zSeq k))
        hφP_bot hφD_bot (hint k).1 (hint k).2 hp_d hd_d hh_d).gradient
    · exact (hasGradientAt_pdKernelDualCV_toReal (u := WithLp.toLp 2 (xSeq k, zSeq k))
        hφP_bot hφD_bot (hint k).1 (hint k).2 hp_d hd_d hh_d).gradient
  have hP_t {u : ℕ → E} (hu : Tendsto u atTop (𝓝 xHat)) :=
    (hgradP_at.tendsto.comp hu).const_smul τ⁻¹
  have hD_t {v : ℕ → F} (hv : Tendsto v atTop (𝓝 zHat)) :=
    (hgradD_at.tendsto.comp hv).const_smul σ⁻¹
  have hAd_t {v : ℕ → F} (hv : Tendsto v atTop (𝓝 zHat)) :=
    ((adjoint A).continuous.tendsto _).comp hv
  have hh_t {u : ℕ → E} (hu : Tendsto u atTop (𝓝 xHat)) := hgradh_at.tendsto.comp hu
  have hAx_t {u : ℕ → E} (hu : Tendsto u atTop (𝓝 xHat)) := (A.continuous.tendsto _).comp hu
  have hf_sub_lim : Tendsto (fun i ↦ (gPD (φ i) - gPD (φ i + 1)).fst -
      adjoint A (zSeq (φ i + 1)) - gradient h (xSeq (φ i + 1)))
      atTop (𝓝 (-(adjoint A zHat + gradient h xHat))) := by
    simp only [WithLp.sub_fst, hgrad_pd]; cases variant <;> simp only [WithLp.toLp_fst]
    · convert (((hP_t hx_sub).sub (hAd_t hz_sub)).sub (hh_t hx_sub)).sub
        (((hP_t hx_sub1).sub (hAd_t hz_sub1)).sub (hh_t hx_sub1)) |>.sub (hAd_t hz_sub1) |>.sub
        (hh_t hx_sub1) using 2 <;> abel
    · convert (((hP_t hx_sub).add (hAd_t hz_sub)).sub (hh_t hx_sub)).sub
        (((hP_t hx_sub1).add (hAd_t hz_sub1)).sub (hh_t hx_sub1)) |>.sub (hAd_t hz_sub1) |>.sub
        (hh_t hx_sub1) using 2 <;> abel
  have hg_sub_lim : Tendsto (fun i ↦ (gPD (φ i) - gPD (φ i + 1)).snd + A (xSeq (φ i + 1)))
      atTop (𝓝 (A xHat)) := by
    simp only [WithLp.sub_snd, hgrad_pd]; cases variant <;> simp only [WithLp.toLp_snd]
    · simpa [sub_self, zero_add] using
        (((hD_t hz_sub).sub (hAx_t hx_sub)).sub ((hD_t hz_sub1).sub (hAx_t hx_sub1))).add
          (hAx_t hx_sub1)
    · simpa [sub_self, zero_add] using
        (((hD_t hz_sub).add (hAx_t hx_sub)).sub ((hD_t hz_sub1).add (hAx_t hx_sub1))).add
          (hAx_t hx_sub1)
  have hopt_hat : IsOptimalPair f g D h A xHat zHat :=
    isOptimalPair_iff.2 ⟨hdom_sub (interior_subset hxHat_int),
      PaperLib.Optimization.mem_subdifferential_of_tendsto_inGamma0 hf hx_sub1 hf_sub_lim
        (Filter.Eventually.of_forall fun i ↦
          (isBregmanPPAStep_iff.1 ((isBregmanPPASeq_iff.1 hppa_seq).2.2 (φ i)).2.2).1),
      PaperLib.Optimization.mem_subdifferential_of_tendsto_inGamma0 hg.fenchelConjugate hz_sub1
        hg_sub_lim (Filter.Eventually.of_forall fun i ↦
          (isBregmanPPAStep_iff.1 ((isBregmanPPASeq_iff.1 hppa_seq).2.2 (φ i)).2.2).2)⟩
  let DHat : ℕ → ℝ := fun k ↦ pdDistVariant variant φP φD A τ σ xHat zHat (xSeq k) (zSeq k)
  have hDHat_anti : Antitone DHat :=
    unifiedBregmanCVSeq_antitone hp hq hbdd hφP_conv hφP_diff hφD_conv hφD_diff hP hD hL
      hstep_cond hf.ne_bot hf.convex_epigraph hg.exists_ne_top hh_conv hh_diff hseq hopt_hat
      (interior_subset hxHat_int) (interior_subset hzHat_int)
  have hDHat_nn (k : ℕ) : 0 ≤ DHat k :=
    pdDistVariant_nonneg hp hq hbdd hP hD hτ hσ (hstep_cond.mul_opNorm_sq_le_one hL_nn) variant
      (interior_subset hxHat_int) (hint k).1 (interior_subset hzHat_int) (hint k).2
  have hDHat_sub0 : Tendsto (fun i ↦ DHat (φ i)) atTop (𝓝 0) := by
    have hP0' := htendP xHat (interior_subset hxHat_int) _ (fun i ↦ (hint (φ i)).1) hx_sub
    have hD0' := htendD zHat (interior_subset hzHat_int) _ (fun i ↦ (hint (φ i)).2) hz_sub
    have hz0 : Tendsto (fun i ↦ zHat - zSeq (φ i)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := zHat)).sub hz_sub
    have hx0 : Tendsto (fun i ↦ A (xHat - xSeq (φ i))) atTop (𝓝 0) := by
      rw [← map_zero A]; exact (A.continuous.tendsto 0).comp
        (by simpa only [sub_self] using (tendsto_const_nhds (x := xHat)).sub hx_sub)
    have hcross0 : Tendsto (fun i ↦ ⟪zHat - zSeq (φ i), A (xHat - xSeq (φ i))⟫_ℝ) atTop (𝓝 0) :=
      by simpa only [inner_zero_left] using hz0.inner hx0
    cases variant <;> simp only [DHat, pdDistVariant_primal, pdDistVariant_dual,
      pdDistMinus_def, pdDistPlus_def]
    · simpa using ((hP0'.const_mul τ⁻¹).add (hD0'.const_mul σ⁻¹)).sub hcross0
    · simpa using ((hP0'.const_mul τ⁻¹).add (hD0'.const_mul σ⁻¹)).add hcross0
  have hDHat_0 : Tendsto DHat atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hDHat_sub0 ⊢; intro ε hε
    obtain ⟨I, hI⟩ := hDHat_sub0 ε hε; refine ⟨φ I, fun k hk ↦ ?_⟩
    have hi := hI I le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hDHat_nn (φ I))] at hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hDHat_nn k)]; exact (hDHat_anti hk).trans_lt hi
  have hβ_pt (k : ℕ) : (β / (2 * τ)) * (p (xHat - xSeq k)) ^ 2 +
      (β / (2 * σ)) * (q (zHat - zSeq k)) ^ 2 ≤ DHat k :=
    hβ_le xHat (interior_subset hxHat_int) (xSeq k) (hint k).1
      zHat (interior_subset hzHat_int) (zSeq k) (hint k).2
  have hx_tendsto : Tendsto xSeq atTop (𝓝 xHat) := by
    rw [show xSeq = fun k ↦ xHat - (xHat - xSeq k) by funext k; abel]
    simpa only [sub_zero] using (tendsto_const_nhds (x := xHat)).sub
      (tendsto_zero_of_dualNorm_sq_le hcp hcp_le (by positivity : 0 < β / (2 * τ))
        (fun k ↦ (le_add_of_le_of_nonneg le_rfl (by positivity)).trans (hβ_pt k)) hDHat_0)
  have hz_tendsto : Tendsto zSeq atTop (𝓝 zHat) := by
    rw [show zSeq = fun k ↦ zHat - (zHat - zSeq k) by funext k; abel]
    simpa only [sub_zero] using (tendsto_const_nhds (x := zHat)).sub
      (tendsto_zero_of_dualNorm_sq_le hcq hcq_le (by positivity : 0 < β / (2 * σ))
        (fun k ↦ (le_add_of_nonneg_of_le (by positivity) le_rfl).trans (hβ_pt k)) hDHat_0)
  exact ⟨xHat, zHat, hxHat_int, hzHat_int, hopt_hat, hx_tendsto, hz_tendsto⟩

end IterateConvergence

end Papers.arxiv_2203_00252

end

end
