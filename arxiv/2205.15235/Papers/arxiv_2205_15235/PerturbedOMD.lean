module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v1),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15235.Assumptions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Perturbed Online Mirror Descent Regret Analysis (`arXiv:2205.15235v1`)

This module formalizes Lemma 2 and its proof in Appendix A
of Ghai–Lu–Hazan (`arXiv:2205.15235v1`): Online Mirror Descent with bounded per-round
perturbations `‖x_{t+1} - x_t^R‖ ≤ C` achieves online convex optimization regret at most
`C * T * G / η + D / η + η * G_F ^ 2 * T / 2`.

## Main declarations

- `Papers.arxiv_2205_15235.perturbed_omd_step_le`: single-step regret bound for a perturbed
  mirror descent iterate `x_{t+1}` within distance `C` of the exact proximal OMD update
  `x_t^R = omdStep K R (f t) η x_t`.
- `Papers.arxiv_2205_15235.perturbed_omd_regret_le`: standalone regret bound for perturbed OMD
  over horizon `T` on a nonempty compact convex domain `K` with a continuous differentiable
  `1`-strongly convex regularizer `R` whose right Bregman divergence is `G`-Lipschitz.
- `Papers.arxiv_2205_15235.perturbed_omd_regret_le_of_reparamJacobian`: specialization of
  `perturbed_omd_regret_le` to a reparameterization system `ReparamJacobian` satisfying
  `ReparamLipschitz` and `BoundedLossAndDiameter`.

## Source correspondence

- `analysis.tex` (, lines 71–82) & `appendix.tex` §A (, lines 1–33):
  `perturbed_omd_step_le`, `perturbed_omd_regret_le`,
  `perturbed_omd_regret_le_of_reparamJacobian`.

## Formalization Notes

- `analysis.tex:78` and `appendix.tex:29, 31` write `\eta G^2 T / 2` in place of `\eta G_F^2 T / 2`
  (confusing the regularizer Lipschitz constant `G` with the loss gradient bound `G_F` from
  Assumption 3) and omit the feasibility condition `x_t ∈ K` needed when evaluating `∇ f_t(x_t)`
  and invoking Lipschitzness of `D_R(x^* ‖ ·)` on `K`. Both statements are formalized faithfully in
  repaired form here; explicit counterexamples demonstrating the failure of the unguarded paper
  bound appear in `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2205_15235

open Filter Set
open scoped BigOperators InnerProductSpace Topology

section PerturbedOMD

variable {d : ℕ}

private lemma sum_range_sub_div_const (a : ℕ → ℝ) (c : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (a t - a (t + 1)) / c = (a 0 - a T) / c := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Single-step perturbed OMD inequality: if `K` is nonempty and compact, `R` is continuous
and `1`-strongly convex on `K` (hence `K` is convex) and Fréchet differentiable at every point of
`K`, `y ↦ D_R(x ‖ y)` is `G`-Lipschitz on `K` (`0 ≤ G`), `f` is convex on `K` and Fréchet
differentiable at `x ∈ K` with `‖∇ f(x)‖ ≤ G_F`, `0 < η`, and `xNext ∈ K` satisfies
`‖xNext - omdStep K R f η x‖ ≤ C`, then for every comparator `xStar ∈ K`,
`f x - f xStar ≤ (D_R(xStar ‖ x) - D_R(xStar ‖ xNext)) / η + C * G / η + η * G_F ^ 2 / 2`. -/
theorem perturbed_omd_step_le {K : Set (EuclideanSpace ℝ (Fin d))}
    {R f : EuclideanSpace ℝ (Fin d) → ℝ} {G G_F η C : ℝ}
    {x xNext xStar : EuclideanSpace ℝ (Fin d)}
    (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hRcont : ContinuousOn R K) (hRsc : StrongConvexOn K 1 R)
    (hRdiff : ∀ z ∈ K, DifferentiableAt ℝ R z)
    (hGlip : ∀ z ∈ K, ∀ y₁ ∈ K, ∀ y₂ ∈ K,
      |bregmanDivergence R z y₁ - bregmanDivergence R z y₂| ≤ G * ‖y₁ - y₂‖)
    (hG : 0 ≤ G)
    (hfconv : ConvexOn ℝ K f) (hfdiff : DifferentiableAt ℝ f x)
    (hfgrad : ‖gradient f x‖ ≤ G_F)
    (hη : 0 < η)
    (hx : x ∈ K) (hxNext : xNext ∈ K) (hxStar : xStar ∈ K)
    (hpert : ‖xNext - omdStep K R f η x‖ ≤ C) :
    f x - f xStar ≤
      (bregmanDivergence R xStar x - bregmanDivergence R xStar xNext) / η +
        C * G / η + η * G_F ^ 2 / 2 := by
  set xR : EuclideanSpace ℝ (Fin d) := omdStep K R f η x
  have hxR : xR ∈ K := Optimization.bregmanProx_mem _ _ _ hKcomp hKne hRcont
  have hminR : IsMinOn (Optimization.bregmanProxObj R (innerSL ℝ (gradient f x)) η⁻¹ x) K xR :=
    Optimization.isMinOn_bregmanProx _ _ _ hKcomp hKne hRcont
  have htan : f x + ⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar := by
    have h1 := (strongConvexOn_zero.mpr hfconv).add_add_le_of_hasFDerivWithinAt hx hxStar
      hfdiff.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
    simpa only [zero_div, zero_mul, add_zero, InnerProductSpace.toDual_apply_apply] using h1
  have hloss_inner : f x - f xStar ≤ (innerSL ℝ (gradient f x)) (x - xStar) := by
    have hneg : ⟪gradient f x, xStar - x⟫_ℝ = -⟪gradient f x, x - xStar⟫_ℝ := by
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
    rw [innerSL_apply_apply]
    linarith
  have hmirror := Optimization.bregman_prox_mirror_step_le hRsc zero_lt_one (inv_pos.mpr hη)
    hxR hx hxStar hminR (hRdiff xR hxR) (hRdiff x hx)
  have hdual_norm : ‖innerSL ℝ (gradient f x)‖ ^ 2 ≤ G_F ^ 2 := by
    rw [innerSL_apply_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hfgrad 2
  have hquad_term : ‖innerSL ℝ (gradient f x)‖ ^ 2 / (2 * 1 * η⁻¹) ≤ η * G_F ^ 2 / 2 := by
    have hη_ne : η ≠ 0 := hη.ne'
    have hdiv :
        ‖innerSL ℝ (gradient f x)‖ ^ 2 / (2 * 1 * η⁻¹) =
          η * ‖innerSL ℝ (gradient f x)‖ ^ 2 / 2 := by
      field_simp
    rw [hdiv]
    have hmul : η * ‖innerSL ℝ (gradient f x)‖ ^ 2 ≤ η * G_F ^ 2 :=
      mul_le_mul_of_nonneg_left hdual_norm hη.le
    linarith
  have hmirror' :
      (innerSL ℝ (gradient f x)) (x - xStar) ≤
        (bregmanDivergence R xStar x - bregmanDivergence R xStar xR) / η +
          η * G_F ^ 2 / 2 := by
    have hη_ne : η ≠ 0 := hη.ne'
    have hinv_eq :
        η⁻¹ * (bregmanDivergence R xStar x - bregmanDivergence R xStar xR) =
          (bregmanDivergence R xStar x - bregmanDivergence R xStar xR) / η := by
      field_simp
    linarith
  have hlip :
      bregmanDivergence R xStar xNext - bregmanDivergence R xStar xR ≤ C * G := by
    calc
      bregmanDivergence R xStar xNext - bregmanDivergence R xStar xR
          ≤ |bregmanDivergence R xStar xNext - bregmanDivergence R xStar xR| := le_abs_self _
      _ ≤ G * ‖xNext - xR‖ := hGlip xStar hxStar xNext hxNext xR hxR
      _ ≤ G * C := mul_le_mul_of_nonneg_left hpert hG
      _ = C * G := mul_comm G C
  have hlip_div :
      (bregmanDivergence R xStar xNext - bregmanDivergence R xStar xR) / η ≤ C * G / η :=
    div_le_div_of_nonneg_right hlip hη.le
  have hdiff_split :
      (bregmanDivergence R xStar x - bregmanDivergence R xStar xR) / η =
        (bregmanDivergence R xStar x - bregmanDivergence R xStar xNext) / η +
          (bregmanDivergence R xStar xNext - bregmanDivergence R xStar xR) / η := by
    ring
  linarith

/-- Perturbed Online Mirror Descent regret bound: let `K ⊂ ℝ^d` be nonempty and compact; `R` be
continuous and `1`-strongly convex on `K` (hence `K` is convex), Fréchet differentiable at every
point of `K`, and satisfy `|D_R(x ‖ y₁) - D_R(x ‖ y₂)| ≤ G * ‖y₁ - y₂‖` on `K` (`0 ≤ G`);
`BoundedLossAndDiameter K R f T G_F D`; and `0 < η`. For any iterate sequence
`xSeq : ℕ → EuclideanSpace ℝ (Fin d)` remaining in `K` (`∀ t ≤ T, xSeq t ∈ K`) with one-step
perturbation `‖xSeq (t + 1) - omdStep K R (f t) η (xSeq t)‖ ≤ C` for all `t < T`, the OCO regret
satisfies `ocoRegret K f T xSeq ≤ C * T * G / η + D / η + η * G_F ^ 2 * T / 2`. -/
theorem perturbed_omd_regret_le {K : Set (EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ} {G G_F D η C : ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hRcont : ContinuousOn R K) (hRsc : StrongConvexOn K 1 R)
    (hRdiff : ∀ z ∈ K, DifferentiableAt ℝ R z)
    (hGlip : ∀ z ∈ K, ∀ y₁ ∈ K, ∀ y₂ ∈ K,
      |bregmanDivergence R z y₁ - bregmanDivergence R z y₂| ≤ G * ‖y₁ - y₂‖)
    (hG : 0 ≤ G)
    (hB : BoundedLossAndDiameter K R f T G_F D)
    (hη : 0 < η)
    (hmem : ∀ t ≤ T, xSeq t ∈ K)
    (hpert : ∀ t < T, ‖xSeq (t + 1) - omdStep K R (f t) η (xSeq t)‖ ≤ C) :
    ocoRegret K f T xSeq ≤ C * (T : ℝ) * G / η + D / η + η * G_F ^ 2 * (T : ℝ) / 2 := by
  refine ocoRegret_le_of_forall_le hKne fun xStar hxStar ↦ ?_
  have hsum_eq :
      (∑ t : Fin T, f t (xSeq t)) - (∑ t : Fin T, f t xStar) =
        ∑ t ∈ Finset.range T, (f t (xSeq t) - f t xStar) := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun t ↦ f t (xSeq t) - f t xStar)]
  rw [hsum_eq]
  have hstep : ∀ t ∈ Finset.range T,
      f t (xSeq t) - f t xStar ≤
        (bregmanDivergence R xStar (xSeq t) - bregmanDivergence R xStar (xSeq (t + 1))) / η +
          (C * G / η + η * G_F ^ 2 / 2) := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h1 := perturbed_omd_step_le hKcomp hKne hRcont hRsc hRdiff hGlip hG
      (hB.losses_convex t ht) (hB.losses_diff t ht (xSeq t) (hmem t ht.le))
      (hB.losses_grad_le t ht (xSeq t) (hmem t ht.le))
      hη (hmem t ht.le) (hmem (t + 1) ht) hxStar (hpert t ht)
    linarith
  have hsum_le :
      ∑ t ∈ Finset.range T, (f t (xSeq t) - f t xStar) ≤
        ∑ t ∈ Finset.range T,
          ((bregmanDivergence R xStar (xSeq t) - bregmanDivergence R xStar (xSeq (t + 1))) / η +
            (C * G / η + η * G_F ^ 2 / 2)) :=
    Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib,
    sum_range_sub_div_const (fun t ↦ bregmanDivergence R xStar (xSeq t)) η T,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hdiv_T_nonneg : 0 ≤ bregmanDivergence R xStar (xSeq T) := by
    have hquad := Optimization.bregmanDivergence_ge_half_mul_norm_sq hRsc hxStar
      (hmem T le_rfl) (hRdiff (xSeq T) (hmem T le_rfl))
    have hnn : 0 ≤ (1 : ℝ) / 2 * ‖xStar - xSeq T‖ ^ 2 := by positivity
    exact hnn.trans hquad
  have hdiv_0_le : bregmanDivergence R xStar (xSeq 0) ≤ D :=
    hB.bregman_diam_le xStar hxStar (xSeq 0) (hmem 0 (Nat.zero_le T))
  have htele_le :
      (bregmanDivergence R xStar (xSeq 0) - bregmanDivergence R xStar (xSeq T)) / η ≤ D / η :=
    div_le_div_of_nonneg_right (by linarith) hη.le
  have halg :
      (T : ℝ) * (C * G / η + η * G_F ^ 2 / 2) =
        C * (T : ℝ) * G / η + η * G_F ^ 2 * (T : ℝ) / 2 := by
    ring
  linarith

/-- Specialization of `perturbed_omd_regret_le` to a reparameterization system
`S : ReparamJacobian d` satisfying `ReparamLipschitz S G` and
`BoundedLossAndDiameter S.K S.R f T G_F D`. -/
theorem perturbed_omd_regret_le_of_reparamJacobian {S : ReparamJacobian d} {G G_F D η C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hL : ReparamLipschitz S G)
    (hB : BoundedLossAndDiameter S.K S.R f T G_F D)
    (hη : 0 < η)
    (hmem : ∀ t ≤ T, xSeq t ∈ S.K)
    (hpert : ∀ t < T, ‖xSeq (t + 1) - omdStep S.K S.R (f t) η (xSeq t)‖ ≤ C) :
    ocoRegret S.K f T xSeq ≤ C * (T : ℝ) * G / η + D / η + η * G_F ^ 2 * (T : ℝ) / 2 :=
  perturbed_omd_regret_le S.K_compact S.K_nonempty
    S.R_continuousOn hL.R_strongConvex (fun _ hz ↦ S.R_differentiableAt hz)
    hL.bregman_lipschitz_right hL.G_pos.le hB hη hmem hpert

end PerturbedOMD

end Papers.arxiv_2205_15235
