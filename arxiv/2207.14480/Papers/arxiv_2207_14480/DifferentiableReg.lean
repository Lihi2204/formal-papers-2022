/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2207_14480.Regularization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Differentiable Regularizers and Classical Critical Points (`arxiv-2207.14480`)

Formalization of Section 3.3 (`main.tex:656-698`) of Obmann–Haltmeier, *Convergence analysis of
critical point regularization with non-convex regularizers* (`arXiv:2207.14480`): repaired
differentiable existence, stability, convergence, and normality, the norm-power discrepancy
annihilator result, and a jointly non-vacuous infinite-dimensional `ℓ²(ℕ)` witness.

## Main declarations

* `Papers.arxiv_2207_14480.classicalCrit_existence`,
  `Papers.arxiv_2207_14480.classicalCrit_stability`,
  `Papers.arxiv_2207_14480.classicalCrit_convergence`,
  `Papers.arxiv_2207_14480.classicalCrit_normality`,
  `Papers.arxiv_2207_14480.classicalCrit_normality_of_finiteDimensional`,
  `Papers.arxiv_2207_14480.classicalCrit_normality_of_weakToNorm`,
  `Papers.arxiv_2207_14480.classicalCrit_normality_of_monotone`,
  `Papers.arxiv_2207_14480.classicalCrit_normality_of_convex`,
  `Papers.arxiv_2207_14480.prop_convergence`.
* `Papers.arxiv_2207_14480.lemma_convergence`,
  `Papers.arxiv_2207_14480.lemma_convergence_of_normPow`.
* `Papers.arxiv_2207_14480.l2Regularization_witness`.

## Source correspondence

`main.tex`, Section 3.3: repaired Proposition 3.8 (`main.tex:662-674`) and
Lemma 3.9 (`main.tex:689-692`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set VariationalAnalysis
open scoped ENNReal InnerProductSpace Topology

/-! ### Repaired differentiable case -/

section DifferentiableCase

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y]
  {S : X → Y → ℝ} {R φ : X → ℝ} {p : ℝ}

private lemma tendsto_zero_of_rpow_div_tendsto_zero {δ α : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hδ_nn : ∀ k : ℕ, 0 ≤ δ k) (hα_pos : ∀ k : ℕ, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0)) : Tendsto δ atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpow : Tendsto (fun k ↦ δ k ^ p) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hα_lim.mul hδα).congr fun k ↦ mul_div_cancel₀ _ (hα_pos k).ne'
  have hroot := hpow.rpow_const (Or.inr (div_pos one_pos hp0).le)
  rw [Real.zero_rpow (div_pos one_pos hp0).ne'] at hroot
  exact hroot.congr fun k ↦ by
    rw [← Real.rpow_mul (hδ_nn k), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma classicalCrit_mem_relSubdiff (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ (x : X) (y' : Y), HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {α : ℝ} (hα : 0 ≤ α) (x : X) (y' : Y) :
    S' x y' + α • R' x ∈ relSubdiff (fun u ↦ S u y' + α * R u) (fun u ↦ α * φ u) x := by
  simpa only [Pi.zero_apply, zero_add] using add_smul_mem_relSubdiff_of_nonneg hα
    (hasFDerivAt_mem_relSubdiff_zero_of_convexOn (hcond.sim_convex y') (hS_diff x y')) (hR'_sub x)

/-- **Repaired differentiable existence.** -/
theorem classicalCrit_existence (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ (x : X) (y' : Y), HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR_diff : ∀ x : X, HasFDerivAt R (R' x) x) (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x)
    {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ∃ x : X, S' x yδ + α • R' x = 0 ∧ IsRelCritPoint (tikhonovObj S R α yδ) φ x ∧
      IsRelCritPoint (tikhonovObj S R α yδ) (fun u ↦ α * φ u) x := by
  obtain ⟨x, hmin⟩ := exists_isMinOn_tikhonovObj hcond hα yδ
  have hT_diff : HasFDerivAt (tikhonovObj S R α yδ) (S' x yδ + α • R' x) x := by
    rw [show tikhonovObj S R α yδ = (fun u ↦ S u yδ) + α • R from
      funext fun u ↦ tikhonovObj_apply S R α yδ u]
    exact (hS_diff x yδ).add ((hR_diff x).const_smul α)
  have hzero : S' x yδ + α • R' x = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall (isMinOn_univ_iff.mp hmin)) hT_diff
  have hcrit_αφ : IsRelCritPoint (tikhonovObj S R α yδ) (fun u ↦ α * φ u) x := by
    rw [isRelCritPoint_iff_zero_mem, ← hzero]
    have hm := classicalCrit_mem_relSubdiff hcond hS_diff hR'_sub hα.le x yδ
    rwa [show (fun u ↦ S u yδ + α * R u) = tikhonovObj S R α yδ from
      funext fun u ↦ (tikhonovObj_apply S R α yδ u).symm] at hm
  exact ⟨x, hzero, isRelCritPoint_of_isMinOn hcond.bound_nonneg hmin, hcrit_αφ⟩

/-- **Repaired differentiable stability.** -/
theorem classicalCrit_stability (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ (x : X) (y' : Y), HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hS'_wcont : ∀ ⦃x : X⦄ ⦃y' : Y⦄ ⦃u : ℕ → X⦄ ⦃v : ℕ → Y⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto v atTop (𝓝 y') → Tendsto (fun n ↦ StrongDual.toWeakDual (S' (u n) (v n))) atTop
        (𝓝 (StrongDual.toWeakDual (S' x y'))))
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {yδ : Y} {α : ℝ} (hα : 0 < α)
    {yseq : ℕ → Y} {xseq : ℕ → X} (hy : Tendsto yseq atTop (𝓝 yδ))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α • R' (xseq k)‖) atTop (𝓝 0))
    (hz_nonpos : ∀ k : ℕ, (S' (xseq k) (yseq k) + α • R' (xseq k)) (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      S' xPlus yδ + α • R' xPlus = 0 ∧
        IsRelCritPoint (tikhonovObj S R α yδ) (fun u ↦ α * φ u) xPlus) := by
  have hstab := stability_relCritPoint hcond hα hy
    (fun k ↦ classicalCrit_mem_relSubdiff hcond hS_diff hR'_sub hα.le (xseq k) (yseq k))
    hz_norm hz_nonpos
  refine ⟨hstab.1, fun σ xPlus hσ hxPlus ↦ ⟨?_, hstab.2 hσ hxPlus⟩⟩; ext v
  have hS'_lim := (WeakDual.eval_continuous (𝕜 := ℝ) (E := X) v).continuousAt.tendsto.comp
    (hS'_wcont hxPlus (hy.comp hσ))
  have hR'_lim := (WeakDual.eval_continuous (𝕜 := ℝ) (E := X) v).continuousAt.tendsto.comp
    (hR'_wcont hxPlus)
  have hsum_lim : Tendsto (fun k ↦ (S' (xseq (σ k)) (yseq (σ k)) + α • R' (xseq (σ k))) v) atTop
      (𝓝 ((S' xPlus yδ + α • R' xPlus) v)) := by
    simpa using hS'_lim.add (tendsto_const_nhds.mul hR'_lim)
  have hzero_lim : Tendsto (fun k ↦ (S' (xseq (σ k)) (yseq (σ k)) + α • R' (xseq (σ k))) v) atTop
      (𝓝 0) := by
    have hn : Tendsto (fun k ↦ ‖S' (xseq (σ k)) (yseq (σ k)) + α • R' (xseq (σ k))‖ * ‖v‖) atTop
        (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using (hz_norm.comp hσ).mul tendsto_const_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (S' (xseq (σ k)) (yseq (σ k)) + α • R' (xseq (σ k))).le_opNorm v) hn)
  exact tendsto_nhds_unique hsum_lim hzero_lim

/-- **Repaired differentiable convergence and unique convergence.** -/
theorem classicalCrit_convergence (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ (x : X) (y' : Y), HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X} (hy : ∀ k : ℕ, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k : ℕ, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      xPlus ∈ solSet S y ∧ (∀ u ∈ solSet S y, R xPlus ≤ R u + φ u) ∧
        R xPlus ≤ sInf ((fun u ↦ R u + φ u) '' solSet S y)) ∧
    (∀ x₀ ∈ solSet S y, (∀ u ∈ solSet S y, u = x₀) →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq k)) atTop (𝓝 (toWeakSpace ℝ X x₀))) := by
  have hδ := tendsto_zero_of_rpow_div_tendsto_zero hcond.one_le_p
    (fun k ↦ dist_nonneg.trans (hy k)) hα_pos hα_lim hδα
  have hconv := convergence_relCritPoint hcond hsol hy hδ hα_pos hα_lim hδα
    (fun k ↦ classicalCrit_mem_relSubdiff hcond hS_diff hR'_sub (hα_pos k).le (xseq k) (yseq k))
    hz_norm hz_nonpos
  refine ⟨hconv.1, fun σ xPlus hσ hxPlus ↦ ?_, hconv.2.2⟩
  obtain ⟨hx_sol, hx_min⟩ := hconv.2.1 hσ hxPlus
  exact ⟨hx_sol, hx_min, le_csInf (hsol.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hx_min u hu)⟩

/-- **Repaired differentiable normality.** -/
theorem classicalCrit_normality (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ (x : X) (y' : Y), HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X} (hy : ∀ k : ℕ, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k : ℕ, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0)
    {σ : ℕ → ℕ} {xPlus : X} (hσ : Tendsto σ atTop atTop)
    (hxPlus : Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)))
    (hliminf : (0 : EReal) ≤
      liminf (fun k ↦ (R' (xseq (σ k)) (xseq (σ k) - xPlus) : EReal)) atTop) :
    (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus := by
  have hx_sol := ((classicalCrit_convergence hcond hS_diff hR'_sub hsol hy hα_pos hα_lim hδα
    hz_norm hz_nonpos).2.1 hσ hxPlus).1
  obtain ⟨C, hC_pos, hC⟩ := hcond.sim_growth
  have hnorm_conv : (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus := by
    rw [mem_convexNormalCone_iff]; refine ⟨hx_sol, fun u hu ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hε3 : 0 < ε / 3 := by positivity
    have hR'_u : Tendsto (fun k ↦ (-R' (xseq (σ k))) (u - xPlus)) atTop
        (𝓝 ((-R' xPlus) (u - xPlus))) := by
      simpa only [Function.comp_def, neg_apply, StrongDual.toWeakDual_apply] using
        ((WeakDual.eval_continuous (𝕜 := ℝ) (E := X) (u - xPlus)).continuousAt.tendsto.comp
          (hR'_wcont hxPlus)).neg
    have hev1 := hR'_u.eventually (Ici_mem_nhds (sub_lt_self _ hε3))
    have hev2 : ∀ᶠ k in atTop, -(ε / 3) ≤ R' (xseq (σ k)) (xseq (σ k) - xPlus) := by
      have hlt : ((-(ε / 3) : ℝ) : EReal) <
          liminf (fun k ↦ (R' (xseq (σ k)) (xseq (σ k) - xPlus) : EReal)) atTop :=
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hliminf
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
    have hrhs_lim : Tendsto (fun k ↦ C * (δ (σ k) ^ p / α (σ k)) +
        (‖S' (xseq (σ k)) (yseq (σ k)) + α (σ k) • R' (xseq (σ k))‖ / α (σ k)) * ‖u‖)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, zero_mul, add_zero] using
        (tendsto_const_nhds.mul (hδα.comp hσ)).add ((hz_norm.comp hσ).mul tendsto_const_nhds)
    obtain ⟨k, hk1, hk2, hk3⟩ :=
      (hev1.and (hev2.and (hrhs_lim.eventually (Iic_mem_nhds hε3)))).exists
    have hupper := dual_normality_step_bound hcond hC_pos hC (hy (σ k)) (hα_pos (σ k)) hu rfl
      (hasFDerivAt_mem_relSubdiff_zero_of_convexOn (hcond.sim_convex (yseq (σ k)))
        (hS_diff (xseq (σ k)) (yseq (σ k)))) (hz_nonpos (σ k))
    have hsplit : (-R' (xseq (σ k))) (u - xPlus) + R' (xseq (σ k)) (xseq (σ k) - xPlus) =
        (-R' (xseq (σ k))) (u - xseq (σ k)) := by
      have hvec : u - xPlus = (u - xseq (σ k)) + (xseq (σ k) - xPlus) := by abel
      simp only [neg_apply, hvec, map_add]; ring
    linarith
  refine ⟨hnorm_conv, ?_⟩
  rwa [frechetNormalCone_eq_convexNormalCone_of_convex (hcond.convex_solSet y) xPlus]

private lemma classicalCrit_normality_of_tendsto_zero
    (hcond : CriticalPointRegCond X Y S R φ p) {S' : X → Y → StrongDual ℝ X}
    {R' : X → StrongDual ℝ X} (hS_diff : ∀ x y', HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X} (hy : ∀ k, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0)
    {σ : ℕ → ℕ} {xPlus : X} (hσ : Tendsto σ atTop atTop)
    (hxPlus : Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)))
    (hpair : Tendsto (fun k ↦ R' (xseq (σ k)) (xseq (σ k) - xPlus)) atTop (𝓝 0)) :
    (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus :=
  classicalCrit_normality hcond hS_diff hR'_wcont hR'_sub hsol hy hα_pos hα_lim hδα hz_norm
    hz_nonpos hσ hxPlus (((continuous_coe_real_ereal.tendsto 0).comp hpair).liminf_eq).ge

/-- Corollary of `classicalCrit_normality` when `X` is finite-dimensional. -/
theorem classicalCrit_normality_of_finiteDimensional [FiniteDimensional ℝ X]
    (hcond : CriticalPointRegCond X Y S R φ p) {S' : X → Y → StrongDual ℝ X}
    {R' : X → StrongDual ℝ X} (hS_diff : ∀ x y', HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X} (hy : ∀ k, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0)
    {σ : ℕ → ℕ} {xPlus : X} (hσ : Tendsto σ atTop atTop)
    (hxPlus : Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) :
    (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus := by
  have hx_norm : Tendsto (fun k ↦ xseq (σ k)) atTop (𝓝 xPlus) := by
    let b := Module.finBasis ℝ X
    have hcoord (i) := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxPlus
      ⟨b.coord i, LinearMap.continuous_of_finiteDimensional (b.coord i)⟩
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ X)), Tendsto
        (fun k ↦ ∑ i ∈ s, b.coord i (xseq (σ k)) • b i) atTop
        (𝓝 (∑ i ∈ s, b.coord i xPlus • b i)) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih => simp only [Finset.sum_cons]; exact ((hcoord a).smul_const (b a)).add ih
    simpa only [b.coord_apply, b.sum_repr] using hsum Finset.univ
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun k ↦ R' (xseq (σ k))) fun v ↦
    isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _
      ((WeakDual.eval_continuous (𝕜 := ℝ) (E := X) v).continuousAt.tendsto.comp
        (hR'_wcont hxPlus))) |>.imp fun C hC k ↦ hC _ (Set.mem_range_self k)
  have hpair_lim : Tendsto (fun k ↦ R' (xseq (σ k)) (xseq (σ k) - xPlus)) atTop (𝓝 0) := by
    have hdiff0 : Tendsto (fun k ↦ M * ‖xseq (σ k) - xPlus‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds (x := M)).mul (hx_norm.sub (tendsto_const_nhds (x := xPlus))).norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ((R' (xseq (σ k))).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _))) hdiff0)
  exact classicalCrit_normality_of_tendsto_zero hcond hS_diff hR'_wcont hR'_sub hsol hy hα_pos
    hα_lim hδα hz_norm hz_nonpos hσ hxPlus hpair_lim

/-- Corollary of `classicalCrit_normality` when `R'` is weak-to-norm sequentially continuous. -/
theorem classicalCrit_normality_of_weakToNorm (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ x y', HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR'_wnorm : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ R' (u n)) atTop (𝓝 (R' x)))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X} (hy : ∀ k, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0)
    {σ : ℕ → ℕ} {xPlus : X} (hσ : Tendsto σ atTop atTop)
    (hxPlus : Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) :
    (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus := by
  have hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))) := fun x u hu ↦
    ((WeakDual.continuous_of_continuous_eval fun z ↦
      (ContinuousLinearMap.apply ℝ ℝ z).continuous).tendsto (R' x)).comp (hR'_wnorm hu)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hxPlus.isBounded_range_of_toWeakSpace
  have hpert := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ((R' (xseq (σ k)) - R' xPlus).le_opNorm (xseq (σ k) - xPlus)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
        ((hM _ (Set.mem_range_self k)).trans (le_max_left M 0)) le_rfl)) (norm_nonneg _)))
    (by simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (hR'_wnorm hxPlus))).mul tendsto_const_nhds))
  have heval : Tendsto (fun k ↦ R' xPlus (xseq (σ k) - xPlus)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      hxPlus (R' xPlus)).sub (tendsto_const_nhds (x := R' xPlus xPlus))
  have hsplit (k : ℕ) : R' (xseq (σ k)) (xseq (σ k) - xPlus) =
      (R' (xseq (σ k)) - R' xPlus) (xseq (σ k) - xPlus) + R' xPlus (xseq (σ k) - xPlus) := by
    change R' (xseq (σ k)) (xseq (σ k) - xPlus) =
      (R' (xseq (σ k)) (xseq (σ k) - xPlus) - R' xPlus (xseq (σ k) - xPlus)) +
        R' xPlus (xseq (σ k) - xPlus); ring
  have hpair_lim : Tendsto (fun k ↦ R' (xseq (σ k)) (xseq (σ k) - xPlus)) atTop (𝓝 0) := by
    simp_rw [hsplit]; simpa only [zero_add] using hpert.add heval
  exact classicalCrit_normality_of_tendsto_zero hcond hS_diff hR'_wcont hR'_sub hsol hy hα_pos
    hα_lim hδα hz_norm hz_nonpos hσ hxPlus hpair_lim

/-- Corollary of `classicalCrit_normality` when `R'` is monotone (`0 ≤ (R' u - R' v) (u - v)`). -/
theorem classicalCrit_normality_of_monotone (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ x y', HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x)
    (hR'_mono : ∀ u v : X, 0 ≤ (R' u - R' v) (u - v)) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X} (hy : ∀ k, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0)
    {σ : ℕ → ℕ} {xPlus : X} (hσ : Tendsto σ atTop atTop)
    (hxPlus : Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) :
    (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus := by
  have hlower (k : ℕ) : (R' xPlus (xseq (σ k) - xPlus) : EReal) ≤
      (R' (xseq (σ k)) (xseq (σ k) - xPlus) : EReal) := by
    rw [EReal.coe_le_coe_iff]; have hm := hR'_mono (xseq (σ k)) xPlus
    change 0 ≤ R' (xseq (σ k)) (xseq (σ k) - xPlus) - R' xPlus (xseq (σ k) - xPlus) at hm; linarith
  have heval : Tendsto (fun k ↦ (R' xPlus (xseq (σ k) - xPlus) : EReal)) atTop (𝓝 (0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp (by
      simpa only [map_sub, sub_self] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        hxPlus (R' xPlus)).sub (tendsto_const_nhds (x := R' xPlus xPlus)))
  exact classicalCrit_normality hcond hS_diff hR'_wcont hR'_sub hsol hy hα_pos hα_lim hδα hz_norm
    hz_nonpos hσ hxPlus (heval.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall
      hlower)))

/-- Corollary of `classicalCrit_normality` when `R` is convex (`ConvexOn ℝ Set.univ R`). -/
theorem classicalCrit_normality_of_convex (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ x y', HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR_diff : ∀ x, HasFDerivAt R (R' x) x)
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR_conv : ConvexOn ℝ Set.univ R) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X} (hy : ∀ k, dist (yseq k) y ≤ δ k)
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0)
    {σ : ℕ → ℕ} {xPlus : X} (hσ : Tendsto σ atTop atTop)
    (hxPlus : Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) :
    (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus := by
  have hR'_sub (x : X) : R' x ∈ relSubdiff R φ x := relSubdiff_zero_subset hcond.bound_nonneg x
    (hasFDerivAt_mem_relSubdiff_zero_of_convexOn hR_conv (hR_diff x))
  have hR'_mono (u v : X) : 0 ≤ (R' u - R' v) (u - v) := by
    have hu := mem_relSubdiff_iff.mp
      (hasFDerivAt_mem_relSubdiff_zero_of_convexOn hR_conv (hR_diff u)) v
    have hv := mem_relSubdiff_iff.mp
      (hasFDerivAt_mem_relSubdiff_zero_of_convexOn hR_conv (hR_diff v)) u
    simp only [Pi.zero_apply, add_zero] at hu hv; rw [← neg_sub u v, map_neg] at hu
    change 0 ≤ R' u (u - v) - R' v (u - v); linarith
  exact classicalCrit_normality_of_monotone hcond hS_diff hR'_wcont hR'_sub hR'_mono hsol
    hy hα_pos hα_lim hδα hz_norm hz_nonpos hσ hxPlus

/-- **Repaired differentiable proposition (Proposition 3.8, `main.tex:662-674`, bundled
statement).** -/
theorem prop_convergence (hcond : CriticalPointRegCond X Y S R φ p)
    {S' : X → Y → StrongDual ℝ X} {R' : X → StrongDual ℝ X}
    (hS_diff : ∀ x y', HasFDerivAt (fun u ↦ S u y') (S' x y') x)
    (hR_diff : ∀ x, HasFDerivAt R (R' x) x)
    (hS'_wcont : ∀ ⦃x : X⦄ ⦃y' : Y⦄ ⦃u : ℕ → X⦄ ⦃v : ℕ → Y⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto v atTop (𝓝 y') → Tendsto (fun n ↦ StrongDual.toWeakDual (S' (u n) (v n))) atTop
        (𝓝 (StrongDual.toWeakDual (S' x y'))))
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x) {y : Y} (hsol : (solSet S y).Nonempty) :
    (∀ {α : ℝ}, 0 < α → ∀ yδ : Y, ∃ x : X, S' x yδ + α • R' x = 0 ∧
      IsRelCritPoint (tikhonovObj S R α yδ) φ x ∧
      IsRelCritPoint (tikhonovObj S R α yδ) (fun u ↦ α * φ u) x) ∧
    (∀ {yδ : Y} {α : ℝ}, 0 < α → ∀ {yseq : ℕ → Y} {xseq : ℕ → X},
      Tendsto yseq atTop (𝓝 yδ) →
      Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α • R' (xseq k)‖) atTop (𝓝 0) →
      (∀ k, (S' (xseq k) (yseq k) + α • R' (xseq k)) (xseq k) ≤ 0) →
      (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
      (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
        Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
        S' xPlus yδ + α • R' xPlus = 0 ∧
          IsRelCritPoint (tikhonovObj S R α yδ) (fun u ↦ α * φ u) xPlus)) ∧
    (∀ {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X},
      (∀ k, dist (yseq k) y ≤ δ k) → (∀ k, 0 < α k) → Tendsto α atTop (𝓝 0) →
      Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0) →
      Tendsto (fun k ↦ ‖S' (xseq k) (yseq k) + α k • R' (xseq k)‖ / α k) atTop (𝓝 0) →
      (∀ k, (S' (xseq k) (yseq k) + α k • R' (xseq k)) (xseq k) ≤ 0) →
      (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
      (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
        Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
        xPlus ∈ solSet S y ∧ (∀ u ∈ solSet S y, R xPlus ≤ R u + φ u) ∧
          R xPlus ≤ sInf ((fun u ↦ R u + φ u) '' solSet S y) ∧
          ((0 : EReal) ≤ liminf (fun k ↦ (R' (xseq (σ k)) (xseq (σ k) - xPlus) : EReal)) atTop →
            (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
              (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus)) ∧
      (∀ x₀ ∈ solSet S y, (∀ u ∈ solSet S y, u = x₀) →
        Tendsto (fun k ↦ toWeakSpace ℝ X (xseq k)) atTop (𝓝 (toWeakSpace ℝ X x₀)))) := by
  refine ⟨fun hα yδ ↦ classicalCrit_existence hcond hS_diff hR_diff hR'_sub hα yδ,
    fun {_ _} hα {_ _} hy hz hz0 ↦
      classicalCrit_stability hcond hS_diff hS'_wcont hR'_wcont hR'_sub hα hy hz hz0,
    fun {_ _ _ _} hy hαp hαl hδα hzn hz0 ↦ ?_⟩
  have hc := classicalCrit_convergence hcond hS_diff hR'_sub hsol hy hαp hαl hδα hzn hz0
  refine ⟨hc.1, fun σ xPlus hσ hxPlus ↦ ?_, hc.2.2⟩
  obtain ⟨h1, h2, h3⟩ := hc.2.1 hσ hxPlus
  exact ⟨h1, h2, h3, fun hl ↦ classicalCrit_normality hcond hS_diff hR'_wcont hR'_sub hsol hy
    hαp hαl hδα hzn hz0 hσ hxPlus hl⟩

end DifferentiableCase

section NormDiscrepancyLemma

private lemma normDiscrepancy_hasFDerivAt_and_ker {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : X →L[ℝ] Y) {p : ℝ} (hnorm_diff : Differentiable ℝ (fun v : Y ↦ ‖v‖ ^ p))
    (x : X) (y' : Y) : DifferentiableAt ℝ (fun u : X ↦ (1 / p) * ‖K u - y'‖ ^ p) x ∧
      ∀ x₀ : X, K x₀ = 0 → fderiv ℝ (fun u : X ↦ (1 / p) * ‖K u - y'‖ ^ p) x x₀ = 0 := by
  let g : Y → ℝ := fun v ↦ (1 / p) * ‖v‖ ^ p
  have hcomp : HasFDerivAt (fun u : X ↦ g (K u - y')) ((fderiv ℝ g (K x - y')).comp K) x := by
    simpa only [Function.comp_def] using
      ((hnorm_diff (K x - y')).const_mul (1 / p)).hasFDerivAt.comp x (K.hasFDerivAt.sub_const y')
  refine ⟨hcomp.differentiableAt, fun x₀ hx₀ ↦ ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hx₀, map_zero]

/-- **Repaired Lemma 3.9 (`main.tex:689-692`).** For `S x y' = (1 / p) * ‖K x - y'‖ ^ p`
with differentiable `‖·‖ ^ p`, any weak limit `xPlus` satisfies `(-R' xPlus) ∈ ker(K)^⊥`
directly without needing weak continuity of `S'` or the `liminf` hypothesis of the differentiable
normality criterion. -/
theorem lemma_convergence {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : X →L[ℝ] Y) {R φ : X → ℝ} {R' : X → StrongDual ℝ X} {p : ℝ}
    (hnorm_diff : Differentiable ℝ (fun v : Y ↦ ‖v‖ ^ p))
    (hcond : CriticalPointRegCond X Y (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) R φ p)
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x)
    {y : Y} (hsol : (solSet (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X}
    (hy : ∀ k, dist (yseq k) y ≤ δ k) (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦
      ‖fderiv ℝ (fun u ↦ (1 / p) * ‖K u - yseq k‖ ^ p) (xseq k) + α k • R' (xseq k)‖ / α k)
      atTop (𝓝 0))
    (hz_nonpos : ∀ k, (fderiv ℝ (fun u ↦ (1 / p) * ‖K u - yseq k‖ ^ p) (xseq k) +
      α k • R' (xseq k)) (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      xPlus ∈ solSet (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) y ∧
        (∀ u ∈ solSet (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) y, R xPlus ≤ R u + φ u) ∧
        (-R' xPlus) ∈ (LinearMap.ker K.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip ∧
        (∀ x₀ : X, K x₀ = 0 → (-R' xPlus) x₀ = 0)) := by
  have hS_diff (x y') := (normDiscrepancy_hasFDerivAt_and_ker K hnorm_diff x y').1.hasFDerivAt
  have hconv := classicalCrit_convergence hcond hS_diff hR'_sub hsol hy hα_pos hα_lim hδα
    hz_norm hz_nonpos
  refine ⟨hconv.1, fun σ xPlus hσ hxPlus ↦ ?_⟩
  obtain ⟨hx_sol, hx_min, -⟩ := hconv.2.1 hσ hxPlus
  have hker : ∀ x₀ : X, K x₀ = 0 → (-R' xPlus) x₀ = 0 := fun x₀ hx₀ ↦ by
    have hR'_lim : Tendsto (fun k ↦ (-R' (xseq (σ k))) x₀) atTop (𝓝 ((-R' xPlus) x₀)) := by
      simpa only [Function.comp_def, neg_apply, StrongDual.toWeakDual_apply] using
        ((WeakDual.eval_continuous (𝕜 := ℝ) (E := X) x₀).continuousAt.tendsto.comp
          (hR'_wcont hxPlus)).neg
    have hzero_lim : Tendsto (fun k ↦ (-R' (xseq (σ k))) x₀) atTop (𝓝 0) := by
      have hn : Tendsto (fun k ↦ (‖fderiv ℝ (fun u ↦ (1 / p) * ‖K u - yseq (σ k)‖ ^ p)
          (xseq (σ k)) + α (σ k) • R' (xseq (σ k))‖ / α (σ k)) * ‖x₀‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using (hz_norm.comp hσ).mul tendsto_const_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hn)
      have hS0 := (normDiscrepancy_hasFDerivAt_and_ker K hnorm_diff (xseq (σ k)) (yseq (σ k))).2
        x₀ hx₀
      set z := fderiv ℝ (fun u ↦ (1 / p) * ‖K u - yseq (σ k)‖ ^ p) (xseq (σ k)) +
        α (σ k) • R' (xseq (σ k))
      have hz_eq : (-R' (xseq (σ k))) x₀ = -(z x₀) / α (σ k) := by
        have hza : z x₀ = α (σ k) * R' (xseq (σ k)) x₀ := by
          change fderiv ℝ (fun u ↦ (1 / p) * ‖K u - yseq (σ k)‖ ^ p) (xseq (σ k)) x₀ +
            α (σ k) * R' (xseq (σ k)) x₀ = _; rw [hS0, zero_add]
        have hne : α (σ k) ≠ 0 := (hα_pos (σ k)).ne'
        change -R' (xseq (σ k)) x₀ = -(z x₀) / α (σ k); field_simp; linarith
      rw [hz_eq, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (hα_pos (σ k)), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (z.le_opNorm x₀) (hα_pos (σ k)).le
    exact tendsto_nhds_unique hR'_lim hzero_lim
  refine ⟨hx_sol, hx_min, ?_, hker⟩
  rw [Submodule.mem_orthogonalBilin]; exact fun x₀ hx₀ ↦ hker x₀ (LinearMap.mem_ker.mp hx₀)

/-- Corollary of `lemma_convergence` for `S x y' = (1 / p) * ‖K x - y'‖ ^ p` (`1 < p`),
constructing `CriticalPointRegCond` directly from reflexivity, nonnegativity, weak sequential
lsc, relative subdifferentiability, and coercivity. -/
theorem lemma_convergence_of_normPow {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : X →L[ℝ] Y) {R φ : X → ℝ} {R' : X → StrongDual ℝ X} {p : ℝ}
    (hp : 1 < p) (hnorm_diff : Differentiable ℝ (fun v : Y ↦ ‖v‖ ^ p))
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hR_nonneg : ∀ x : X, 0 ≤ R x) (hφ_nonneg : ∀ x : X, 0 ≤ φ x)
    (hR_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (R x : EReal)))
    (hcoerc : ∀ α : ℝ, 0 < α → ∀ yδ : Y, TauCeti.IsNormCoercive
      (fun x ↦ (((1 / p) * ‖K x - yδ‖ ^ p + α * R x : ℝ) : EReal)))
    (hR'_wcont : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (R' x))))
    (hR'_sub : ∀ x : X, R' x ∈ relSubdiff R φ x)
    {y : Y} (hsol : (solSet (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) y).Nonempty)
    {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X}
    (hy : ∀ k, dist (yseq k) y ≤ δ k) (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_norm : Tendsto (fun k ↦
      ‖fderiv ℝ (fun u ↦ (1 / p) * ‖K u - yseq k‖ ^ p) (xseq k) + α k • R' (xseq k)‖ / α k)
      atTop (𝓝 0))
    (hz_nonpos : ∀ k, (fderiv ℝ (fun u ↦ (1 / p) * ‖K u - yseq k‖ ^ p) (xseq k) +
      α k • R' (xseq k)) (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      xPlus ∈ solSet (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) y ∧
        (∀ u ∈ solSet (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) y, R xPlus ≤ R u + φ u) ∧
        (-R' xPlus) ∈ (LinearMap.ker K.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip ∧
        (∀ x₀ : X, K x₀ = 0 → (-R' xPlus) x₀ = 0)) := by
  have hcond : CriticalPointRegCond X Y (fun x y' ↦ (1 / p) * ‖K x - y'‖ ^ p) R φ p := by
    simpa only [ContinuousLinearMap.id_apply] using criticalPointRegCond_of_scaledNormPow K
      (ContinuousLinearMap.id ℝ Y) (div_nonneg zero_le_one (zero_lt_one.trans hp).le) hp.le hrefl
      hR_nonneg hφ_nonneg hR_wlsc (isRelSubdiff_iff.mpr fun x ↦ ⟨R' x, hR'_sub x⟩)
      (fun α hα yδ ↦ by simpa only [ContinuousLinearMap.id_apply] using hcoerc α hα yδ)
  exact lemma_convergence K hnorm_diff hcond hR'_wcont hR'_sub hsol hy hα_pos hα_lim hδα
    hz_norm hz_nonpos

end NormDiscrepancyLemma

/-! ### Infinite-dimensional `ℓ²(ℕ)` joint non-vacuity witness -/

section L2Witness

private abbrev L2Seq := lp (fun _ : ℕ ↦ ℝ) 2
private noncomputable def l2Quartic (t : ℝ) : ℝ := (t - 1) ^ 2 * (t + 1 / 2) ^ 2
private noncomputable def l2QuarticDeriv (t : ℝ) : ℝ :=
  2 * (t - 1) * (t + 1 / 2) ^ 2 + (t - 1) ^ 2 * (2 * (t + 1 / 2))

private lemma l2Quartic_hasDerivAt (t : ℝ) : HasDerivAt l2Quartic (l2QuarticDeriv t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := by
    simpa only [Pi.sub_def, id_eq, sub_zero] using (hasDerivAt_id t).sub (hasDerivAt_const t 1)
  have h2 : HasDerivAt (fun u : ℝ ↦ u + 1 / 2) 1 t := by
    simpa only [Pi.add_def, id_eq, add_zero] using
      (hasDerivAt_id t).add (hasDerivAt_const t (1 / 2))
  have hd := HasDerivAt.mul (h1.pow 2) (h2.pow 2)
  rw [show ((fun u : ℝ ↦ u - 1) ^ 2 * (fun u : ℝ ↦ u + 1 / 2) ^ 2) = l2Quartic from rfl] at hd
  convert hd using 1; dsimp [l2QuarticDeriv]; ring

private lemma l2_not_finiteDimensional : ¬ FiniteDimensional ℝ L2Seq := by
  intro hfin; let d := Module.finrank ℝ L2Seq
  have horth : Orthonormal ℝ (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) := by
    rw [orthonormal_iff_ite]; intro i j; rw [lp.inner_single_left, lp.single_apply]
    split_ifs with hij <;> simp [hij]
  have hcard := ((horth.comp (fun i : Fin (d + 1) ↦ i.1) Fin.val_injective).linearIndependent
    ).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; have hle : d + 1 ≤ d := hcard; omega

private lemma l2Single_apply (i j : ℕ) :
    (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) j = if i = j then 1 else 0 := by
  rw [lp.coeFn_single]; split_ifs with hij <;> simp [hij, Ne.symm]

private noncomputable def l2K : L2Seq →L[ℝ] L2Seq :=
  diagMulLpCLM 2 (fun i ↦ if i = 0 then 0 else 1) ⟨1, fun i ↦ by split_ifs <;> norm_num⟩
private noncomputable def l2S (x y' : L2Seq) : ℝ := (1 / 2 : ℝ) * ‖l2K x - y'‖ ^ 2
private noncomputable def l2R (x : L2Seq) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2 + l2Quartic (x 0)
private noncomputable def l2π₀ : StrongDual ℝ L2Seq := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
private noncomputable def l2S' (x y' : L2Seq) : StrongDual ℝ L2Seq :=
  (InnerProductSpace.toDual ℝ L2Seq (l2K x - y')).comp l2K
private noncomputable def l2R' (x : L2Seq) : StrongDual ℝ L2Seq :=
  InnerProductSpace.toDual ℝ L2Seq x + l2QuarticDeriv (x 0) • l2π₀
private lemma l2K_symm (u v : L2Seq) : ⟪l2K u, v⟫_ℝ = ⟪u, l2K v⟫_ℝ := by
  simp only [l2K, lp.inner_eq_tsum, diagMulLpCLM_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]; exact tsum_congr fun i ↦ by ring
private lemma l2K_e0 : l2K (lp.single 2 0 (1 : ℝ)) = 0 := by
  ext i; simp only [l2K, diagMulLpCLM_apply, lp.coeFn_zero, Pi.zero_apply]
  by_cases hi : i = 0 <;> simp [hi]
private lemma l2K_epos {m : ℕ} (hm : m ≠ 0) : l2K (lp.single 2 m (1 : ℝ)) = lp.single 2 m 1 := by
  ext i; simp only [l2K, diagMulLpCLM_apply]; by_cases hi : i = m <;> simp [hi, hm]
private noncomputable def l2φ₀ : ℝ → ℝ :=
  (exists_bound_fderiv_mem_relSubdiff_quartic (-1) (1 / 2) 0 le_rfl).choose
private lemma l2φ₀_nn (s : ℝ) : 0 ≤ l2φ₀ s :=
  (exists_bound_fderiv_mem_relSubdiff_quartic (-1) (1 / 2) 0 le_rfl).choose_spec.1 s
private lemma l2φ₀_sub (t : ℝ) : deriv (fun u : ℝ ↦ (u + (-1)) ^ 2 * (u + 1 / 2) ^ 2 +
    (0 : ℝ) * u ^ 2) t • ContinuousLinearMap.id ℝ ℝ ∈
    relSubdiff (fun u : ℝ ↦ (u + (-1)) ^ 2 * (u + 1 / 2) ^ 2 + (0 : ℝ) * u ^ 2) l2φ₀ t :=
  (exists_bound_fderiv_mem_relSubdiff_quartic (-1) (1 / 2) 0 le_rfl).choose_spec.2 t
private noncomputable def l2φ (x : L2Seq) : ℝ := l2φ₀ (x 0)
private noncomputable def l2e (i : ℕ) : L2Seq := lp.single 2 i (1 : ℝ)
private noncomputable def l2y : L2Seq := l2e 1
private noncomputable def l2α (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private noncomputable def l2δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
private noncomputable def l2yseq (n : ℕ) : L2Seq := l2y + l2δ n • l2e (n + 2)
private noncomputable def l2xseq (n : ℕ) : L2Seq :=
  (1 / 2 : ℝ) • l2e 0 + (1 / (1 + l2α n)) • l2e 1 + (l2δ n / (1 + l2α n)) • l2e (n + 2)
private noncomputable def l2xPlus : L2Seq := (1 / 2 : ℝ) • l2e 0 + l2e 1
private noncomputable def l2x₀ : L2Seq := l2e 0
private lemma l2e_norm (i : ℕ) : ‖l2e i‖ = 1 := by
  dsimp [l2e]; rw [lp.norm_single (by norm_num), norm_one]

private lemma l2_hS_diff (x y' : L2Seq) : HasFDerivAt (fun u ↦ l2S u y') (l2S' x y') x :=
  (((l2K.hasFDerivAt (x := x)).sub_const y').norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul]
    change 1 / 2 * (2 * ⟪l2K x - y', l2K v⟫_ℝ) = l2S' x y' v
    simp only [l2S', ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]; ring)

private lemma l2_hR_diff (x : L2Seq) : HasFDerivAt l2R (l2R' x) x :=
  (((hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, nsmul_eq_mul]
    change 1 / 2 * (2 * ⟪x, v⟫_ℝ) = InnerProductSpace.toDual ℝ L2Seq x v
    rw [InnerProductSpace.toDual_apply_apply]; ring)).add
    (show HasFDerivAt (l2Quartic ∘ l2π₀) (l2QuarticDeriv (l2π₀ x) • l2π₀) x from
      (l2Quartic_hasDerivAt (l2π₀ x)).comp_hasFDerivAt x l2π₀.hasFDerivAt)

private lemma l2_hR'_sub (x : L2Seq) : l2R' x ∈ relSubdiff l2R l2φ x := by
  rw [mem_relSubdiff_iff]; intro u
  have h1 : (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, u - x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    have hsq := norm_sub_sq_real u x; have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u - x‖ ^ 2 := by positivity
    rw [real_inner_comm] at hsq; rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have h2 : l2Quartic (x 0) + l2QuarticDeriv (x 0) * (u 0 - x 0) ≤
      l2Quartic (u 0) + l2φ₀ (u 0) := by
    have h := mem_relSubdiff_iff.mp (l2φ₀_sub (x 0)) (u 0)
    have heq (s : ℝ) : (s + (-1)) ^ 2 * (s + 1 / 2) ^ 2 + 0 * s ^ 2 = l2Quartic s := by
      dsimp [l2Quartic]; ring
    rw [show (fun s : ℝ ↦ (s + (-1)) ^ 2 * (s + 1 / 2) ^ 2 + 0 * s ^ 2) = l2Quartic from
      funext heq, (l2Quartic_hasDerivAt (x 0)).deriv] at h
    simpa only [heq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using h
  change (1 / 2 : ℝ) * ‖x‖ ^ 2 + l2Quartic (x 0) +
      (⟪x, u - x⟫_ℝ + l2QuarticDeriv (x 0) * (u 0 - x 0)) ≤
    (1 / 2 : ℝ) * ‖u‖ ^ 2 + l2Quartic (u 0) + l2φ₀ (u 0); linarith

private lemma l2_hcond : CriticalPointRegCond L2Seq L2Seq l2S l2R l2φ 2 := by
  have h1 : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun x : L2Seq ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]; intro x u hu
    simpa only [EReal.coe_mul, Real.rpow_two] using TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      ((TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := L2Seq)
        (by norm_num : (1 : ℝ) ≤ 2)).const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)) hu
  have hc : Continuous l2Quartic := by
    change Continuous (fun t : ℝ ↦ (t - 1) ^ 2 * (t + 1 / 2) ^ 2); fun_prop
  have h2 : TauCeti.IsWeakSeqLowerSemicontinuous (fun x : L2Seq ↦ (l2Quartic (x 0) : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]; intro x u hu
    change (l2Quartic (l2π₀ x) : EReal) ≤ liminf (fun n ↦ (l2Quartic (l2π₀ (u n)) : EReal)) atTop
    exact ((continuous_coe_real_ereal.tendsto _).comp (hc.continuousAt.tendsto.comp
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu l2π₀))).liminf_eq.ge
  have hR_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x : L2Seq ↦ (l2R x : EReal)) := by
    simpa only [l2R, EReal.coe_add] using h1.add h2
  have hcoerc : ∀ α : ℝ, 0 < α → ∀ yδ : L2Seq, TauCeti.IsNormCoercive
      (fun x ↦ (((1 / 2 : ℝ) * ‖l2K x - yδ‖ ^ (2 : ℝ) + α * l2R x : ℝ) : EReal)) := by
    intro α hα yδ; refine TauCeti.isNormCoercive_of_rpow_norm_le (half_pos hα) (β := 0)
      (by norm_num : (1 : ℝ) ≤ 2) fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    have hq_nn : 0 ≤ l2Quartic (x 0) := by dsimp [l2Quartic]; positivity
    rw [Real.rpow_two, sub_zero]; dsimp [l2R]
    rw [show α * (1 / 2 * ‖x‖ ^ 2 + l2Quartic (x 0)) =
      α / 2 * ‖x‖ ^ 2 + α * l2Quartic (x 0) from by ring]
    exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (mul_nonneg hα.le hq_nn))
  have hc := criticalPointRegCond_of_scaledNormPow l2K (ContinuousLinearMap.id ℝ L2Seq)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) ≤ 2)
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (fun x ↦ by dsimp [l2R, l2Quartic]; positivity) (fun x ↦ l2φ₀_nn (x 0)) hR_wlsc
    (isRelSubdiff_iff.mpr fun x ↦ ⟨l2R' x, l2_hR'_sub x⟩)
    (fun α hα yδ ↦ by simpa only [ContinuousLinearMap.id_apply] using hcoerc α hα yδ)
  rwa [show (fun x y' : L2Seq ↦ (1 / 2 : ℝ) * ‖ContinuousLinearMap.id ℝ L2Seq
    (l2K x - y')‖ ^ (2 : ℝ)) = l2S from by ext x y'; simp [l2S]] at hc

private lemma l2_hR_not_conv : ¬ ConvexOn ℝ Set.univ l2R := fun hconv ↦ by
  have hmid := hconv.2 (Set.mem_univ ((-1 / 2 : ℝ) • l2e 0)) (Set.mem_univ (l2e 0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • ((-1 / 2 : ℝ) • l2e 0) + (1 / 2 : ℝ) • l2e 0 =
      (1 / 4 : ℝ) • l2e 0 := by rw [smul_smul]; module
  have hv (c : ℝ) : l2R (c • l2e 0) = (1 / 2 : ℝ) * |c| ^ 2 + l2Quartic c := by
    change (1 / 2 : ℝ) * ‖c • l2e 0‖ ^ 2 + l2Quartic ((c • l2e 0) 0) = _
    rw [norm_smul, l2e_norm, mul_one, Real.norm_eq_abs, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, l2e, l2Single_apply]; simp
  change l2R ((1 / 2 : ℝ) • ((-1 / 2 : ℝ) • l2e 0) + (1 / 2 : ℝ) • l2e 0) ≤
    (1 / 2 : ℝ) * l2R ((-1 / 2 : ℝ) • l2e 0) + (1 / 2 : ℝ) * l2R (l2e 0) at hmid
  rw [hcomb, hv, hv, show l2R (l2e 0) = 1 / 2 from
    by simpa using (hv 1).trans (by dsimp [l2Quartic]; norm_num)] at hmid
  dsimp [l2Quartic] at hmid; norm_num at hmid

private lemma l2_hS'_wcont ⦃x y' : L2Seq⦄ ⦃u v : ℕ → L2Seq⦄
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ L2Seq (u n)) atTop (𝓝 (toWeakSpace ℝ L2Seq x)))
    (hv : Tendsto v atTop (𝓝 y')) : Tendsto (fun n ↦ StrongDual.toWeakDual (l2S' (u n) (v n)))
      atTop (𝓝 (StrongDual.toWeakDual (l2S' x y'))) :=
  (WeakBilin.isEmbedding (B := topDualPairing ℝ L2Seq)
    ContinuousLinearMap.coe_injective).tendsto_nhds_iff.mpr <| tendsto_pi_nhds.mpr fun w ↦ by
    have heq (z q : L2Seq) : topDualPairing ℝ L2Seq (StrongDual.toWeakDual (l2S' z q)) w =
        ((InnerProductSpace.toDual ℝ L2Seq (l2K w)).comp l2K) z -
          (InnerProductSpace.toDual ℝ L2Seq (l2K w)) q := by
      change ⟪l2K z - q, l2K w⟫_ℝ = ⟪l2K w, l2K z⟫_ℝ - ⟪l2K w, q⟫_ℝ
      rw [inner_sub_left, real_inner_comm (l2K z) (l2K w), real_inner_comm q (l2K w)]
    have h0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
      ((InnerProductSpace.toDual ℝ L2Seq (l2K w)).comp l2K)).sub
      (((InnerProductSpace.toDual ℝ L2Seq (l2K w)).continuous.tendsto y').comp hv)
    exact (h0.congr' (Eventually.of_forall fun n ↦ (heq (u n) (v n)).symm)).trans_eq
      (congrArg 𝓝 (heq x y').symm)

private lemma l2_hR'_wcont ⦃x : L2Seq⦄ ⦃u : ℕ → L2Seq⦄
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ L2Seq (u n)) atTop (𝓝 (toWeakSpace ℝ L2Seq x))) :
    Tendsto (fun n ↦ StrongDual.toWeakDual (l2R' (u n))) atTop
      (𝓝 (StrongDual.toWeakDual (l2R' x))) :=
  (WeakBilin.isEmbedding (B := topDualPairing ℝ L2Seq)
    ContinuousLinearMap.coe_injective).tendsto_nhds_iff.mpr <| tendsto_pi_nhds.mpr fun w ↦ by
    have hc : Continuous l2QuarticDeriv := by
      change Continuous (fun t : ℝ ↦ 2 * (t - 1) * (t + 1 / 2) ^ 2 +
        (t - 1) ^ 2 * (2 * (t + 1 / 2))); fun_prop
    have heq (z : L2Seq) : topDualPairing ℝ L2Seq (StrongDual.toWeakDual (l2R' z)) w =
        InnerProductSpace.toDual ℝ L2Seq w z + l2QuarticDeriv (l2π₀ z) * l2π₀ w := by
      change ⟪z, w⟫_ℝ + l2QuarticDeriv (l2π₀ z) * l2π₀ w =
        ⟪w, z⟫_ℝ + l2QuarticDeriv (l2π₀ z) * l2π₀ w; rw [real_inner_comm]
    have h0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
      (InnerProductSpace.toDual ℝ L2Seq w)).add
      ((hc.continuousAt.tendsto.comp
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu l2π₀)).mul
        (tendsto_const_nhds (x := l2π₀ w)))
    exact (h0.congr' (Eventually.of_forall fun n ↦ (heq (u n)).symm)).trans_eq
      (congrArg 𝓝 (heq x).symm)

private lemma l2_hcrit_eq (n : ℕ) : l2S' (l2xseq n) (l2yseq n) + l2α n • l2R' (l2xseq n) = 0 := by
  have hπ₀_eq : l2π₀ = InnerProductSpace.toDual ℝ L2Seq (l2e 0) := by
    ext v; change v 0 = ⟪l2e 0, v⟫_ℝ
    rw [l2e, lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one]
  have hx_0 : l2xseq n 0 = 1 / 2 := by
    change ((1 / 2 : ℝ) • l2e 0 + (1 / (1 + l2α n)) • l2e 1 +
        (l2δ n / (1 + l2α n)) • l2e (n + 2)) 0 = 1 / 2
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      l2e, l2Single_apply]; norm_num
  have hKx : l2K (l2xseq n) - l2yseq n =
      (1 / (1 + l2α n) - 1) • l2e 1 + (l2δ n / (1 + l2α n) - l2δ n) • l2e (n + 2) := by
    have hn : l2K (l2xseq n) =
        (1 / (1 + l2α n)) • l2e 1 + (l2δ n / (1 + l2α n)) • l2e (n + 2) := by
      dsimp [l2xseq, l2e]; rw [map_add, map_add, map_smul, map_smul, map_smul, l2K_e0, smul_zero,
        zero_add, l2K_epos one_ne_zero, l2K_epos (by omega)]
    rw [hn]; dsimp [l2yseq, l2y]; module
  have hS'_eq : l2S' (l2xseq n) (l2yseq n) =
      InnerProductSpace.toDual ℝ L2Seq (l2K (l2xseq n) - l2yseq n) := by
    ext v; simp only [l2S', ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    rw [← l2K_symm, hKx, map_add, map_smul, map_smul]; dsimp [l2e]
    rw [l2K_epos one_ne_zero, l2K_epos (by omega)]
  have hR'_eq : l2R' (l2xseq n) = InnerProductSpace.toDual ℝ L2Seq
      ((1 / (1 + l2α n)) • l2e 1 + (l2δ n / (1 + l2α n)) • l2e (n + 2)) := by
    have hd : l2QuarticDeriv (1 / 2) = -1 / 2 := by dsimp [l2QuarticDeriv]; norm_num
    dsimp [l2R']; rw [hx_0, hd, hπ₀_eq, ← map_smul, ← map_add]; congr 1; dsimp [l2xseq]; module
  rw [hS'_eq, hR'_eq, hKx, ← map_smul, ← map_add]
  have hne : 1 + l2α n ≠ 0 := by dsimp [l2α]; positivity
  have hc1 : (1 / (1 + l2α n) - 1) + l2α n * (1 / (1 + l2α n)) = 0 := by field_simp; ring
  have hc2 : (l2δ n / (1 + l2α n) - l2δ n) + l2α n * (l2δ n / (1 + l2α n)) = 0 := by
    field_simp; ring
  rw [show ((1 / (1 + l2α n) - 1) • l2e 1 + (l2δ n / (1 + l2α n) - l2δ n) • l2e (n + 2)) +
      l2α n • ((1 / (1 + l2α n)) • l2e 1 + (l2δ n / (1 + l2α n)) • l2e (n + 2)) = 0 by
    calc _ = ((1 / (1 + l2α n) - 1) + l2α n * (1 / (1 + l2α n))) • l2e 1 +
            ((l2δ n / (1 + l2α n) - l2δ n) + l2α n * (l2δ n / (1 + l2α n))) • l2e (n + 2) := by
            module
      _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero], map_zero]

private lemma l2_hδ_lim : Tendsto l2δ atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2

private lemma l2_hx_norm_lim : Tendsto l2xseq atTop (𝓝 l2xPlus) := by
  have hα_lim : Tendsto l2α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n ↦ (1 / (1 + l2α n)) • l2e 1) atTop
      (𝓝 (((1 : ℝ) / (1 + (0 : ℝ))) • l2e 1)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hα_lim) (by norm_num)).smul tendsto_const_nhds
  rw [add_zero, div_one, one_smul] at h1
  have h2 : Tendsto (fun n ↦ (l2δ n / (1 + l2α n)) • l2e (n + 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ l2δ n / (1 + l2α n)) atTop (𝓝 (0 / (1 + 0))) :=
      l2_hδ_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).add hα_lim) (by norm_num)
    rw [add_zero, zero_div] at hdiv
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hdiv)
    rw [norm_smul, l2e_norm, mul_one, Real.norm_of_nonneg (by dsimp [l2δ, l2α]; positivity)]
  change Tendsto (fun n ↦ (1 / 2 : ℝ) • l2e 0 + (1 / (1 + l2α n)) • l2e 1 +
      (l2δ n / (1 + l2α n)) • l2e (n + 2)) atTop (𝓝 ((1 / 2 : ℝ) • l2e 0 + l2e 1))
  simpa only [add_zero] using ((tendsto_const_nhds (x := (1 / 2 : ℝ) • l2e 0)).add h1).add h2

/-- Concrete infinite-dimensional joint non-vacuity witness on `X = Y = ℓ²(ℕ)` with
`K = diagMulLpCLM 2 (fun i ↦ if i = 0 then 0 else 1)` (nontrivial `ker K`),
`S x y' = (1 / 2) * ‖K x - y'‖ ^ 2`, and nonconvex
`R x = (1 / 2) * ‖x‖ ^ 2 + ((x 0 - 1) ^ 2 * (x 0 + 1 / 2) ^ 2)`. Simultaneously verifies
`CriticalPointRegCond`, nonconvexity of `R`, `∀ x, R' x ∈ relSubdiff R φ x`, weak* continuity
of `S'` and `R'`, existence, convergence, normality, `ker(K)^⊥`, and `R y < R xPlus`. -/
theorem l2Regularization_witness :
    let k : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
    let hk : ∃ C : ℝ, ∀ i : ℕ, |k i| ≤ C := ⟨1, fun i ↦ by dsimp [k]; split_ifs <;> norm_num⟩
    let K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := diagMulLpCLM 2 k hk
    let S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
      fun x y' ↦ (1 / 2 : ℝ) * ‖K x - y'‖ ^ 2
    let R : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (x 0 - 1) ^ 2 * (x 0 + 1 / 2) ^ 2
    let π₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    let S' : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      fun x y' ↦ (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (K x - y')).comp K
    let R' : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      fun x ↦ InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x +
        (2 * (x 0 - 1) * (x 0 + 1 / 2) ^ 2 + (x 0 - 1) ^ 2 * (2 * (x 0 + 1 / 2))) • π₀
    ∃ (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (y : lp (fun _ : ℕ ↦ ℝ) 2)
      (yseq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (δ α : ℕ → ℝ) (xseq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (xPlus x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧ K x₀ = 0 ∧ x₀ ≠ 0 ∧
      CriticalPointRegCond (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) S R φ 2 ∧
      ¬ ConvexOn ℝ Set.univ R ∧
      (∀ x y', HasFDerivAt (fun u ↦ S u y') (S' x y') x) ∧ (∀ x, HasFDerivAt R (R' x) x) ∧
      (∀ x, R' x ∈ relSubdiff R φ x) ∧
      (∀ ⦃x y' : lp (fun _ : ℕ ↦ ℝ) 2⦄ ⦃u v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x)) →
        Tendsto v atTop (𝓝 y') → Tendsto (fun n ↦ StrongDual.toWeakDual (S' (u n) (v n))) atTop
          (𝓝 (StrongDual.toWeakDual (S' x y')))) ∧
      (∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄ ⦃u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x)) →
        Tendsto (fun n ↦ StrongDual.toWeakDual (R' (u n))) atTop
          (𝓝 (StrongDual.toWeakDual (R' x)))) ∧
      (relCritPoints (tikhonovObj S R 1 y) (fun u ↦ 1 * φ u)).Nonempty ∧ y ∈ solSet S y ∧
      (∀ k : ℕ, dist (yseq k) y ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k : ℕ, 0 < α k) ∧ Tendsto α atTop (𝓝 0) ∧
      Tendsto (fun k ↦ δ k ^ (2 : ℝ) / α k) atTop (𝓝 0) ∧
      (∀ k : ℕ, S' (xseq k) (yseq k) + α k • R' (xseq k) = 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (xseq k)) atTop (𝓝 (toWeakSpace ℝ _ xPlus)) ∧
      xPlus ∈ solSet S y ∧ (∀ u ∈ solSet S y, R xPlus ≤ R u + φ u) ∧ R y < R xPlus ∧
      (-R' xPlus) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ frechetNormalCone (solSet S y) xPlus ∧
      (-R' xPlus) ∈ (LinearMap.ker K.toLinearMap).orthogonalBilin
        (topDualPairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).flip := by
  have hx₀_ne : l2x₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : L2Seq ↦ v 0) h0
    simp only [l2x₀, l2e, lp.coeFn_zero, Pi.zero_apply, l2Single_apply, ↓reduceIte] at hval
    norm_num at hval
  have hy_sol : l2y ∈ solSet l2S l2y := by
    rw [mem_solSet_iff]; dsimp [l2S, l2y, l2e]
    rw [l2K_epos one_ne_zero, sub_self, norm_zero]; norm_num
  have hdist_le (n : ℕ) : dist (l2yseq n) l2y ≤ l2δ n := by
    rw [dist_eq_norm]; dsimp [l2yseq]
    rw [add_sub_cancel_left, norm_smul, l2e_norm, mul_one, Real.norm_of_nonneg]
    dsimp [l2δ]; positivity
  have hα_pos (n : ℕ) : 0 < l2α n := by dsimp [l2α]; positivity
  have hα_lim : Tendsto l2α atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδα : Tendsto (fun n ↦ l2δ n ^ (2 : ℝ) / l2α n) atTop (𝓝 0) := by
    have heq (n : ℕ) : l2δ n ^ (2 : ℝ) / l2α n = (1 / ((n : ℝ) + 1)) ^ 3 := by
      rw [Real.rpow_two]; dsimp [l2δ, l2α]; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    simp_rw [heq]; simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
  have hx_weak := ((toWeakSpaceCLM ℝ L2Seq).continuous.tendsto l2xPlus).comp l2_hx_norm_lim
  have hxPlus_sol : l2xPlus ∈ solSet l2S l2y := by
    rw [mem_solSet_iff]; dsimp [l2S, l2xPlus, l2y, l2e]
    rw [map_add, map_smul, l2K_e0, smul_zero, zero_add, l2K_epos one_ne_zero, sub_self, norm_zero]
    norm_num
  have hy_lt : l2R l2y < l2R l2xPlus := by
    have horth : ⟪(1 / 2 : ℝ) • l2e 0, l2e 1⟫_ℝ = 0 := by
      dsimp [l2e]; rw [inner_smul_left, lp.inner_single_left, RCLike.inner_apply, conj_trivial]
      simp
    have hxn : ‖l2xPlus‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + 1 := by
      dsimp [l2xPlus]; rw [norm_add_sq_real, horth, norm_smul, l2e_norm 0, l2e_norm 1]; norm_num
    have hx0 : l2xPlus 0 = 1 / 2 := by
      change ((1 / 2 : ℝ) • l2e 0 + l2e 1) 0 = 1 / 2
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        l2e, l2Single_apply]; norm_num
    have hRy : l2R l2y = 3 / 4 := by
      dsimp [l2R, l2Quartic]; rw [show ‖l2y‖ = 1 from l2e_norm 1,
        show l2y 0 = 0 by simp [l2y, l2e]]; norm_num
    have hRx : l2R l2xPlus = 7 / 8 := by dsimp [l2R, l2Quartic]; rw [hxn, hx0]; norm_num
    linarith
  have hS_pow : (fun x y' : L2Seq ↦ (1 / 2 : ℝ) * ‖l2K x - y'‖ ^ (2 : ℝ)) = l2S := by
    ext x y'; simp [l2S]
  have hS_fderiv (n : ℕ) :
      fderiv ℝ (fun u : L2Seq ↦ (1 / (2 : ℝ)) * ‖l2K u - l2yseq n‖ ^ (2 : ℝ)) (l2xseq n) =
        l2S' (l2xseq n) (l2yseq n) := by
    have h := (l2_hS_diff (l2xseq n) (l2yseq n)).fderiv
    rwa [show (fun u : L2Seq ↦ l2S u (l2yseq n)) =
      (fun u : L2Seq ↦ (1 / (2 : ℝ)) * ‖l2K u - l2yseq n‖ ^ (2 : ℝ)) from
      funext fun u ↦ by dsimp [l2S]; rw [Real.rpow_two]] at h
  have hlem := lemma_convergence l2K
    (fun v : L2Seq ↦ by
      simpa only [Real.rpow_two] using (hasStrictFDerivAt_norm_sq v).differentiableAt)
    (by rw [hS_pow]; exact l2_hcond) l2_hR'_wcont l2_hR'_sub ⟨l2y, by rw [hS_pow]; exact hy_sol⟩
    hdist_le hα_pos hα_lim hδα
    (by rw [show (fun k ↦ ‖fderiv ℝ (fun u : L2Seq ↦ (1 / (2 : ℝ)) * ‖l2K u - l2yseq k‖ ^ (2 : ℝ))
          (l2xseq k) + l2α k • l2R' (l2xseq k)‖ / l2α k) = fun _ ↦ 0 from
        funext fun n ↦ by rw [hS_fderiv n, l2_hcrit_eq n, norm_zero, zero_div]]
        exact tendsto_const_nhds)
    (fun n ↦ by rw [hS_fderiv, l2_hcrit_eq, zero_apply])
  obtain ⟨-, hmin_sol, hker_orth, -⟩ := hlem.2 tendsto_id hx_weak
  have hmono_lim : (0 : EReal) ≤
      liminf (fun k ↦ (l2R' (l2xseq k) (l2xseq k - l2xPlus) : EReal)) atTop := by
    have hc : Continuous l2QuarticDeriv := by
      change Continuous (fun t : ℝ ↦ 2 * (t - 1) * (t + 1 / 2) ^ 2 +
        (t - 1) ^ 2 * (2 * (t + 1 / 2))); fun_prop
    have hR'_lim : Tendsto (fun k ↦ l2R' (l2xseq k)) atTop (𝓝 (l2R' l2xPlus)) :=
      (((InnerProductSpace.toDual ℝ L2Seq).continuous.tendsto l2xPlus).comp
        l2_hx_norm_lim).add ((hc.continuousAt.tendsto.comp
          ((l2π₀.continuous.tendsto l2xPlus).comp l2_hx_norm_lim)).smul
          (tendsto_const_nhds (x := l2π₀)))
    have hpair : Tendsto (fun k ↦ l2R' (l2xseq k) (l2xseq k - l2xPlus)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, map_zero] using
        (isBoundedBilinearMap_apply.continuous.tendsto (l2R' l2xPlus, l2xPlus - l2xPlus)).comp
          (hR'_lim.prodMk_nhds (l2_hx_norm_lim.sub tendsto_const_nhds))
    exact (((continuous_coe_real_ereal.tendsto 0).comp hpair).liminf_eq).ge
  have hnorm_prop := classicalCrit_normality l2_hcond l2_hS_diff l2_hR'_wcont l2_hR'_sub
    ⟨l2y, hy_sol⟩ hdist_le hα_pos hα_lim hδα
    (by simp_rw [l2_hcrit_eq, norm_zero, zero_div]; exact tendsto_const_nhds)
    (fun k ↦ by rw [l2_hcrit_eq, zero_apply]) tendsto_id hx_weak hmono_lim
  exact ⟨l2φ, l2y, l2yseq, l2δ, l2α, l2xseq, l2xPlus, l2x₀, l2_not_finiteDimensional, l2K_e0,
    hx₀_ne, l2_hcond, l2_hR_not_conv, l2_hS_diff, l2_hR_diff, l2_hR'_sub, l2_hS'_wcont,
    l2_hR'_wcont, nonempty_relCritPoints_tikhonovObj l2_hcond zero_lt_one l2y, hy_sol, hdist_le,
    l2_hδ_lim, hα_pos, hα_lim, hδα, l2_hcrit_eq, hx_weak, hxPlus_sol,
    fun u hu ↦ hmin_sol u (by rw [hS_pow]; exact hu), hy_lt, hnorm_prop.1, hnorm_prop.2, hker_orth⟩

end L2Witness

end Papers.arxiv_2207_14480
