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

public import Papers.arxiv_2207_14480.RelativeSubdiff

import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Regularizing Properties of Relative Critical Points (`arxiv-2207.14480`)

Formalization of Section 3 (`main.tex:490`, core relative critical point theory) of
Obmann–Haltmeier, *Convergence analysis of critical point regularization with non-convex
regularizers* (`arXiv:2207.14480`): concrete similarity measures, existence, stability,
convergence, normality, and the convex
approximate-minimizer stopping remark (Remark 3.7).

## Main declarations

* `Papers.arxiv_2207_14480.similarityScaledWeightedNormPow_props`,
  `Papers.arxiv_2207_14480.similarityWeightedNormPow_props`,
  `Papers.arxiv_2207_14480.similarityNormPow_props`,
  `Papers.arxiv_2207_14480.similarityHalfNormSq_props`,
  `Papers.arxiv_2207_14480.criticalPointRegCond_of_scaledNormPow`,
  `Papers.arxiv_2207_14480.hasFDerivAt_mem_relSubdiff_zero_of_convexOn`,
  `Papers.arxiv_2207_14480.mem_solSet_normDiscrepancy_iff`.
* `Papers.arxiv_2207_14480.exists_isMinOn_tikhonovObj`,
  `Papers.arxiv_2207_14480.nonempty_relCritPoints_tikhonovObj`,
  `Papers.arxiv_2207_14480.stability_relCritPoint`.
* `Papers.arxiv_2207_14480.dual_normality_step_bound`,
  `Papers.arxiv_2207_14480.convergence_relCritPoint`,
  `Papers.arxiv_2207_14480.convex_solSet`,
  `Papers.arxiv_2207_14480.CriticalPointRegCond.convex_solSet`,
  `Papers.arxiv_2207_14480.normality_relCritPoint`.
* `Papers.arxiv_2207_14480.isRelCritPoint_of_subopt_le`,
  `Papers.arxiv_2207_14480.isRelCritPoint_of_iter_rate`,
  `Papers.arxiv_2207_14480.convergence_relCritPoint_vanishing_eps`.

## Source correspondence

`main.tex`, Section 3: `main.tex:524`, and Remark 3.7 (`main.tex:646-652`).
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set VariationalAnalysis
open scoped ENNReal InnerProductSpace Topology

/-! ### Concrete similarity measures and convex differentiable helpers -/

section ConcreteSimilarity

/-- Weighted norm-power data-fidelity functionals `S x y = c * ‖L (K x - y)‖ ^ p` (`0 ≤ c`,
`1 ≤ p`) satisfy nonnegativity, joint weak-in-`x` / norm-in-`y` sequential lower semicontinuity,
convexity in `x`, continuity in `y`, and the `(C5)` data-perturbation growth inequality. -/
theorem similarityScaledWeightedNormPow_props
    {X Y W : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (K : X →L[ℝ] Y) (L : Y →L[ℝ] W) {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p) :
    (∀ (x : X) (y : Y), 0 ≤ c * ‖L (K x - y)‖ ^ p) ∧
      (∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃xseq : ℕ → X⦄ ⦃yseq : ℕ → Y⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto yseq atTop (𝓝 y) → ((c * ‖L (K x - y)‖ ^ p : ℝ) : EReal) ≤
          liminf (fun n ↦ ((c * ‖L (K (xseq n) - yseq n)‖ ^ p : ℝ) : EReal)) atTop) ∧
      (∀ y : Y, ConvexOn ℝ Set.univ (fun x : X ↦ c * ‖L (K x - y)‖ ^ p)) ∧
      (∀ x : X, Continuous (fun y : Y ↦ c * ‖L (K x - y)‖ ^ p)) ∧
      (∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y),
        c * ‖L (K z - y)‖ ^ p ≤ C * (c * ‖L (K z - yδ)‖ ^ p + dist y yδ ^ p)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine ⟨fun x y ↦ mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) p), ?_, ?_, ?_, ?_⟩
  · intro x y xseq yseq hx hy
    have hweak : Tendsto (fun n ↦ toWeakSpace ℝ W (L (K (xseq n) - yseq n))) atTop
        (𝓝 (toWeakSpace ℝ W (L (K x - y)))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx (f.comp (L.comp K))
      have h2 := ((f.comp L).continuous.tendsto y).comp hy
      have heq (n : ℕ) : f (L (K (xseq n) - yseq n)) =
          (f.comp (L.comp K)) (xseq n) - (f.comp L) (yseq n) := by simp [map_sub]
      simp_rw [heq]; simpa [map_sub] using h1.sub h2
    simpa only [EReal.coe_mul] using TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      ((TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := W) hp).const_mul hc) hweak
  · refine fun y ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hK : K (a • x₁ + b • x₂) - y = a • (K x₁ - y) + b • (K x₂ - y) := by
      calc K (a • x₁ + b • x₂) - y = a • K x₁ + b • K x₂ - (a + b) • y := by
            rw [map_add, map_smul, map_smul, hab, one_smul]
        _ = a • (K x₁ - y) + b • (K x₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hnorm : ‖L (K (a • x₁ + b • x₂) - y)‖ ≤ a * ‖L (K x₁ - y)‖ + b * ‖L (K x₂ - y)‖ := by
      rw [hK, map_add, map_smul, map_smul]
      exact (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hrpow := (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0).trans
      ((convexOn_rpow hp).2 (norm_nonneg _) (norm_nonneg _) ha hb hab)
    have hmul := mul_le_mul_of_nonneg_left hrpow hc
    dsimp only at hmul ⊢; simp only [smul_eq_mul] at hmul ⊢; linarith
  · exact fun x ↦ continuous_const.mul ((continuous_norm.comp
      (L.continuous.comp (continuous_const.sub continuous_id))).rpow_const fun _ ↦ Or.inr hp0)
  · let m : ℝ := max ‖L‖ 1
    have hm1 : 1 ≤ m := le_max_right _ _; have hm0 : 0 ≤ m := zero_le_one.trans hm1
    refine ⟨2 ^ p * m ^ p * max c 1, by positivity, fun z y yδ ↦ ?_⟩
    have hnorm : ‖L (K z - y)‖ ≤ ‖L (K z - yδ)‖ + m * dist y yδ := by
      have hsplit : L (K z - y) = L (K z - yδ) + L (yδ - y) := by rw [← map_add, sub_add_sub_cancel]
      have hL : ‖L (yδ - y)‖ ≤ m * dist y yδ := by
        rw [dist_comm, dist_eq_norm]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      exact (hsplit ▸ norm_add_le _ _).trans (add_le_add le_rfl hL)
    have hmax : ‖L (K z - y)‖ ≤ 2 * max ‖L (K z - yδ)‖ (m * dist y yδ) := by
      linarith [le_max_left ‖L (K z - yδ)‖ (m * dist y yδ),
        le_max_right ‖L (K z - yδ)‖ (m * dist y yδ)]
    have hpow : ‖L (K z - y)‖ ^ p ≤ 2 ^ p * (‖L (K z - yδ)‖ ^ p + m ^ p * dist y yδ ^ p) := by
      calc ‖L (K z - y)‖ ^ p ≤ (2 * max ‖L (K z - yδ)‖ (m * dist y yδ)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hmax hp0
        _ = 2 ^ p * (max ‖L (K z - yδ)‖ (m * dist y yδ)) ^ p :=
            Real.mul_rpow (by norm_num) (le_trans (norm_nonneg _) (le_max_left _ _))
        _ ≤ 2 ^ p * (‖L (K z - yδ)‖ ^ p + (m * dist y yδ) ^ p) := by
            gcongr; rcases le_total ‖L (K z - yδ)‖ (m * dist y yδ) with hle | hle
            · rw [max_eq_right hle]
              exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg (L (K z - yδ))) p)
            · rw [max_eq_left hle]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hm0 dist_nonneg) p)
        _ = 2 ^ p * (‖L (K z - yδ)‖ ^ p + m ^ p * dist y yδ ^ p) := by
            rw [Real.mul_rpow hm0 dist_nonneg]
    have hterm1 := le_mul_of_one_le_left
      (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg (L (K z - yδ))) p))
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hm1 hp0) (le_max_right c 1))
    have hterm2 : c * (m ^ p * dist y yδ ^ p) ≤ m ^ p * max c 1 * dist y yδ ^ p := by
      calc c * (m ^ p * dist y yδ ^ p) ≤ max c 1 * (m ^ p * dist y yδ ^ p) :=
            mul_le_mul_of_nonneg_right (le_max_left c 1)
              (mul_nonneg (Real.rpow_nonneg hm0 p) (Real.rpow_nonneg dist_nonneg p))
        _ = m ^ p * max c 1 * dist y yδ ^ p := by ring
    have hmul := mul_le_mul_of_nonneg_left hpow hc
    nlinarith [show (0 : ℝ) ≤ 2 ^ p by positivity]

/-- Unweighted reweighted norm-power data-fidelity functionals `S x y = ‖L (K x - y)‖ ^ p`
(`1 ≤ p`) satisfy all similarity hypotheses of `CriticalPointRegCond`. -/
theorem similarityWeightedNormPow_props
    {X Y W : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (K : X →L[ℝ] Y) (L : Y →L[ℝ] W) {p : ℝ} (hp : 1 ≤ p) :
    (∀ (x : X) (y : Y), 0 ≤ ‖L (K x - y)‖ ^ p) ∧
      (∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃xseq : ℕ → X⦄ ⦃yseq : ℕ → Y⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto yseq atTop (𝓝 y) → ((‖L (K x - y)‖ ^ p : ℝ) : EReal) ≤
          liminf (fun n ↦ ((‖L (K (xseq n) - yseq n)‖ ^ p : ℝ) : EReal)) atTop) ∧
      (∀ y : Y, ConvexOn ℝ Set.univ (fun x : X ↦ ‖L (K x - y)‖ ^ p)) ∧
      (∀ x : X, Continuous (fun y : Y ↦ ‖L (K x - y)‖ ^ p)) ∧
      (∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y),
        ‖L (K z - y)‖ ^ p ≤ C * (‖L (K z - yδ)‖ ^ p + dist y yδ ^ p)) := by
  simpa only [one_mul] using similarityScaledWeightedNormPow_props K L zero_le_one hp

/-- Standard norm-power data-fidelity functionals `S x y = ‖K x - y‖ ^ p` (`1 ≤ p`) satisfy all
similarity hypotheses of `CriticalPointRegCond`. -/
theorem similarityNormPow_props
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (K : X →L[ℝ] Y) {p : ℝ} (hp : 1 ≤ p) :
    (∀ (x : X) (y : Y), 0 ≤ ‖K x - y‖ ^ p) ∧
      (∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃xseq : ℕ → X⦄ ⦃yseq : ℕ → Y⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto yseq atTop (𝓝 y) → ((‖K x - y‖ ^ p : ℝ) : EReal) ≤
          liminf (fun n ↦ ((‖K (xseq n) - yseq n‖ ^ p : ℝ) : EReal)) atTop) ∧
      (∀ y : Y, ConvexOn ℝ Set.univ (fun x : X ↦ ‖K x - y‖ ^ p)) ∧
      (∀ x : X, Continuous (fun y : Y ↦ ‖K x - y‖ ^ p)) ∧
      (∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y),
        ‖K z - y‖ ^ p ≤ C * (‖K z - yδ‖ ^ p + dist y yδ ^ p)) := by
  simpa only [ContinuousLinearMap.id_apply] using
    similarityWeightedNormPow_props K (ContinuousLinearMap.id ℝ Y) hp

/-- Quadratic norm data-fidelity functionals `S x y = (1 / 2) * ‖K x - y‖ ^ 2` satisfy all
similarity hypotheses of `CriticalPointRegCond` with exponent `p = 2`. -/
theorem similarityHalfNormSq_props
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (K : X →L[ℝ] Y) :
    (∀ (x : X) (y : Y), 0 ≤ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2) ∧
      (∀ ⦃x : X⦄ ⦃y : Y⦄ ⦃xseq : ℕ → X⦄ ⦃yseq : ℕ → Y⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (xseq n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto yseq atTop (𝓝 y) → (((1 / 2 : ℝ) * ‖K x - y‖ ^ 2 : ℝ) : EReal) ≤
          liminf (fun n ↦ (((1 / 2 : ℝ) * ‖K (xseq n) - yseq n‖ ^ 2 : ℝ) : EReal)) atTop) ∧
      (∀ y : Y, ConvexOn ℝ Set.univ (fun x : X ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2)) ∧
      (∀ x : X, Continuous (fun y : Y ↦ (1 / 2 : ℝ) * ‖K x - y‖ ^ 2)) ∧
      (∃ C > (0 : ℝ), ∀ (z : X) (y yδ : Y), (1 / 2 : ℝ) * ‖K z - y‖ ^ 2 ≤
        C * ((1 / 2 : ℝ) * ‖K z - yδ‖ ^ 2 + dist y yδ ^ (2 : ℝ))) := by
  have h := similarityScaledWeightedNormPow_props K (ContinuousLinearMap.id ℝ Y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) ≤ 2)
  simpa only [ContinuousLinearMap.coe_id', id_eq, Real.rpow_two] using h

/-- Constructor for `CriticalPointRegCond` when `S x y = c * ‖L (K x - y)‖ ^ p` (`0 ≤ c`,
`1 ≤ p`). -/
theorem criticalPointRegCond_of_scaledNormPow
    {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (K : X →L[ℝ] Y) (L : Y →L[ℝ] W) {R φ : X → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hR_nonneg : ∀ x : X, 0 ≤ R x) (hφ_nonneg : ∀ x : X, 0 ≤ φ x)
    (hR_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (R x : EReal)))
    (hR_sub : IsRelSubdiff R φ) (hcoerc : ∀ α : ℝ, 0 < α → ∀ yδ : Y,
      TauCeti.IsNormCoercive (fun x ↦ ((c * ‖L (K x - yδ)‖ ^ p + α * R x : ℝ) : EReal))) :
    CriticalPointRegCond X Y (fun x y ↦ c * ‖L (K x - y)‖ ^ p) R φ p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := similarityScaledWeightedNormPow_props K L hc hp
  exact CriticalPointRegCond.intro hrefl hR_nonneg hφ_nonneg h1 hR_wlsc hR_sub h2 h3 h4 hp h5 hcoerc

/-- Every Fréchet derivative of a globally convex function `f : X → ℝ` lies in `relSubdiff f 0`. -/
theorem hasFDerivAt_mem_relSubdiff_zero_of_convexOn {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {f' : StrongDual ℝ X} {x : X}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_deriv : HasFDerivAt f f' x) :
    f' ∈ relSubdiff f 0 x := by
  rw [mem_relSubdiff_iff]; intro u; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [Pi.zero_apply, add_zero]; let ε' : ℝ := ε / (‖u - x‖ + 1)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf_deriv.isLittleO.bound (div_pos hε (by positivity : (0 : ℝ) < ‖u - x‖ + 1)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hδ (by positivity : (0 : ℝ) < ‖u - x‖ + 1))
  let t : ℝ := 1 / ((n : ℝ) + 2); have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have ht_lt : t * ‖u - x‖ < δ :=
    (mul_lt_mul' (one_div_lt_one_div_of_lt (by positivity) (by linarith)).le (lt_add_one _)
      (norm_nonneg _) (by positivity)).trans ((lt_div_iff₀ (by positivity)).mp hn)
  have hbound := hball (show dist (x + t • (u - x)) x < δ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]; exact ht_lt)
  rw [add_sub_cancel_left, f'.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le,
    Real.norm_eq_abs] at hbound
  have hconv := hf_conv.2 (Set.mem_univ x) (Set.mem_univ u) (sub_nonneg.mpr ht_le1) ht_pos.le
    (by ring)
  rw [show (1 - t) • x + t • u = x + t • (u - x) by rw [sub_smul, one_smul, smul_sub]; abel]
    at hconv
  simp only [smul_eq_mul] at hconv
  have hε_bound : ε' * (t * ‖u - x‖) ≤ t * ε := by
    rw [show ε' * (t * ‖u - x‖) = t * (ε * (‖u - x‖ / (‖u - x‖ + 1))) by dsimp [ε']; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by linarith) (by positivity))) ht_pos.le
  have hlo := (neg_le_abs _).trans hbound
  exact le_of_mul_le_mul_left (show t * (f x + f' (u - x)) ≤ t * (f u + ε) by
    nlinarith [abs_nonneg (f (x + t • (u - x)) - f x - t * f' (u - x))]) ht_pos

/-- Membership characterization for `solSet` of `(1 / p) * ‖K x - y‖ ^ p` when `0 < p`. -/
theorem mem_solSet_normDiscrepancy_iff
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : X →L[ℝ] Y} {p : ℝ} (hp : 0 < p) {y : Y} {x : X} :
    x ∈ solSet (fun u y' ↦ (1 / p) * ‖K u - y'‖ ^ p) y ↔ K x = y := by
  rw [mem_solSet_iff, mul_eq_zero]
  simp only [one_div, inv_eq_zero, hp.ne', false_or, Real.rpow_eq_zero_iff_of_nonneg
    (norm_nonneg _), norm_eq_zero, sub_eq_zero, ne_eq, not_false_eq_true, and_true]

end ConcreteSimilarity

/-! ### Existence and stability -/

section ExistenceAndStability

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y]
  {S : X → Y → ℝ} {R φ : X → ℝ} {p : ℝ}

/-- **Existence (Theorem 3.2, `main.tex:530-532`, minimizer form).** Under `CriticalPointRegCond`,
for every `α > 0` and `yδ : Y`, `tikhonovObj S R α yδ` attains a global minimizer on `X`. -/
theorem exists_isMinOn_tikhonovObj
    (hcond : CriticalPointRegCond X Y S R φ p) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    ∃ x₀ : X, IsMinOn (tikhonovObj S R α yδ) Set.univ x₀ := by
  have hwlsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun x ↦ ((tikhonovObj S R α yδ x : ℝ) : EReal)) := by
    simpa only [tikhonovObj_apply, EReal.coe_add, EReal.coe_mul] using
      (hcond.sim_weakSeqLsc_fst yδ).add (hcond.reg_weakSeqLsc.const_mul hα.le)
  have hcoerc : TauCeti.IsNormCoerciveOn
      (fun x ↦ ((tikhonovObj S R α yδ x : ℝ) : EReal)) Set.univ := by
    simpa only [tikhonovObj_apply] using (hcond.coercive hα yδ).isNormCoerciveOn Set.univ
  obtain ⟨x₀, -, hmin, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hcond.reflexive Set.univ_nonempty TauCeti.isWeakSeqClosed_univ
    (hwlsc.isWeakSeqLowerSemicontinuousOn Set.univ) (Or.inr hcoerc)
  exact ⟨x₀, isMinOn_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin x hx)⟩

/-- **Existence.** Under `CriticalPointRegCond`, for every `α > 0` and
`yδ : Y`, `relCritPoints (tikhonovObj S R α yδ) (fun u ↦ α * φ u)` is nonempty. -/
theorem nonempty_relCritPoints_tikhonovObj
    (hcond : CriticalPointRegCond X Y S R φ p) {α : ℝ} (hα : 0 < α) (yδ : Y) :
    (relCritPoints (tikhonovObj S R α yδ) (fun u ↦ α * φ u)).Nonempty := by
  obtain ⟨x₀, hmin⟩ := exists_isMinOn_tikhonovObj hcond hα yδ
  exact ⟨x₀, mem_relCritPoints_iff.mpr
    (isRelCritPoint_of_isMinOn (fun u ↦ mul_nonneg hα.le (hcond.bound_nonneg u)) hmin)⟩

private lemma isBounded_range_of_stability
    (hcond : CriticalPointRegCond X Y S R φ p) {yδ : Y} {α : ℝ} (hα : 0 < α)
    {yseq : ℕ → Y} {xseq : ℕ → X} {zseq : ℕ → StrongDual ℝ X}
    (hy : Tendsto yseq atTop (𝓝 yδ)) (hz_mem : ∀ k : ℕ,
      zseq k ∈ relSubdiff (fun x ↦ S x (yseq k) + α * R x) (fun u ↦ α * φ u) (xseq k))
    (hz_nonpos : ∀ k : ℕ, zseq k (xseq k) ≤ 0) : Bornology.IsBounded (Set.range xseq) := by
  obtain ⟨C, _, hC⟩ := hcond.sim_growth
  have hp0 : 0 ≤ p := zero_le_one.trans hcond.one_le_p
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ (((hcond.sim_continuous_snd 0).tendsto yδ).comp hy))
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _
    ((tendsto_iff_dist_tendsto_zero.mp hy).rpow_const (Or.inr hp0)))
  refine (TauCeti.isNormCoercive_iff.mp (hcond.coercive hα yδ)
    (max C 1 * (M₁ + α * R 0 + α * φ 0) + C * M₂)).subset ?_
  rintro _ ⟨k, rfl⟩; rw [Set.mem_ofPred_eq, EReal.coe_le_coe_iff]
  have hsub0 := mem_relSubdiff_iff.mp (hz_mem k) 0; rw [zero_sub, map_neg] at hsub0
  have hle_k : S (xseq k) (yseq k) + α * R (xseq k) ≤ S 0 (yseq k) + α * R 0 + α * φ 0 := by
    linarith [hz_nonpos k]
  have hS0_le : S 0 (yseq k) ≤ M₁ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₁ _ (Set.mem_range_self k))
  have hdist_le : dist (yseq k) yδ ^ p ≤ M₂ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₂ _ (Set.mem_range_self k))
  have hC_sk := hC (xseq k) yδ (yseq k); rw [dist_comm] at hC_sk
  have h1 : S (xseq k) yδ + α * R (xseq k) ≤
      max C 1 * (S (xseq k) (yseq k) + α * R (xseq k)) + C * dist (yseq k) yδ ^ p := by
    nlinarith [le_max_left C 1, le_max_right C 1, hcond.sim_nonneg (xseq k) (yseq k),
      mul_nonneg hα.le (hcond.reg_nonneg (xseq k))]
  have hC_max_nn : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right C 1); nlinarith

/-- **Stability.** Under `CriticalPointRegCond`, if `yseq → yδ` and
`(xseq k)` are inexact `α φ`-critical points with residuals `zseq k` satisfying `‖zseq k‖ → 0`
and `zseq k (xseq k) ≤ 0`, then `(xseq)` has a weakly convergent subsequence, and every weak
subsequential limit `xPlus` is an `α φ`-critical point of `tikhonovObj S R α yδ`. -/
theorem stability_relCritPoint
    (hcond : CriticalPointRegCond X Y S R φ p) {yδ : Y} {α : ℝ} (hα : 0 < α)
    {yseq : ℕ → Y} {xseq : ℕ → X} {zseq : ℕ → StrongDual ℝ X}
    (hy : Tendsto yseq atTop (𝓝 yδ)) (hz_mem : ∀ k : ℕ,
      zseq k ∈ relSubdiff (fun x ↦ S x (yseq k) + α * R x) (fun u ↦ α * φ u) (xseq k))
    (hz_norm : Tendsto (fun k ↦ ‖zseq k‖) atTop (𝓝 0))
    (hz_nonpos : ∀ k : ℕ, zseq k (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      IsRelCritPoint (tikhonovObj S R α yδ) (fun u ↦ α * φ u) xPlus) := by
  have hbdd := isBounded_range_of_stability hcond hα hy hz_mem hz_nonpos
  refine ⟨TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hcond.reflexive hbdd)
      (fun n ↦ Set.mem_range_self n),
    fun σ xPlus hσ hxPlus ↦ ?_⟩
  rw [isRelCritPoint_iff]; intro u
  have hy_sub : Tendsto (fun k ↦ yseq (σ k)) atTop (𝓝 yδ) := hy.comp hσ
  have hR_lsc : ((α * R xPlus : ℝ) : EReal) ≤
      liminf (fun k ↦ ((α * R (xseq (σ k)) : ℝ) : EReal)) atTop := by
    simpa only [EReal.coe_mul] using
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp (hcond.reg_weakSeqLsc.const_mul hα.le) hxPlus
  have hleft : ((tikhonovObj S R α yδ xPlus : ℝ) : EReal) ≤
      liminf (fun k ↦ ((S (xseq (σ k)) (yseq (σ k)) + α * R (xseq (σ k)) : ℝ) : EReal))
        atTop := by
    rw [tikhonovObj_apply, EReal.coe_add]; simp_rw [EReal.coe_add]
    exact (add_le_add (hcond.sim_weakSeqLsc hxPlus hy_sub) hR_lsc).trans EReal.le_liminf_add
  have hstep (k : ℕ) : ((S (xseq (σ k)) (yseq (σ k)) + α * R (xseq (σ k)) : ℝ) : EReal) ≤
      ((S u (yseq (σ k)) + α * R u + α * φ u + ‖zseq (σ k)‖ * ‖u‖ : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hsub := mem_relSubdiff_iff.mp (hz_mem (σ k)) u; rw [map_sub] at hsub
    have hzu : -zseq (σ k) u ≤ ‖zseq (σ k)‖ * ‖u‖ :=
      (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using (zseq (σ k)).le_opNorm u)
    linarith [hz_nonpos (σ k)]
  have hright_lim : Tendsto
      (fun k ↦ ((S u (yseq (σ k)) + α * R u + α * φ u + ‖zseq (σ k)‖ * ‖u‖ : ℝ) : EReal))
      atTop (𝓝 ((tikhonovObj S R α yδ u + α * φ u : ℝ) : EReal)) := by
    have hSu := ((hcond.sim_continuous_snd u).tendsto yδ).comp hy_sub
    have hz_u : Tendsto (fun k ↦ ‖zseq (σ k)‖ * ‖u‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using (hz_norm.comp hσ).mul tendsto_const_nhds
    exact (continuous_coe_real_ereal.tendsto _).comp (by
      simpa only [Function.comp_def, tikhonovObj_apply, add_zero, add_assoc] using
        ((hSu.add tendsto_const_nhds).add tendsto_const_nhds).add hz_u)
  exact EReal.coe_le_coe_iff.mp
    ((hleft.trans (liminf_le_liminf (Eventually.of_forall hstep))).trans_eq hright_lim.liminf_eq)

end ExistenceAndStability

/-! ### Convergence and normality -/

section ConvergenceAndNormality

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y]
  {S : X → Y → ℝ} {R φ : X → ℝ} {p : ℝ}

/-- Single-step dual inequality used in normality proofs: for `z = s + αk • r` with
`s ∈ relSubdiff (S · yk) 0 x`, `z x ≤ 0`, `dist yk y ≤ δk`, and `u ∈ solSet S y`,
`(-r) (u - x) ≤ C * (δk ^ p / αk) + (‖z‖ / αk) * ‖u‖`. -/
theorem dual_normality_step_bound (hcond : CriticalPointRegCond X Y S R φ p)
    {y yk : Y} {δk αk C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ (z : X) (y₁ y₂ : Y), S z y₁ ≤ C * (S z y₂ + dist y₁ y₂ ^ p))
    (hy : dist yk y ≤ δk) (hα : 0 < αk) {x u : X} (hu : u ∈ solSet S y)
    {s r z : StrongDual ℝ X} (hz_eq : z = s + αk • r)
    (hs : s ∈ relSubdiff (fun v ↦ S v yk) 0 x) (hz0 : z x ≤ 0) :
    (-r) (u - x) ≤ C * (δk ^ p / αk) + (‖z‖ / αk) * ‖u‖ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hcond.one_le_p
  have hsu := mem_relSubdiff_iff.mp hs u; rw [Pi.zero_apply, add_zero] at hsu
  have hSu : S u yk ≤ C * δk ^ p := by
    have h1 := hC u yk y; rw [mem_solSet_iff.mp hu, zero_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hy hp_pos.le)
      hC_pos.le)
  have hs_u : s (u - x) ≤ C * δk ^ p := by have := hcond.sim_nonneg x yk; linarith
  have hzu : -z (u - x) ≤ ‖z‖ * ‖u‖ := by
    rw [map_sub]; have h1 : -z u ≤ ‖z‖ * ‖u‖ :=
      (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using z.le_opNorm u); linarith
  have hsplit := congrArg (fun f : StrongDual ℝ X ↦ f (u - x)) hz_eq
  simp only [add_apply, smul_apply, smul_eq_mul] at hsplit
  have hmul : αk * ((-r) (u - x)) ≤ αk * (C * (δk ^ p / αk) + (‖z‖ / αk) * ‖u‖) := by
    have hne : αk ≠ 0 := hα.ne'
    calc αk * ((-r) (u - x)) = s (u - x) - z (u - x) := by change αk * (-r (u - x)) = _; linarith
      _ ≤ C * δk ^ p + ‖z‖ * ‖u‖ := add_le_add hs_u hzu
      _ = αk * (C * (δk ^ p / αk) + (‖z‖ / αk) * ‖u‖) := by field_simp
  exact le_of_mul_le_mul_left hmul hα

private lemma convergence_aux_general (hcond : CriticalPointRegCond X Y S R φ p)
    {y : Y} (hsol : (solSet S y).Nonempty) {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X}
    {zseq : ℕ → StrongDual ℝ X} {ψ : ℕ → X → ℝ} {ψ₀ : X → ℝ}
    (hy : ∀ k, dist (yseq k) y ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hψ_lim : ∀ u ∈ solSet S y, Tendsto (fun k ↦ ψ k u) atTop (𝓝 (ψ₀ u)))
    (hz_mem : ∀ k, zseq k ∈ relSubdiff (fun x ↦ S x (yseq k) + α k * R x)
      (fun u ↦ α k * ψ k u) (xseq k))
    (hz_norm : Tendsto (fun k ↦ ‖zseq k‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, zseq k (xseq k) ≤ 0) :
    Bornology.IsBounded (Set.range xseq) ∧ Tendsto (fun k ↦ S (xseq k) (yseq k)) atTop (𝓝 0) ∧
      ∃ C > (0 : ℝ), ∀ u ∈ solSet S y, ∀ k : ℕ,
        R (xseq k) ≤ C * (δ k ^ p / α k) + (R u + ψ k u) + (‖zseq k‖ / α k) * ‖u‖ := by
  obtain ⟨C, hC_pos, hC⟩ := hcond.sim_growth
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hcond.one_le_p
  have hpoint (u : X) (hu : u ∈ solSet S y) (k : ℕ) :
      S (xseq k) (yseq k) + α k * R (xseq k) ≤
        C * δ k ^ p + α k * (R u + ψ k u) + ‖zseq k‖ * ‖u‖ := by
    have hsub := mem_relSubdiff_iff.mp (hz_mem k) u; rw [map_sub] at hsub
    have hzu : -zseq k u ≤ ‖zseq k‖ * ‖u‖ :=
      (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using (zseq k).le_opNorm u)
    have hSu : S u (yseq k) ≤ C * δ k ^ p := by
      have h1 := hC u (yseq k) y; rw [mem_solSet_iff.mp hu, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hy k) hp_pos.le) hC_pos.le)
    linarith [hz_nonpos k]
  have hR_bound (u : X) (hu : u ∈ solSet S y) (k : ℕ) :
      R (xseq k) ≤ C * (δ k ^ p / α k) + (R u + ψ k u) + (‖zseq k‖ / α k) * ‖u‖ := by
    have h1 := hpoint u hu k; have hS_nn := hcond.sim_nonneg (xseq k) (yseq k)
    have hne : α k ≠ 0 := (hα_pos k).ne'
    exact le_of_mul_le_mul_left (show α k * R (xseq k) ≤
      α k * (C * (δ k ^ p / α k) + (R u + ψ k u) + (‖zseq k‖ / α k) * ‖u‖) by
      calc α k * R (xseq k) ≤ S (xseq k) (yseq k) + α k * R (xseq k) := le_add_of_nonneg_left hS_nn
        _ ≤ C * δ k ^ p + α k * (R u + ψ k u) + ‖zseq k‖ * ‖u‖ := h1
        _ = α k * (C * (δ k ^ p / α k) + (R u + ψ k u) + (‖zseq k‖ / α k) * ‖u‖) := by field_simp)
      (hα_pos k)
  obtain ⟨u₀, hu₀⟩ := hsol
  have hz_zero : Tendsto (fun k ↦ ‖zseq k‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hα_lim.mul hz_norm).congr fun k ↦ mul_div_cancel₀ _
      (hα_pos k).ne'
  have hδ_pow_zero : Tendsto (fun k ↦ δ k ^ p) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp_pos.ne'] using hδ.rpow_const (Or.inr hp_pos.le)
  have hS_lim : Tendsto (fun k ↦ S (xseq k) (yseq k)) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k ↦ C * δ k ^ p + α k * (R u₀ + ψ k u₀) + ‖zseq k‖ * ‖u₀‖)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hδ_pow_zero).add
        (hα_lim.mul (tendsto_const_nhds.add (hψ_lim u₀ hu₀)))).add (hz_zero.mul tendsto_const_nhds)
    refine squeeze_zero (fun k ↦ hcond.sim_nonneg (xseq k) (yseq k)) (fun k ↦ ?_) hrhs
    linarith [hpoint u₀ hu₀ k, mul_nonneg (hα_pos k).le (hcond.reg_nonneg (xseq k))]
  obtain ⟨MR, hMR⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (show
      Tendsto (fun k ↦ C * (δ k ^ p / α k) + (R u₀ + ψ k u₀) + (‖zseq k‖ / α k) * ‖u₀‖)
        atTop (𝓝 (R u₀ + ψ₀ u₀)) from by
      simpa using ((tendsto_const_nhds.mul hδα).add
        (tendsto_const_nhds.add (hψ_lim u₀ hu₀))).add (hz_norm.mul tendsto_const_nhds)))
  obtain ⟨MS, hMS⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (show
      Tendsto (fun k ↦ C * (S (xseq k) (yseq k) + δ k ^ p)) atTop (𝓝 0) from by
      simpa using tendsto_const_nhds.mul (hS_lim.add hδ_pow_zero)))
  refine ⟨(TauCeti.isNormCoercive_iff.mp (hcond.coercive (hα_pos 0) y)
      (MS + α 0 * MR)).subset ?_, hS_lim, ⟨C, hC_pos, hR_bound⟩⟩
  rintro _ ⟨k, rfl⟩; rw [Set.mem_ofPred_eq, EReal.coe_le_coe_iff]
  have h2 : dist y (yseq k) ^ p ≤ δ k ^ p := by
    rw [dist_comm]; exact Real.rpow_le_rpow dist_nonneg (hy k) hp_pos.le
  have hS_le : S (xseq k) y ≤ MS := (hC (xseq k) y (yseq k)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hC_pos.le).trans
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMS _ (Set.mem_range_self k))))
  have hR_le : R (xseq k) ≤ MR := (hR_bound u₀ hu₀ k).trans
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMR _ (Set.mem_range_self k)))
  nlinarith [hα_pos 0]

private lemma convergence_relCritPoint_general (hcond : CriticalPointRegCond X Y S R φ p)
    {y : Y} (hsol : (solSet S y).Nonempty) {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X}
    {zseq : ℕ → StrongDual ℝ X} {ψ : ℕ → X → ℝ} {ψ₀ : X → ℝ}
    (hy : ∀ k, dist (yseq k) y ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hψ_lim : ∀ u ∈ solSet S y, Tendsto (fun k ↦ ψ k u) atTop (𝓝 (ψ₀ u)))
    (hz_mem : ∀ k, zseq k ∈ relSubdiff (fun x ↦ S x (yseq k) + α k * R x)
      (fun u ↦ α k * ψ k u) (xseq k))
    (hz_norm : Tendsto (fun k ↦ ‖zseq k‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, zseq k (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      xPlus ∈ solSet S y ∧ ∀ u ∈ solSet S y, R xPlus ≤ R u + ψ₀ u) ∧
    (∀ x₀ ∈ solSet S y, (∀ u ∈ solSet S y, u = x₀) →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq k)) atTop (𝓝 (toWeakSpace ℝ X x₀))) := by
  obtain ⟨hbdd, hS_lim, C, _, hR_bound⟩ :=
    convergence_aux_general hcond hsol hy hδ hα_pos hα_lim hδα hψ_lim hz_mem hz_norm hz_nonpos
  have hsub_conv : ∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      xPlus ∈ solSet S y ∧ ∀ u ∈ solSet S y, R xPlus ≤ R u + ψ₀ u := fun σ xPlus hσ hxPlus ↦ by
    have hS_le0 : S xPlus y ≤ 0 := EReal.coe_le_coe_iff.mp ((hcond.sim_weakSeqLsc hxPlus
      (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ hy (σ k)) (hδ.comp hσ)))).trans_eq
      ((continuous_coe_real_ereal.tendsto 0).comp (hS_lim.comp hσ)).liminf_eq)
    refine ⟨mem_solSet_iff.mpr (le_antisymm hS_le0 (hcond.sim_nonneg xPlus y)), fun u hu ↦ ?_⟩
    have hright : Tendsto (fun k ↦ ((C * (δ (σ k) ^ p / α (σ k)) + (R u + ψ (σ k) u) +
          (‖zseq (σ k)‖ / α (σ k)) * ‖u‖ : ℝ) : EReal)) atTop (𝓝 ((R u + ψ₀ u : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (by
        simpa using ((tendsto_const_nhds.mul (hδα.comp hσ)).add
          (tendsto_const_nhds.add ((hψ_lim u hu).comp hσ))).add
          ((hz_norm.comp hσ).mul tendsto_const_nhds))
    exact EReal.coe_le_coe_iff.mp
      (((TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hcond.reg_weakSeqLsc hxPlus).trans
        (liminf_le_liminf (Eventually.of_forall fun k ↦
          EReal.coe_le_coe_iff.mpr (hR_bound u hu (σ k))))).trans_eq hright.liminf_eq)
  refine ⟨TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hcond.reflexive hbdd)
      (fun n ↦ Set.mem_range_self n),
    hsub_conv, fun x₀ _ huniq ↦ tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
  obtain ⟨xPlus, τ, hτ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hcond.reflexive
      (hbdd.subset (Set.range_comp_subset_range ν xseq))) (fun k ↦ Set.mem_range_self k)
  rw [huniq xPlus (hsub_conv (hν.comp hτ.tendsto_atTop) hlim).1] at hlim; exact ⟨τ, hlim⟩

/-- **Convergence.** Subsequential weak convergence to `solSet S y`
with `R xPlus ≤ R u + φ u`, and full weak convergence under solution uniqueness. -/
theorem convergence_relCritPoint (hcond : CriticalPointRegCond X Y S R φ p)
    {y : Y} (hsol : (solSet S y).Nonempty) {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X}
    {zseq : ℕ → StrongDual ℝ X} (hy : ∀ k, dist (yseq k) y ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_mem : ∀ k, zseq k ∈ relSubdiff (fun x ↦ S x (yseq k) + α k * R x)
      (fun u ↦ α k * φ u) (xseq k))
    (hz_norm : Tendsto (fun k ↦ ‖zseq k‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, zseq k (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      xPlus ∈ solSet S y ∧ ∀ u ∈ solSet S y, R xPlus ≤ R u + φ u) ∧
    (∀ x₀ ∈ solSet S y, (∀ u ∈ solSet S y, u = x₀) →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq k)) atTop (𝓝 (toWeakSpace ℝ X x₀))) :=
  convergence_relCritPoint_general hcond hsol hy hδ hα_pos hα_lim hδα
    (fun _ _ ↦ tendsto_const_nhds) hz_mem hz_norm hz_nonpos

/-- `solSet S y` is convex whenever `S · y` is nonnegative and convex on `Set.univ`. -/
theorem convex_solSet {X' Y' : Type*} [AddCommMonoid X'] [Module ℝ X']
    {S' : X' → Y' → ℝ} {y : Y'} (hS_nonneg : ∀ x : X', 0 ≤ S' x y)
    (hS_conv : ConvexOn ℝ Set.univ (fun x ↦ S' x y)) : Convex ℝ (solSet S' y) := by
  intro x hx z hz a b ha hb hab; rw [mem_solSet_iff] at hx hz ⊢
  have h1 := hS_conv.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
  dsimp only at h1; simp only [smul_eq_mul, hx, hz, mul_zero, add_zero] at h1
  exact le_antisymm h1 (hS_nonneg _)

/-- Under `CriticalPointRegCond`, `solSet S y` is convex for every `y`. -/
theorem CriticalPointRegCond.convex_solSet
    (hcond : CriticalPointRegCond X Y S R φ p) (y : Y) : Convex ℝ (solSet S y) :=
  Papers.arxiv_2207_14480.convex_solSet (fun x ↦ hcond.sim_nonneg x y) (hcond.sim_convex y)

/-- **Normality.** For any norm cluster point `r` of `rSeq`,
`r ∈ relSubdiff R φ xPlus`, `(-r) ∈ convexNormalCone (solSet S y) xPlus`, and
`(-r) ∈ frechetNormalCone (solSet S y) xPlus`. -/
theorem normality_relCritPoint (hcond : CriticalPointRegCond X Y S R φ p)
    {y : Y} (hsol : (solSet S y).Nonempty) {yseq : ℕ → Y} {δ α : ℕ → ℝ} {xseq : ℕ → X}
    {zseq : ℕ → StrongDual ℝ X} (hy : ∀ k, dist (yseq k) y ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0))
    (hz_mem : ∀ k, zseq k ∈ relSubdiff (fun x ↦ S x (yseq k) + α k * R x)
      (fun u ↦ α k * φ u) (xseq k))
    (hz_norm : Tendsto (fun k ↦ ‖zseq k‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, zseq k (xseq k) ≤ 0) {σ : ℕ → ℕ} {xPlus : X} (hσ : Tendsto σ atTop atTop)
    (hxPlus : Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)))
    {sSeq rSeq : ℕ → StrongDual ℝ X} (hz_split : ∀ k, zseq (σ k) = sSeq k + α (σ k) • rSeq k)
    (hs_mem : ∀ k, sSeq k ∈ relSubdiff (fun x ↦ S x (yseq (σ k))) 0 (xseq (σ k)))
    (hr_mem : ∀ k, rSeq k ∈ relSubdiff R φ (xseq (σ k)))
    {r : StrongDual ℝ X} (hr_cluster : MapClusterPt r atTop rSeq) :
    r ∈ relSubdiff R φ xPlus ∧ (-r) ∈ convexNormalCone (solSet S y) xPlus ∧
      (-r) ∈ frechetNormalCone (solSet S y) xPlus := by
  obtain ⟨τ, hτ, hr_lim⟩ := hr_cluster.tendsto_subseq
  let σ' : ℕ → ℕ := fun k ↦ σ (τ k); have hσ' : Tendsto σ' atTop atTop := hσ.comp hτ.tendsto_atTop
  have hxPlus' := hxPlus.comp hτ.tendsto_atTop
  have hr_sub := mem_relSubdiff_of_tendsto_toWeakSpace (p := fun k ↦ rSeq (τ k))
    (g := fun k ↦ rSeq (τ k)) (z := fun _ ↦ 0) (ε := fun _ ↦ 0) (fun _ ↦ (add_zero _).symm)
    (fun k ↦ hr_mem (τ k)) (fun _ ↦ by simp) tendsto_const_nhds hxPlus' hr_lim hcond.reg_weakSeqLsc
  have hx_sol := ((convergence_relCritPoint hcond hsol hy hδ hα_pos hα_lim hδα hz_mem hz_norm
    hz_nonpos).2.1 hσ hxPlus).1
  obtain ⟨C, hC_pos, hC⟩ := hcond.sim_growth
  have hnormal_conv : (-r) ∈ convexNormalCone (solSet S y) xPlus := by
    rw [mem_convexNormalCone_iff]; refine ⟨hx_sol, fun u hu ↦ ?_⟩
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hxPlus'.isBounded_range_of_toWeakSpace
    have heval : Tendsto (fun k ↦ (-r) (u - xseq (σ' k))) atTop (𝓝 ((-r) (u - xPlus))) := by
      simp_rw [map_sub]
      exact tendsto_const_nhds.sub (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxPlus'
        (-r))
    have hpert : Tendsto (fun k ↦ (-rSeq (τ k) - (-r)) (u - xseq (σ' k))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ((-rSeq (τ k) - (-r)).le_opNorm (u - xseq (σ' k))).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl
            ((hM _ (Set.mem_range_self k)).trans (le_max_left M 0)))) (norm_nonneg _)))
        (by simpa only [Function.comp_def, zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_sub_nhds_zero_iff.mpr hr_lim.neg)).mul tendsto_const_nhds))
    have hdiff_lim : Tendsto (fun k ↦ (-rSeq (τ k)) (u - xseq (σ' k))) atTop
        (𝓝 ((-r) (u - xPlus))) := by
      have hsum (k : ℕ) : (-rSeq (τ k)) (u - xseq (σ' k)) =
          (-rSeq (τ k) - (-r)) (u - xseq (σ' k)) + (-r) (u - xseq (σ' k)) := by
        change -rSeq (τ k) (u - xseq (σ' k)) =
          (-rSeq (τ k) (u - xseq (σ' k)) - (-r) (u - xseq (σ' k))) + (-r) (u - xseq (σ' k)); ring
      simp_rw [hsum]; simpa only [zero_add] using hpert.add heval
    have hrhs_lim : Tendsto (fun k ↦ C * (δ (σ' k) ^ p / α (σ' k)) +
        (‖zseq (σ' k)‖ / α (σ' k)) * ‖u‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, zero_mul, add_zero] using
        (tendsto_const_nhds.mul (hδα.comp hσ')).add ((hz_norm.comp hσ').mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hdiff_lim hrhs_lim (Eventually.of_forall fun k ↦
      dual_normality_step_bound hcond hC_pos hC (hy (σ' k)) (hα_pos (σ' k)) hu
        (hz_split (τ k)) (hs_mem (τ k)) (hz_nonpos (σ' k)))
  refine ⟨hr_sub, hnormal_conv, ?_⟩
  rwa [frechetNormalCone_eq_convexNormalCone_of_convex (hcond.convex_solSet y) xPlus]

end ConvergenceAndNormality

/-! ### Convex regularizers and approximate minimizers (Remark 3.7) -/

section RemarkConvex

/-- Any point `x` whose objective value exceeds a global minimum `T xMin` by at most `α * ε` is an
`(α * ε)`-relative critical point of `T`. -/
theorem isRelCritPoint_of_subopt_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → ℝ} {xMin x : X} {α ε : ℝ}
    (hmin : IsMinOn T Set.univ xMin) (hsub : T x - T xMin ≤ α * ε) :
    IsRelCritPoint T (fun _ ↦ α * ε) x := by
  rw [isRelCritPoint_iff]
  intro u
  have hu : T xMin ≤ T u := isMinOn_univ_iff.mp hmin u
  linarith

/-- If an iterative method achieves suboptimality `T x - T xMin ≤ C / n ^ r` relative to a global
minimizer `xMin`, and `C / n ^ r ≤ α * ε`, then `x` is an `(α * ε)`-relative critical point of
`T`. -/
theorem isRelCritPoint_of_iter_rate {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → ℝ} {xMin x : X} {C r α ε : ℝ} {n : ℕ}
    (hmin : IsMinOn T Set.univ xMin) (hrate : T x - T xMin ≤ C / (n : ℝ) ^ r)
    (hstop : C / (n : ℝ) ^ r ≤ α * ε) :
    IsRelCritPoint T (fun _ ↦ α * ε) x :=
  isRelCritPoint_of_subopt_le hmin (hrate.trans hstop)

/-- Convergence to an exact `R`-minimizing solution under vanishing constant relative bounds
`ε k → 0` (such as approximate minimizers obtained by stopping an iterative method at
`C / n_k ^ r ≤ α k * ε k`). -/
theorem convergence_relCritPoint_vanishing_eps
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y]
    {S : X → Y → ℝ} {R φ : X → ℝ} {p : ℝ}
    (hcond : CriticalPointRegCond X Y S R φ p) {y : Y} (hsol : (solSet S y).Nonempty)
    {yseq : ℕ → Y} {δ α ε : ℕ → ℝ} {xseq : ℕ → X} {zseq : ℕ → StrongDual ℝ X}
    (hy : ∀ k, dist (yseq k) y ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0))
    (hα_pos : ∀ k, 0 < α k) (hα_lim : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun k ↦ δ k ^ p / α k) atTop (𝓝 0)) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hz_mem : ∀ k, zseq k ∈ relSubdiff (fun x ↦ S x (yseq k) + α k * R x)
      (fun _ ↦ α k * ε k) (xseq k))
    (hz_norm : Tendsto (fun k ↦ ‖zseq k‖ / α k) atTop (𝓝 0))
    (hz_nonpos : ∀ k, zseq k (xseq k) ≤ 0) :
    (∃ xPlus : X, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus))) ∧
    (∀ ⦃σ : ℕ → ℕ⦄ ⦃xPlus : X⦄, Tendsto σ atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) →
      xPlus ∈ solSet S y ∧ ∀ u ∈ solSet S y, R xPlus ≤ R u) ∧
    (∀ x₀ ∈ solSet S y, (∀ u ∈ solSet S y, u = x₀) →
      Tendsto (fun k ↦ toWeakSpace ℝ X (xseq k)) atTop (𝓝 (toWeakSpace ℝ X x₀))) := by
  simpa only [add_zero] using convergence_relCritPoint_general (ψ := fun k _ ↦ ε k)
    (ψ₀ := fun _ ↦ 0) hcond hsol hy hδ hα_pos hα_lim hδα (fun _ _ ↦ hε_lim) hz_mem hz_norm
    hz_nonpos

end RemarkConvex

end Papers.arxiv_2207_14480
