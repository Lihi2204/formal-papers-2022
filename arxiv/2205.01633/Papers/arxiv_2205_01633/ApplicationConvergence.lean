/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01633.Applications
public import Papers.arxiv_2205_01633.EndToEnd

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration

/-!
# End-to-End Application Convergence for Phase Retrieval and Automated Hyper-Parameter Tuning

Concrete end-to-end instantiations of Algorithm `Z-ProxSG` for the two applications in Section 4
of Spyridon Pougkakiotis and Dionysios S. Kalogerias, *A Zeroth-order Proximal Stochastic Gradient
Method for Weakly Convex Stochastic Optimization* (`arXiv:2205.01633`):

1. **Ball-constrained nonconvex phase retrieval**: proof that the unclipped phase-retrieval loss
   `|⟪a, x⟫² - b|` fails global Lipschitzness whenever `a ≠ 0`
   (`not_lipschitzWith_phaseRetrievalComp`), construction of its ball-exact Huber-quadratic
   extension `phaseRetrievalTruncComp` preserving the constrained objective identically while
   satisfying global weak convexity and global `(C3)` Lipschitzness, and unconditional $L^1$ and
   $L^2$ end-to-end convergence rates (`phaseRetrieval_zProxSG_endToEnd` and
   `exists_nonconvex_phaseRetrieval_zProxSG_endToEnd`).
2. **Empirical automated hyper-parameter tuning**: unconditional $L^1$ and $L^2$ end-to-end
   convergence rates for box-constrained finite-sample meta-tuning
   (`empiricalTuning_zProxSG_endToEnd`).

## Main declarations

* `Papers.«arxiv-2205.01633».not_lipschitzWith_phaseRetrievalComp`,
* `Papers.«arxiv-2205.01633».phaseRetrievalTruncComp`,
* `Papers.«arxiv-2205.01633».phaseRetrievalTruncComp_eq_of_mem_closedBall`,
* `Papers.«arxiv-2205.01633».lipschitzWith_phaseRetrievalTruncComp`,
* `Papers.«arxiv-2205.01633».isWeaklyConvex_phaseRetrievalTruncComp`,
* `Papers.«arxiv-2205.01633».phaseRetrieval_zProxSG_endToEnd`,
* `Papers.«arxiv-2205.01633».exists_nonconvex_phaseRetrieval_zProxSG_endToEnd`,
* `Papers.«arxiv-2205.01633».empiricalTuning_zProxSG_endToEnd`.

## Source correspondence

Anchored to `arXiv:2205.01633`:
* `\label{subsec: Phase retrieval}` (Section 4.1, lines 417–427):
  `not_lipschitzWith_phaseRetrievalComp`, `phaseRetrievalTruncComp`,
  `phaseRetrievalTruncComp_eq_of_mem_closedBall`, `lipschitzWith_phaseRetrievalTruncComp`,
  `isWeaklyConvex_phaseRetrievalTruncComp`, `phaseRetrieval_zProxSG_endToEnd`,
  `exists_nonconvex_phaseRetrieval_zProxSG_endToEnd`.
* `\label{approximate automated tuning problem}` (Section 4.2.2, lines 506–526):
  `empiricalTuning_zProxSG_endToEnd`.

## Formalization notes

Note that `not_lipschitzWith_phaseRetrievalComp` shows the unconstrained loss `|⟪a, x⟫² - b|`
in Section 4.1 is not globally Lipschitz when `a ≠ 0`, motivating the ball-exact Huber-quadratic
extension `phaseRetrievalTruncComp` on `closedBall 0 R` to satisfy global standing assumption
`(C3)`.
-/

public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric NonsmoothOptimization
  ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 3. Concrete Application Instantiations: Phase Retrieval and Automated Tuning -/

section PhaseRetrievalEndToEnd

private lemma hasLaw_fst_infinitePi_prod {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] (t : ℕ) :
    HasLaw (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.1 t) (stdGaussian E)
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ Q))) := by
  refine ⟨((measurable_pi_apply t).comp measurable_fst).aemeasurable, ?_⟩
  change ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map ((fun f : ℕ → E ↦ f t) ∘ Prod.fst) =
    stdGaussian E
  rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdGaussian E) t).map_eq

private lemma map_snd_infinitePi_prod {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    {μE : Measure E} [IsProbabilityMeasure μE] {Q : Measure Ξ} [IsProbabilityMeasure Q] (t : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))).map
      (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.2 t) = Q := by
  change ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map ((fun f : ℕ → Ξ ↦ f t) ∘ Prod.snd) = Q
  rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) t).map_eq

private lemma iIndepFun_fst_infinitePi_prod {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] {Q : Measure Ξ}
    [IsProbabilityMeasure Q] :
    iIndepFun (fun t (ω : (ℕ → E) × (ℕ → Ξ)) ↦ ω.1 t)
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ Q))) := by
  have hmU : ∀ t : ℕ, Measurable (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.1 t) := fun t ↦
    (measurable_pi_apply t).comp measurable_fst
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmU]
  change ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact congrArg Measure.infinitePi (funext fun t ↦
    (hasLaw_fst_infinitePi_prod (E := E) (Ξ := Ξ) (Q := Q) t).map_eq.symm)

private lemma iIndepFun_snd_infinitePi_prod {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    {μE : Measure E} [IsProbabilityMeasure μE] {Q : Measure Ξ} [IsProbabilityMeasure Q] :
    iIndepFun (fun t (ω : (ℕ → E) × (ℕ → Ξ)) ↦ ω.2 t)
      ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))) := by
  have hmξ : ∀ t : ℕ, Measurable (fun ω : (ℕ → E) × (ℕ → Ξ) ↦ ω.2 t) := fun t ↦
    (measurable_pi_apply t).comp measurable_snd
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmξ]
  change ((Measure.infinitePi (fun _ : ℕ ↦ μE)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))).map Prod.snd = _
  rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact congrArg Measure.infinitePi (funext fun t ↦
    (map_snd_infinitePi_prod (μE := μE) (Q := Q) t).symm)

private lemma isZProxSGProcess_infinitePi {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ]
    {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {F : E → Ξ → ℝ} {r : E → EReal} {ρ : ℝ} {C : Ξ → ℝ}
    (hswc : IsStochasticWeaklyConvex
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q)))
      F (fun ω ↦ ω.2 0) ρ C)
    (hr : IsClosedConvexProper r) :
    IsZProxSGProcess
      ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q)))
      F r ρ C (fun t ω ↦ ω.1 t) (fun t ω ↦ ω.2 t) :=
  ⟨hswc, hr, fun t ↦ (measurable_pi_apply t).comp measurable_fst,
    fun t ↦ (measurable_pi_apply t).comp measurable_snd,
    fun t ↦ hasLaw_fst_infinitePi_prod t, iIndepFun_fst_infinitePi_prod,
    fun t ↦ ⟨((measurable_pi_apply t).comp measurable_snd).aemeasurable,
      ((measurable_pi_apply 0).comp measurable_snd).aemeasurable,
      by rw [map_snd_infinitePi_prod t, map_snd_infinitePi_prod 0]⟩,
    iIndepFun_snd_infinitePi_prod, indepFun_prod measurable_id measurable_id⟩

/-- For any nonzero measurement vector `a : E`, the unclipped phase-retrieval component
`phaseRetrievalComp a b` fails to be globally `K`-Lipschitz for every `K : ℝ≥0`. -/
theorem not_lipschitzWith_phaseRetrievalComp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : E} (ha : a ≠ 0) (b : ℝ) :
    ∀ K : ℝ≥0, ¬ LipschitzWith K (phaseRetrievalComp a b) := by
  intro K hlip
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  set t : ℝ := ((K : ℝ) * ‖a‖ + 2 * |b| + 1) / ‖a‖ ^ 4 + 1
  have ht_pos : 0 < t :=
    add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (pow_nonneg (norm_nonneg a) 4)) zero_lt_one
  have hdist := hlip.dist_le_mul (t • a) 0
  rw [Real.dist_eq, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le] at hdist
  have hval0 : phaseRetrievalComp a b 0 = |b| := by simp [phaseRetrievalComp_apply]
  have hvalt : phaseRetrievalComp a b (t • a) = |t ^ 2 * ‖a‖ ^ 4 - b| := by
    rw [phaseRetrievalComp_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]; congr 1; ring
  have hlower : t ^ 2 * ‖a‖ ^ 4 - 2 * |b| ≤
      |phaseRetrievalComp a b (t • a) - phaseRetrievalComp a b 0| := by
    rw [hvalt, hval0]
    have htri : t ^ 2 * ‖a‖ ^ 4 - |b| ≤ |t ^ 2 * ‖a‖ ^ 4 - b| := by
      have := abs_sub_abs_le_abs_sub (t ^ 2 * ‖a‖ ^ 4) b
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg (norm_nonneg a) 4))] at this
      linarith
    linarith [le_abs_self (|t ^ 2 * ‖a‖ ^ 4 - b| - |b|)]
  have hquad : t ^ 2 * ‖a‖ ^ 4 ≤ (K : ℝ) * ‖a‖ * t + 2 * |b| := by linarith
  have hmul : (K : ℝ) * ‖a‖ + 2 * |b| + 1 ≤ t * ‖a‖ ^ 4 := by
    dsimp [t]; rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 4 ha_pos.ne')]
    linarith [pow_pos ha_pos 4]
  have ht1 : 1 ≤ t := by
    dsimp [t]; linarith [div_nonneg (by positivity : 0 ≤ (K : ℝ) * ‖a‖ + 2 * |b| + 1)
      (pow_nonneg (norm_nonneg a) 4)]
  have h2b : 0 ≤ (t - 1) * (2 * |b|) := mul_nonneg (sub_nonneg.2 ht1) (by positivity)
  have h3 : 0 ≤ t * (t * ‖a‖ ^ 4 - ((K : ℝ) * ‖a‖ + 2 * |b| + 1)) :=
    mul_nonneg ht_pos.le (sub_nonneg.2 hmul)
  ring_nf at hquad h2b h3
  linarith

/-- Ball-exact Huber-quadratic extension of the single-measurement phase-retrieval loss:
`phaseRetrievalTruncComp a b R x = |⟪a, x⟫ ^ 2 - (max (|⟪a, x⟫| - ‖a‖ * R) 0) ^ 2 - b|`.
Agrees identically with `phaseRetrievalComp a b` on `Metric.closedBall 0 R` when `0 ≤ R`, while
remaining globally `(2 * ‖a‖ ^ 2)`-weakly convex and globally `(2 * R * ‖a‖ ^ 2)`-Lipschitz. -/
@[expose] def phaseRetrievalTruncComp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b R : ℝ) (x : E) : ℝ :=
  |⟪a, x⟫ ^ 2 - (max (|⟪a, x⟫| - ‖a‖ * R) 0) ^ 2 - b|

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».phaseRetrievalTruncComp`. -/
theorem phaseRetrievalTruncComp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b R : ℝ) (x : E) :
    phaseRetrievalTruncComp a b R x =
      |⟪a, x⟫ ^ 2 - (max (|⟪a, x⟫| - ‖a‖ * R) 0) ^ 2 - b| := rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».phaseRetrievalTruncComp`. -/
@[simp, grind =]
theorem phaseRetrievalTruncComp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b R : ℝ) (x : E) :
    phaseRetrievalTruncComp a b R x =
      |⟪a, x⟫ ^ 2 - (max (|⟪a, x⟫| - ‖a‖ * R) 0) ^ 2 - b| := rfl

/-- Nonnegativity of `phaseRetrievalTruncComp`. -/
theorem phaseRetrievalTruncComp_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b R : ℝ) (x : E) : 0 ≤ phaseRetrievalTruncComp a b R x := abs_nonneg _

/-- On `Metric.closedBall (0 : E) R` (with `0 ≤ R`), `phaseRetrievalTruncComp a b R` coincides
identically with `phaseRetrievalComp a b`. -/
theorem phaseRetrievalTruncComp_eq_of_mem_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b R : ℝ) {x : E} (hx : x ∈ Metric.closedBall (0 : E) R) :
    phaseRetrievalTruncComp a b R x = phaseRetrievalComp a b x := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hle : |⟪a, x⟫| - ‖a‖ * R ≤ 0 := by
    have hcs := abs_real_inner_le_norm a x; nlinarith [norm_nonneg a]
  rw [phaseRetrievalTruncComp_apply, max_eq_right hle, zero_pow two_ne_zero, sub_zero,
    phaseRetrievalComp_apply]

private def huberSq (M s : ℝ) : ℝ := s ^ 2 - (max (|s| - M) 0) ^ 2

private lemma huberSq_ge_linear {M : ℝ} (_hM : 0 ≤ M) (s t : ℝ) (ht : t ∈ Set.Icc (-M) M) :
    2 * t * s - t ^ 2 ≤ huberSq M s := by
  dsimp only [huberSq]
  rcases le_total |s| M with hle | hgt
  · rw [max_eq_right (sub_nonpos.2 hle), zero_pow two_ne_zero, sub_zero]
    nlinarith [sq_nonneg (s - t)]
  · rw [max_eq_left (sub_nonneg.2 hgt)]
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      have h1 : 0 ≤ (M - t) * (2 * s - M - t) :=
        mul_nonneg (sub_nonneg.2 ht.2) (by linarith [abs_of_nonneg hs ▸ hgt, ht.2])
      linarith
    · rw [abs_of_nonpos hs]
      have h1 : 0 ≤ (M + t) * (-2 * s - M + t) :=
        mul_nonneg (by linarith [ht.1]) (by linarith [abs_of_nonpos hs ▸ hgt, ht.1])
      linarith

private lemma huberSq_eq_clamp {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    let t := max (-M) (min M s)
    t ∈ Set.Icc (-M) M ∧ 2 * t * s - t ^ 2 = huberSq M s := by
  dsimp only; set t := max (-M) (min M s)
  refine ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  dsimp only [huberSq]
  rcases le_total |s| M with hle | hgt
  · obtain ⟨hs1, hs2⟩ := abs_le.1 hle
    have ht_eq : t = s := by dsimp [t]; rw [min_eq_right hs2, max_eq_right hs1]
    rw [ht_eq, max_eq_right (sub_nonpos.2 hle), zero_pow two_ne_zero, sub_zero]; ring
  · rw [max_eq_left (sub_nonneg.2 hgt)]
    rcases le_total 0 s with hs | hs
    · have hsM : M ≤ s := by rwa [abs_of_nonneg hs] at hgt
      have ht_eq : t = M := by dsimp [t]; rw [min_eq_left hsM, max_eq_right (by linarith)]
      rw [ht_eq, abs_of_nonneg hs]; ring
    · have hsM : s ≤ -M := by have := abs_of_nonpos hs ▸ hgt; linarith
      have ht_eq : t = -M := by dsimp [t]; rw [min_eq_right (by linarith), max_eq_left hsM]
      rw [ht_eq, abs_of_nonpos hs]; ring

private lemma abs_huberSq_sub_le {M : ℝ} (hM : 0 ≤ M) (s₁ s₂ : ℝ) :
    |huberSq M s₁ - huberSq M s₂| ≤ 2 * M * |s₁ - s₂| := by
  have h_one : ∀ u v : ℝ, huberSq M u - huberSq M v ≤ 2 * M * |u - v| := fun u v ↦ by
    obtain ⟨ht_mem, heq⟩ := huberSq_eq_clamp hM u
    set t := max (-M) (min M u)
    have hge := huberSq_ge_linear hM v t ht_mem
    have ht_abs : |t| ≤ M := abs_le.2 ht_mem
    have hmul : 2 * t * (u - v) ≤ 2 * M * |u - v| := by
      calc 2 * t * (u - v) ≤ |2 * t * (u - v)| := le_abs_self _
        _ = 2 * |t| * |u - v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * M * |u - v| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_abs (by norm_num))
              (abs_nonneg _)
    linarith
  exact abs_le.2 ⟨by have h2 := h_one s₂ s₁; rw [abs_sub_comm] at h2; linarith, h_one s₁ s₂⟩

private lemma convexOn_huberSq {M : ℝ} (hM : 0 ≤ M) : ConvexOn ℝ Set.univ (huberSq M) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  obtain ⟨ht_mem, heq⟩ := huberSq_eq_clamp hM (a * s₁ + b * s₂)
  set t := max (-M) (min M (a * s₁ + b * s₂))
  have h1 := huberSq_ge_linear hM s₁ t ht_mem; have h2 := huberSq_ge_linear hM s₂ t ht_mem
  have hcomb : 2 * t * (a * s₁ + b * s₂) - t ^ 2 =
      a * (2 * t * s₁ - t ^ 2) + b * (2 * t * s₂ - t ^ 2) := by
    conv_lhs => rw [← mul_one (t ^ 2), ← hab]
    ring
  rw [← heq, hcomb]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma convexOn_max_abs_sub_sq (M : ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ (max (|s| - M) 0) ^ 2) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have h_abs : |a * s₁ + b * s₂| ≤ a * |s₁| + b * |s₂| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h_sub : |a * s₁ + b * s₂| - M ≤ a * (|s₁| - M) + b * (|s₂| - M) := by
    conv_rhs => rw [mul_sub, mul_sub, show a * |s₁| - a * M + (b * |s₂| - b * M) =
      a * |s₁| + b * |s₂| - (a + b) * M by ring, hab, one_mul]
    linarith
  have h_max : max (|a * s₁ + b * s₂| - M) 0 ≤
      a * max (|s₁| - M) 0 + b * max (|s₂| - M) 0 :=
    max_le (h_sub.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have h_sq := pow_le_pow_left₀ (le_max_right _ _) h_max 2
  have h_cvx : (a * max (|s₁| - M) 0 + b * max (|s₂| - M) 0) ^ 2 ≤
      a * (max (|s₁| - M) 0) ^ 2 + b * (max (|s₂| - M) 0) ^ 2 := by
    have hid : a * (max (|s₁| - M) 0) ^ 2 + b * (max (|s₂| - M) 0) ^ 2 -
        (a * max (|s₁| - M) 0 + b * max (|s₂| - M) 0) ^ 2 =
        a * b * (max (|s₁| - M) 0 - max (|s₂| - M) 0) ^ 2 := by
      conv_lhs => rw [← mul_one (a * (max (|s₁| - M) 0) ^ 2),
        ← mul_one (b * (max (|s₂| - M) 0) ^ 2), ← hab]
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max (|s₁| - M) 0 - max (|s₂| - M) 0))]
  exact h_sq.trans h_cvx

/-- Global Lipschitz continuity of `phaseRetrievalTruncComp a b R` with constant `2 * R * ‖a‖ ^ 2`
when `0 ≤ R`. -/
theorem lipschitzWith_phaseRetrievalTruncComp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) (b : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith ⟨2 * R * ‖a‖ ^ 2, by positivity⟩ (phaseRetrievalTruncComp a b R) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have h1 : |phaseRetrievalTruncComp a b R x₁ - phaseRetrievalTruncComp a b R x₂| ≤
      |huberSq (‖a‖ * R) ⟪a, x₁⟫ - huberSq (‖a‖ * R) ⟪a, x₂⟫| := by
    have htri := abs_abs_sub_abs_le_abs_sub (huberSq (‖a‖ * R) ⟪a, x₁⟫ - b)
      (huberSq (‖a‖ * R) ⟪a, x₂⟫ - b)
    simpa only [phaseRetrievalTruncComp_apply, huberSq, sub_sub_sub_cancel_right] using htri
  have h2 := abs_huberSq_sub_le (mul_nonneg (norm_nonneg a) hR) ⟪a, x₁⟫ ⟪a, x₂⟫
  have h3 : |⟪a, x₁⟫ - ⟪a, x₂⟫| ≤ ‖a‖ * ‖x₁ - x₂‖ := by
    rw [← inner_sub_right]; exact abs_real_inner_le_norm a (x₁ - x₂)
  calc |phaseRetrievalTruncComp a b R x₁ - phaseRetrievalTruncComp a b R x₂|
      ≤ 2 * (‖a‖ * R) * |⟪a, x₁⟫ - ⟪a, x₂⟫| := h1.trans h2
    _ ≤ 2 * (‖a‖ * R) * (‖a‖ * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * R * ‖a‖ ^ 2) * ‖x₁ - x₂‖ := by ring

/-- Global `(2 * ‖a‖ ^ 2)`-weak convexity of `phaseRetrievalTruncComp a b R` when `0 ≤ R`. -/
theorem isWeaklyConvex_phaseRetrievalTruncComp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) (b : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IsWeaklyConvex (2 * ‖a‖ ^ 2) (phaseRetrievalTruncComp a b R) := by
  rw [isWeaklyConvex_iff]
  have hlin_cvx : ConvexOn ℝ Set.univ (fun x : E ↦ huberSq (‖a‖ * R) ⟪a, x⟫ - b) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩; simp only [smul_eq_mul]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hq := (convexOn_huberSq (mul_nonneg (norm_nonneg a) hR)).2 (mem_univ ⟪a, x⟫)
      (mem_univ ⟪a, y⟫) hs ht hst
    simp only [smul_eq_mul] at hq
    have hsb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    linarith
  have hnorm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖a‖ ^ 2 * ‖x‖ ^ 2) := by
    have h0 : IsWeaklyConvex (2 * ‖a‖ ^ 2) (fun _ : E ↦ (0 : ℝ)) :=
      (convexOn_const (0 : ℝ) convex_univ).isWeaklyConvexOn (by positivity)
    simpa [isWeaklyConvex_iff, show (2 * ‖a‖ ^ 2) / 2 = ‖a‖ ^ 2 by ring] using h0
  have hbranch1 : ConvexOn ℝ Set.univ
      (fun x : E ↦ huberSq (‖a‖ * R) ⟪a, x⟫ - b + ‖a‖ ^ 2 * ‖x‖ ^ 2) := hlin_cvx.add hnorm_sq
  have hmax_cvx : ConvexOn ℝ Set.univ
      (fun x : E ↦ (max (|⟪a, x⟫| - ‖a‖ * R) 0) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩; simp only [smul_eq_mul]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact (convexOn_max_abs_sub_sq (‖a‖ * R)).2 (mem_univ ⟪a, x⟫) (mem_univ ⟪a, y⟫) hs ht hst
  have hdiff_cvx : ConvexOn ℝ Set.univ (fun x : E ↦ ‖a‖ ^ 2 * ‖x‖ ^ 2 - ⟪a, x⟫ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩; simp only [smul_eq_mul]
    have hn : ‖s • x + t • y‖ ^ 2 = s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - s * t * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
        mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
      conv_rhs => rw [← mul_one (s * ‖x‖ ^ 2), ← mul_one (t * ‖y‖ ^ 2), ← hst]
      ring
    have hi : ⟪a, s • x + t • y⟫ ^ 2 =
        s * ⟪a, x⟫ ^ 2 + t * ⟪a, y⟫ ^ 2 - s * t * ⟪a, x - y⟫ ^ 2 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right]
      conv_rhs => rw [← mul_one (s * ⟪a, x⟫ ^ 2), ← mul_one (t * ⟪a, y⟫ ^ 2), ← hst]
      ring
    rw [hn, hi]
    have hcs : ⟪a, x - y⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖x - y‖ ^ 2 := by
      calc ⟪a, x - y⟫ ^ 2 = |⟪a, x - y⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖a‖ * ‖x - y‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a (x - y)) 2
        _ = ‖a‖ ^ 2 * ‖x - y‖ ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sub_nonneg.2 hcs)]
  have hbranch2 : ConvexOn ℝ Set.univ
      (fun x : E ↦ b - huberSq (‖a‖ * R) ⟪a, x⟫ + ‖a‖ ^ 2 * ‖x‖ ^ 2) := by
    convert ((convexOn_const b convex_univ).add hmax_cvx).add hdiff_cvx using 1
    ext x; simp only [Pi.add_apply, huberSq]; ring
  convert hbranch1.sup hbranch2 using 1
  ext x; simp only [phaseRetrievalTruncComp_apply, Pi.sup_apply, huberSq]
  rw [show (2 * ‖a‖ ^ 2) / 2 * ‖x‖ ^ 2 = ‖a‖ ^ 2 * ‖x‖ ^ 2 by ring, abs_eq_max_neg,
    max_add_add_right, neg_sub]

private lemma isWeaklyConvex_avg_phaseRetrievalTruncComp {d m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IsWeaklyConvex (2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (m : ℝ)⁻¹ * ∑ i : Fin m, phaseRetrievalTruncComp (a i) (b i) R x) := by
  set ρ : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2)
  have hm_pos : 0 < m := NeZero.pos m
  rw [isWeaklyConvex_iff]
  have hsum : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin m, (phaseRetrievalTruncComp (a i) (b i) R x + ‖a i‖ ^ 2 * ‖x‖ ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (isWeaklyConvex_iff.1
      (isWeaklyConvex_phaseRetrievalTruncComp (a i) (b i) hR)).2
        (mem_univ x) (mem_univ y) hs ht hst
    simp only [smul_eq_mul] at hi
    linarith [show (2 * ‖a i‖ ^ 2) / 2 * ‖s • x + t • y‖ ^ 2 = ‖a i‖ ^ 2 * ‖s • x + t • y‖ ^ 2 by
      ring, show (2 * ‖a i‖ ^ 2) / 2 * ‖x‖ ^ 2 = ‖a i‖ ^ 2 * ‖x‖ ^ 2 by ring,
      show (2 * ‖a i‖ ^ 2) / 2 * ‖y‖ ^ 2 = ‖a i‖ ^ 2 * ‖y‖ ^ 2 by ring]
  have hquad_nn : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (m : ℝ)⁻¹ * ∑ i : Fin m, (ρ / 2 - ‖a i‖ ^ 2) * ‖x‖ ^ 2) := by
    have hcoef_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (ρ / 2 - ‖a i‖ ^ 2) :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun i _ ↦ by
        have hle := Finset.le_sup' (fun j : Fin m ↦ ‖a j‖ ^ 2) (Finset.mem_univ i)
        dsimp [ρ]; linarith)
    have hnorm2 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
      have h0 : IsWeaklyConvex 2 (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
        (convexOn_const (0 : ℝ) convex_univ).isWeaklyConvexOn (by norm_num)
      simpa [isWeaklyConvex_iff] using h0
    convert hnorm2.smul hcoef_nn using 1
    ext x; simp only [smul_eq_mul, ← Finset.sum_mul, mul_assoc]
  convert (hsum.smul (inv_nonneg.2 (Nat.cast_nonneg m))).add hquad_nn using 1
  ext x; simp only [Pi.add_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hsum_card : ∑ _ : Fin m, ρ / 2 = (m : ℝ) * (ρ / 2) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_split : (∑ i : Fin m, ‖a i‖ ^ 2) + ∑ i : Fin m, (ρ / 2 - ‖a i‖ ^ 2) =
      ∑ _ : Fin m, ρ / 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← mul_add, add_assoc, ← add_mul, hsum_split, hsum_card]
  field_simp [hm_ne]

private lemma isStochasticWeaklyConvex_phaseRetrievalTrunc {d m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) {R : ℝ} (hR : 0 < R) :
    let Q : Measure (Fin m) :=
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ i) : Measure (Fin m))
    let P : Measure ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) :=
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).prod
        (Measure.infinitePi (fun _ : ℕ ↦ Q))
    let F : EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
      fun x i ↦ phaseRetrievalTruncComp (a i) (b i) R x
    let ρ : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2)
    let C : Fin m → ℝ := fun i ↦ 2 * R * ‖a i‖ ^ 2
    (∀ x, Optimization.expectedObjective P F (fun ω ↦ ω.2 0) x =
        (m : ℝ)⁻¹ * ∑ i : Fin m, F x i) ∧
      IsStochasticWeaklyConvex P F (fun ω ↦ ω.2 0) ρ C ∧
      ∫ ω, C (ω.2 0) ^ 2 ∂P ≤ (Real.toNNReal (R * ρ) : ℝ) ^ 2 := by
  dsimp only
  have hm_pos : 0 < m := NeZero.pos m
  set Q : Measure (Fin m) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ i) : Measure (Fin m))
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  set P : Measure ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) :=
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))
  set ξ₀ : ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) → Fin m := fun ω ↦ ω.2 0
  set F : EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
    fun x i ↦ phaseRetrievalTruncComp (a i) (b i) R x
  set ρ : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2)
  set C : Fin m → ℝ := fun i ↦ 2 * R * ‖a i‖ ^ 2
  have hρ_nn : 0 ≤ ρ := by
    have h0 := sq_nonneg ‖a ⟨0, hm_pos⟩‖
    have hle := Finset.le_sup' (fun i : Fin m ↦ ‖a i‖ ^ 2) (Finset.mem_univ ⟨0, hm_pos⟩)
    dsimp [ρ]; linarith
  have hmξ₀ : Measurable ξ₀ := (measurable_pi_apply 0).comp measurable_snd
  have hξ_map : P.map ξ₀ = Q := map_snd_infinitePi_prod 0
  have hF_meas : Measurable (Function.uncurry F) := by
    intro s hs
    change MeasurableSet ((fun p : EuclideanSpace ℝ (Fin d) × Fin m ↦ F p.1 p.2) ⁻¹' s)
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × Fin m ↦ F p.1 p.2) ⁻¹' s =
        ⋃ i : Fin m, ((fun x ↦ F x i) ⁻¹' s) ×ˢ ({i} : Set (Fin m)) by ext ⟨x, i⟩; simp]
    exact MeasurableSet.iUnion fun i ↦
      ((lipschitzWith_phaseRetrievalTruncComp (a i) (b i) hR.le).continuous.measurable
        hs).prod (MeasurableSet.singleton i)
  have hmeas_slice : ∀ x, Measurable (fun i : Fin m ↦ F x i) := fun _ ↦ Measurable.of_discrete
  have hexp_eq : ∀ x, Optimization.expectedObjective P F ξ₀ x =
      (m : ℝ)⁻¹ * ∑ i : Fin m, F x i := fun x ↦ by
    have hmeas_x : Measurable (fun i : Fin m ↦ F x i) := hmeas_slice x
    have hcongr : Optimization.expectedObjective P F ξ₀ x =
        Optimization.expectedObjective Q F id x :=
      congrFun (expectedObjective_congr_map hmeas_slice measurable_id.aemeasurable hmξ₀.aemeasurable
        (by simpa only [Measure.map_id] using hξ_map)) x
    rw [hcongr, Optimization.expectedObjective_apply]
    dsimp only [Q, id_eq]
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hmeas_x.stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
  have hwc : IsWeaklyConvex ρ (Optimization.expectedObjective P F ξ₀) := by
    rw [funext hexp_eq]
    exact isWeaklyConvex_avg_phaseRetrievalTruncComp a b hR.le
  have hF_lp : ∀ x, MemLp (fun ω ↦ F x (ξ₀ ω)) 2 P := fun x ↦ by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i : Fin m, |F x i| ≤ B :=
      ⟨Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ |F x i|),
        fun i ↦ Finset.le_sup' (fun j : Fin m ↦ |F x j|) (Finset.mem_univ i)⟩
    refine MemLp.of_bound
      (hF_meas.comp (measurable_const.prodMk hmξ₀)).aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB (ξ₀ ω))
  have hC_lp : MemLp C 2 (P.map ξ₀) := by
    rw [hξ_map]
    refine MemLp.of_bound (Measurable.of_discrete (f := C)).aestronglyMeasurable (R * ρ)
      (Eventually.of_forall fun i ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C i)]
    have hle := Finset.le_sup' (fun j : Fin m ↦ ‖a j‖ ^ 2) (Finset.mem_univ i)
    dsimp [C, ρ]; nlinarith
  have hswc : IsStochasticWeaklyConvex P F ξ₀ ρ C :=
    ⟨hF_meas, hmξ₀.aemeasurable, hF_lp, hρ_nn, hwc, hC_lp,
      Eventually.of_forall fun i x₁ x₂ ↦ by
        rw [← Real.dist_eq, ← dist_eq_norm]
        exact (lipschitzWith_phaseRetrievalTruncComp (a i) (b i) hR.le).dist_le_mul x₁ x₂⟩
  have hL_coe : (Real.toNNReal (R * ρ) : ℝ) = R * ρ :=
    Real.coe_toNNReal _ (mul_nonneg hR.le hρ_nn)
  have hC_sq : ∫ ω, C (ξ₀ ω) ^ 2 ∂P ≤ (Real.toNNReal (R * ρ) : ℝ) ^ 2 := by
    have hle : ∀ ω, C (ξ₀ ω) ^ 2 ≤ (Real.toNNReal (R * ρ) : ℝ) ^ 2 := fun ω ↦ by
      have hi : C (ξ₀ ω) ≤ (Real.toNNReal (R * ρ) : ℝ) := by
        have hle' := Finset.le_sup' (fun j : Fin m ↦ ‖a j‖ ^ 2) (Finset.mem_univ (ξ₀ ω))
        rw [hL_coe]; dsimp [C, ρ]; nlinarith
      exact pow_le_pow_left₀ (by positivity) hi 2
    refine (integral_mono hswc.integrable_lipModulus_sq (integrable_const _) hle).trans ?_
    simp [integral_const, probReal_univ]
  exact ⟨hexp_eq, hswc, hC_sq⟩

/-- **End-to-end Z-ProxSG instantiation for finite-measurement ball-constrained phase retrieval**:
on `E = EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) with `m ≥ 1` measurements `(a, b)`, constraint
radius `R > 0`, and at least one nonzero measurement vector `a i₀ ≠ 0`, running Algorithm
`Z-ProxSG` on the Huber-quadratic phase-retrieval integrand `phaseRetrievalTruncComp (a i) (b i) R`
under the empirical uniform measure `TauCeti.Probability.empiricalMeasureOfFintype` over `Fin m`
and regularizer `r = charIndicator (closedBall 0 R)` satisfies:
1. `IsStochasticWeaklyConvex`, `∫ C(ξ 0)² ≤ L²` (with `L = R * ρ`, `ρ = 2 * max_i ‖a i‖²`), and
   `IsZProxSGProcess`;
2. exact coincidence `compositeObj (Optimization.expectedObjective P F (ξ 0)) r =
   compositeObj (phaseRetrievalObj a b) r` everywhere on `E`, and feasibility
   `zProxSGIterate ... t ω ∈ closedBall 0 R` for all `t, ω`;
3. unconditional $L^1$ and $L^2$ end-to-end convergence rates directly for the Moreau envelope
   `TauCeti.moreauEnvelope (compositeObj (phaseRetrievalObj a b) r) (2 * ρ)⁻¹` at `xhat_{t*}`. -/
theorem phaseRetrieval_zProxSG_endToEnd {d m : ℕ} [NeZero d] [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) {R : ℝ} (hR : 0 < R)
    (ha_ne : ∃ i₀ : Fin m, a i₀ ≠ 0) {μ Δ : ℝ} (hμ : 0 < μ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (T : ℕ)
    (hΔ_ge : phaseRetrievalObj a b x₀ +
      μ * (R * (2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2))) *
        Real.sqrt d ≤ Δ) :
    let E := EuclideanSpace ℝ (Fin d)
    let Q : Measure (Fin m) :=
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ i) : Measure (Fin m))
    let P : Measure ((ℕ → E) × (ℕ → Fin m)) :=
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
    let U : ℕ → ((ℕ → E) × (ℕ → Fin m)) → E := fun t ω ↦ ω.1 t
    let ξ : ℕ → ((ℕ → E) × (ℕ → Fin m)) → Fin m := fun t ω ↦ ω.2 t
    let F : E → Fin m → ℝ := fun x i ↦ phaseRetrievalTruncComp (a i) (b i) R x
    let r : E → EReal := VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) R)
    let ρ : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2)
    let C : Fin m → ℝ := fun i ↦ 2 * R * ‖a i‖ ^ 2
    let L : ℝ≥0 := Real.toNNReal (R * ρ)
    let γ : ℝ≥0 := Real.toNNReal (2 * ρ)⁻¹
    let α : ℝ≥0 := zProxSGConstStep d ρ Δ (L : ℝ) T
    let P_out := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
    let x_out : ((ℕ → E) × (ℕ → Fin m)) × ℕ → E :=
      fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ p.2 p.1
    let fμ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
    let xhat_out : ((ℕ → E) × (ℕ → Fin m)) × ℕ → E :=
      fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x_out p)
    let M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
      ((L : ℝ) * Real.sqrt ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1)))
    IsProbabilityMeasure P ∧ 0 < ρ ∧ 0 < (L : ℝ) ∧ 0 < Δ ∧
      IsStochasticWeaklyConvex P F (ξ 0) ρ C ∧
      ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2 ∧
      IsZProxSGProcess P F r ρ C U ξ ∧
      (∀ x ∈ Metric.closedBall (0 : E) R,
        Optimization.expectedObjective P F (ξ 0) x = phaseRetrievalObj a b x) ∧
      compositeObj (Optimization.expectedObjective P F (ξ 0)) r =
        compositeObj (phaseRetrievalObj a b) r ∧
      (∀ t ω, zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ t ω ∈ Metric.closedBall (0 : E) R) ∧
      (∀ p, xhat_out p ∈ Metric.closedBall (0 : E) R) ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) (x_out p)‖ ^ 2 ∂P_out ≤ M ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj (phaseRetrievalObj a b) r) γ)
        (xhat_out p)‖ ∂P_out ≤
        2 * Real.sqrt M + (2 * ρ) * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (d : ℝ)) / ρ) ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj (phaseRetrievalObj a b) r) γ)
        (xhat_out p)‖ ^ 2 ∂P_out ≤
        4 * (M + 4 * ρ * μ * (L : ℝ) * Real.sqrt (d : ℝ)) := by
  dsimp only
  set Q : Measure (Fin m) :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ i) : Measure (Fin m))
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  set P : Measure ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) :=
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).prod
      (Measure.infinitePi (fun _ : ℕ ↦ Q))
  set U : ℕ → ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ ω.1 t
  set ξ : ℕ → ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) → Fin m := fun t ω ↦ ω.2 t
  set F : EuclideanSpace ℝ (Fin d) → Fin m → ℝ :=
    fun x i ↦ phaseRetrievalTruncComp (a i) (b i) R x
  set r : EuclideanSpace ℝ (Fin d) → EReal :=
    VariationalAnalysis.charIndicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  set ρ : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2)
  set C : Fin m → ℝ := fun i ↦ 2 * R * ‖a i‖ ^ 2
  set L : ℝ≥0 := Real.toNNReal (R * ρ)
  set γ : ℝ≥0 := Real.toNNReal (2 * ρ)⁻¹
  set α : ℝ≥0 := zProxSGConstStep d ρ Δ (L : ℝ) T
  set P_out := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
  set x_out : ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) × ℕ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ p.2 p.1
  set fμ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set xhat_out : ((ℕ → EuclideanSpace ℝ (Fin d)) × (ℕ → Fin m)) × ℕ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x_out p)
  set M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
    ((L : ℝ) * Real.sqrt ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1)))
  have hP_prob : IsProbabilityMeasure P := inferInstance
  obtain ⟨i₀, ha_i₀⟩ := ha_ne
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖a i‖ ^ 2) :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 ha_i₀))
      (Finset.le_sup' (fun i : Fin m ↦ ‖a i‖ ^ 2) (Finset.mem_univ i₀))
  have hρ_pos : 0 < ρ := mul_pos two_pos hsup_pos
  have hL_coe : (L : ℝ) = R * ρ := Real.coe_toNNReal _ (mul_nonneg hR.le hρ_pos.le)
  have hγ_coe : (γ : ℝ) = (2 * ρ)⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.2 (by positivity : 0 ≤ 2 * ρ))
  have hL_pos : 0 < (L : ℝ) := hL_coe ▸ mul_pos hR hρ_pos
  have hΔ : 0 < Δ := by
    have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
    have hnn := phaseRetrievalObj_nonneg a b x₀
    have hpos : 0 < μ * (L : ℝ) * Real.sqrt d := mul_pos (mul_pos hμ hL_pos) hd_pos
    have hΔ_ge0 : phaseRetrievalObj a b x₀ + μ * (R * ρ) * Real.sqrt d ≤ Δ := hΔ_ge
    rw [← hL_coe] at hΔ_ge0; exact lt_of_lt_of_le (by linarith) hΔ_ge0
  obtain ⟨hexp_eq0, hswc0, hC_sq0⟩ := isStochasticWeaklyConvex_phaseRetrievalTrunc a b hR
  have hexp_eq : ∀ x, Optimization.expectedObjective P F (ξ 0) x =
      (m : ℝ)⁻¹ * ∑ i : Fin m, F x i := hexp_eq0
  have hswc : IsStochasticWeaklyConvex P F (ξ 0) ρ C := hswc0
  have hC_sq : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2 := hC_sq0
  have hr_ccp : IsClosedConvexProper r :=
    isClosedConvexProper_charIndicator ⟨0, Metric.mem_closedBall_self hR.le⟩
      Metric.isClosed_closedBall (convex_closedBall 0 R)
  have hproc : IsZProxSGProcess P F r ρ C U ξ := isZProxSGProcess_infinitePi hswc hr_ccp
  have hexp_ball : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      Optimization.expectedObjective P F (ξ 0) x = phaseRetrievalObj a b x := fun x hx ↦ by
    rw [hexp_eq x, phaseRetrievalObj_apply]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦
      phaseRetrievalTruncComp_eq_of_mem_closedBall (a i) (b i) R hx
  have hcomp_eq :
      compositeObj (Optimization.expectedObjective P F (ξ 0)) r =
        compositeObj (phaseRetrievalObj a b) r := by
    ext x; by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · simp only [compositeObj_apply, r, VariationalAnalysis.charIndicator_of_mem hx, add_zero,
        hexp_ball x hx]
    · simp only [compositeObj_apply, r, VariationalAnalysis.charIndicator_of_notMem hx,
        EReal.coe_add_top]
  have hmin : ∀ y : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ compositeObj fμ r y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [compositeObj_apply, show r y = (0 : EReal) from
        VariationalAnalysis.charIndicator_of_mem hy, add_zero, EReal.coe_nonneg]
      dsimp only [fμ]
      rw [gaussianSmoothedFun_apply]
      refine integral_nonneg fun u ↦ ?_; rw [hexp_eq]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))
        (Finset.sum_nonneg fun i _ ↦ phaseRetrievalTruncComp_nonneg _ _ _ _)
    · rw [compositeObj_apply, show r y = ⊤ from VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.coe_add_top]; exact le_top
  have hα_pos : 0 < α := by
    simpa only [finrank_euclideanSpace_fin] using
      zProxSGConstStep_pos (Module.finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin d)))
        hρ_pos hΔ hL_pos T
  have hiter_mem : ∀ t ω, zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ t ω ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro t
    induction t with
    | zero => intro ω; simpa [zProxSGIterate_zero] using hx₀
    | succ t _ =>
        intro ω; rw [zProxSGIterate_succ, zProxSGStep_apply]
        have hnt := TauCeti.apply_proximalMap_ne_top hr_ccp.isProper hr_ccp.convex_epigraph
          hr_ccp.lowerSemicontinuous hα_pos
          (zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ t ω -
            (α : ℝ) • zProxSGEst F μ (zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ t ω) (U t ω) (ξ t ω))
        by_contra hnot; exact hnt (VariationalAnalysis.charIndicator_of_notMem hnot)
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (hγ_coe ▸ inv_pos.2 (by positivity : 0 < 2 * ρ))
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    rw [hγ_coe]
    have : ρ * (2 * ρ)⁻¹ = 1 / 2 := by field_simp [hρ_pos.ne']
    linarith
  have hf_lip : LipschitzWith L (Optimization.expectedObjective P F (ξ 0)) :=
    lipschitzWith_expectedObj_of_sq_le hswc hC_sq
  have hfμ_wc : IsWeaklyConvex ρ fμ := hswc.isWeaklyConvex_gaussianSmoothedFun hf_lip μ
  have hfμ_cont : Continuous fμ := (hswc.contDiff_gaussianSmoothedFun_expectedObj hμ).continuous
  have hxhat_mem : ∀ p, xhat_out p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := fun p ↦
    proximalMap_compositeObj_charIndicator_mem hfμ_wc hfμ_cont.lowerSemicontinuous
      ⟨0, Metric.mem_closedBall_self hR.le⟩ Metric.isClosed_closedBall (convex_closedBall 0 R)
      hγ_pos hργ (x_out p)
  have hγ_eq : (⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ : ℝ≥0) = γ :=
    NNReal.eq hγ_coe.symm
  have hΔ_ge' : TauCeti.moreauEnvelope (compositeObj fμ r)
      ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ x₀ - 0 ≤ Δ := by
    have hx₀_top : r x₀ ≠ ⊤ := by simp [r, VariationalAnalysis.charIndicator_of_mem hx₀]
    have hle_self := moreauEnvelope_compositeObj_add_le_self hfμ_wc hfμ_cont.lowerSemicontinuous
      hr_ccp hγ_pos hργ hx₀_top
    have hnn : 0 ≤ ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
        ‖x₀ - TauCeti.proximalMap (compositeObj fμ r) γ x₀‖ ^ 2 := by positivity
    have hrx₀ : (r x₀).toReal = 0 := by simp [r, VariationalAnalysis.charIndicator_of_mem hx₀]
    have happrox := abs_gaussianSmoothedFun_sub_le_of_nonneg hf_lip hμ.le x₀
    rw [finrank_euclideanSpace_fin, hexp_ball x₀ hx₀, hL_coe] at happrox
    rw [hγ_eq]; linarith [(abs_le.1 happrox).2]
  have hrate := hproc.integral_norm_grad_moreauEnvelope_surrogate_and_orig
    hC_sq hL_pos hμ hρ_pos hΔ hmin x₀ T hΔ_ge'
  dsimp only at hrate
  rw [finrank_euclideanSpace_fin] at hrate
  have hr0 := hrate.1
  rw [hγ_eq] at hr0
  have hr1 := hrate.2.2.2.2.1
  rw [hcomp_eq, hγ_eq] at hr1
  have hr2 := hrate.2.2.2.2.2
  rw [hcomp_eq, hγ_eq] at hr2
  exact ⟨hP_prob, hρ_pos, hL_pos, hΔ, hswc, hC_sq, hproc, hexp_ball, hcomp_eq, hiter_mem,
    hxhat_mem, hr0, hr1, hr2⟩

/-- **Nonconvex witness for `phaseRetrieval_zProxSG_endToEnd`**: on `EuclideanSpace ℝ (Fin d)`
(`d ≥ 1`) with unit measurement `a 0 = e₀`, `b 0 = 1`, `R = 2`, `μ > 0`, and `x₀ = 0`,
`phaseRetrievalObj a b` is genuinely nonconvex while satisfying every hypothesis and end-to-end
convergence rate of `phaseRetrieval_zProxSG_endToEnd`. -/
theorem exists_nonconvex_phaseRetrieval_zProxSG_endToEnd (d : ℕ) [NeZero d] {μ : ℝ} (hμ : 0 < μ)
    (T : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let a : Fin 1 → E := fun _ ↦ EuclideanSpace.single (0 : Fin d) (1 : ℝ)
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let R : ℝ := 2
    let Δ : ℝ := 1 + μ * 4 * Real.sqrt d
    ¬ ConvexOn ℝ Set.univ (phaseRetrievalObj a b) ∧
      (let Q : Measure (Fin 1) :=
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin 1 ↦ i) : Measure (Fin 1))
      let P : Measure ((ℕ → E) × (ℕ → Fin 1)) :=
        (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian E)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
      let U : ℕ → ((ℕ → E) × (ℕ → Fin 1)) → E := fun t ω ↦ ω.1 t
      let ξ : ℕ → ((ℕ → E) × (ℕ → Fin 1)) → Fin 1 := fun t ω ↦ ω.2 t
      let F : E → Fin 1 → ℝ := fun x i ↦ phaseRetrievalTruncComp (a i) (b i) R x
      let r : E → EReal := VariationalAnalysis.charIndicator (Metric.closedBall (0 : E) R)
      let γ : ℝ≥0 := Real.toNNReal (2 * (2 : ℝ))⁻¹
      let α : ℝ≥0 := zProxSGConstStep d 2 Δ 4 T
      let P_out := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
      let x_out : ((ℕ → E) × (ℕ → Fin 1)) × ℕ → E :=
        fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) 0 U ξ p.2 p.1
      let xhat_out : ((ℕ → E) × (ℕ → Fin 1)) × ℕ → E :=
        fun p ↦ TauCeti.proximalMap
          (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
          γ (x_out p)
      let M : ℝ := 8 * max ((Δ * 2) / ((T : ℝ) + 1))
        (4 * Real.sqrt ((Δ * 2 * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1)))
      IsZProxSGProcess P F r 2 (fun _ ↦ 4) U ξ ∧
        ∫ p, ‖∇ (TauCeti.moreauEnvelope (compositeObj (phaseRetrievalObj a b) r) γ)
          (xhat_out p)‖ ^ 2 ∂P_out ≤
          4 * (M + 4 * 2 * μ * 4 * Real.sqrt (d : ℝ))) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  set e₀ : E := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  set a : Fin 1 → E := fun _ ↦ e₀
  set b : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  set Δ : ℝ := 1 + μ * 4 * Real.sqrt d
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [e₀]
      rw [EuclideanSpace.inner_single_left]
      simp
    have hn0 : 0 ≤ ‖e₀‖ := norm_nonneg e₀
    nlinarith
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at he₀_norm)
  have hnot_cvx : ¬ ConvexOn ℝ Set.univ (phaseRetrievalObj a b) := by
    intro hcvx
    have hc := hcvx.2 (mem_univ e₀) (mem_univ (-e₀)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • (-e₀) = 0 := by module
    have he₀_in : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    rw [hmid, phaseRetrievalObj_apply, phaseRetrievalObj_apply, phaseRetrievalObj_apply] at hc
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      phaseRetrievalComp_apply, inner_zero_right, inner_neg_right, he₀_in, a, b] at hc
    norm_num at hc
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 1 ↦ ‖a i‖ ^ 2) = 1 := by
    simp [a, he₀_norm]
  have hΔ_bd : phaseRetrievalObj a b 0 +
      μ * ((2 : ℝ) * (2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 1 ↦ ‖a i‖ ^ 2))) *
        Real.sqrt d ≤ Δ := by
    have h0 : phaseRetrievalObj a b 0 = 1 := by
      simp [phaseRetrievalObj_apply, phaseRetrievalComp_apply, a, b]
    rw [h0, hsup_eq]; norm_num [Δ]
  have hend := phaseRetrieval_zProxSG_endToEnd a b (R := (2 : ℝ)) (by norm_num) ⟨0, he₀_ne⟩ hμ
    (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)) T hΔ_bd
  dsimp only at hend
  have hproc_res := hend.2.2.2.2.2.2.1
  have hrate_res := hend.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hρ_num : 2 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 1 ↦ ‖a i‖ ^ 2) = 2 := by
    rw [hsup_eq]; norm_num
  have hC_num : (fun i : Fin 1 ↦ 2 * (2 : ℝ) * ‖a i‖ ^ 2) = fun _ ↦ (4 : ℝ) := by
    ext _; simp only [a, he₀_norm]; norm_num
  rw [hρ_num, hC_num] at hproc_res
  have hL_val : ((2 : ℝ) * (2 * Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 1 ↦ ‖a i‖ ^ 2))).toNNReal = 4 := by
    rw [hsup_eq]; norm_num
  rw [hL_val, hρ_num] at hrate_res
  exact ⟨hnot_cvx, hproc_res, hrate_res⟩

/-- **End-to-end Z-ProxSG instantiation for empirical automated hyper-parameter tuning**:
given `m ≥ 1` training problem instances `ξ : Fin m → Ξ`, box bounds `σ_min ≤ σ_max`, lower bound
`φ_min : ℝ` on `F`, uniform `ρ`-weak convexity and `L`-Lipschitzness of `σ ↦ F σ (ξ j)` (`0 < ρ`,
`0 < L`), running Z-ProxSG on `empiricalTuningObj F ξ σ_min σ_max` produces iterates remaining
inside `Set.Icc σ_min σ_max` and satisfies the unconditional $L^1$ and $L^2$ end-to-end Moreau
envelope convergence rates directly for `empiricalTuningObj F ξ σ_min σ_max`. -/
theorem empiricalTuning_zProxSG_endToEnd {m : ℕ} [NeZero m] {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ]
    (F : ℝ → Ξ → ℝ) (ξ : Fin m → Ξ) {σ_min σ_max ρ φ_min μ Δ : ℝ} {L : ℝ≥0}
    (hσ : σ_min ≤ σ_max) (hρ : 0 < ρ) (hL_pos : 0 < (L : ℝ)) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_wc : ∀ j : Fin m, IsWeaklyConvex ρ (fun s : ℝ ↦ F s (ξ j)))
    (hF_lip : ∀ j : Fin m, LipschitzWith L (fun s : ℝ ↦ F s (ξ j)))
    (hF_min : ∀ j : Fin m, ∀ s : ℝ, φ_min ≤ F s (ξ j))
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Set.Icc σ_min σ_max) (T : ℕ)
    (hΔ_ge : TauCeti.moreauEnvelope
        (compositeObj
          (gaussianSmoothedFun μ
            (Optimization.expectedObjective
              (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure Ξ) F id))
          (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)))
        ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ σ₀ - φ_min ≤ Δ) :
    let Q : Measure Ξ := (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure Ξ)
    let P : Measure ((ℕ → ℝ) × (ℕ → Ξ)) :=
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian ℝ)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
    let U : ℕ → ((ℕ → ℝ) × (ℕ → Ξ)) → ℝ := fun t ω ↦ ω.1 t
    let ξ_proc : ℕ → ((ℕ → ℝ) × (ℕ → Ξ)) → Ξ := fun t ω ↦ ω.2 t
    let r : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)
    let C : Ξ → ℝ := fun _ ↦ (L : ℝ)
    let γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
    let α : ℝ≥0 := zProxSGConstStep 1 ρ Δ (L : ℝ) T
    let P_out := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
    let σ_out : ((ℕ → ℝ) × (ℕ → Ξ)) × ℕ → ℝ :=
      fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc p.2 p.1
    let fμ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ_proc 0))
    let σhat_out : ((ℕ → ℝ) × (ℕ → Ξ)) × ℕ → ℝ :=
      fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (σ_out p)
    let M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
      ((L : ℝ) * Real.sqrt ((Δ * ρ * 3) / ((T : ℝ) + 1)))
    IsProbabilityMeasure P ∧
      IsStochasticWeaklyConvex P F (ξ_proc 0) ρ C ∧
      IsZProxSGProcess P F r ρ C U ξ_proc ∧
      compositeObj (Optimization.expectedObjective P F (ξ_proc 0)) r =
        empiricalTuningObj F ξ σ_min σ_max ∧
      (∀ t ω, zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc t ω ∈ Set.Icc σ_min σ_max) ∧
      (∀ p, σhat_out p ∈ Set.Icc σ_min σ_max) ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope (empiricalTuningObj F ξ σ_min σ_max) γ)
        (σhat_out p)‖ ∂P_out ≤
        2 * Real.sqrt M + (2 * ρ) * Real.sqrt ((2 * μ * (L : ℝ)) / ρ) ∧
      ∫ p, ‖∇ (TauCeti.moreauEnvelope (empiricalTuningObj F ξ σ_min σ_max) γ)
        (σhat_out p)‖ ^ 2 ∂P_out ≤ 4 * (M + 4 * ρ * μ * (L : ℝ)) := by
  dsimp only
  set Q : Measure Ξ := (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure Ξ)
  have hm_pos : 0 < m := NeZero.pos m
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  set P : Measure ((ℕ → ℝ) × (ℕ → Ξ)) :=
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian ℝ)).prod (Measure.infinitePi (fun _ : ℕ ↦ Q))
  set U : ℕ → ((ℕ → ℝ) × (ℕ → Ξ)) → ℝ := fun t ω ↦ ω.1 t
  set ξ_proc : ℕ → ((ℕ → ℝ) × (ℕ → Ξ)) → Ξ := fun t ω ↦ ω.2 t
  set r : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)
  set C : Ξ → ℝ := fun _ ↦ (L : ℝ)
  set γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
  set α : ℝ≥0 := zProxSGConstStep 1 ρ Δ (L : ℝ) T
  set P_out := P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)
  set σ_out : ((ℕ → ℝ) × (ℕ → Ξ)) × ℕ → ℝ :=
    fun p ↦ zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc p.2 p.1
  set fμ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ_proc 0))
  set σhat_out : ((ℕ → ℝ) × (ℕ → Ξ)) × ℕ → ℝ :=
    fun p ↦ TauCeti.proximalMap (compositeObj fμ r) γ (σ_out p)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hmξ : ∀ t : ℕ, Measurable (ξ_proc t) := fun t ↦ (measurable_pi_apply t).comp measurable_snd
  have hξ_map : ∀ t : ℕ, P.map (ξ_proc t) = Q := fun t ↦ map_snd_infinitePi_prod t
  have hF_slice : ∀ s : ℝ, Measurable (F s) := fun s ↦
    hF_meas.comp (measurable_const.prodMk measurable_id)
  have hexp_eq : Optimization.expectedObjective P F (ξ_proc 0) =
      Optimization.expectedObjective Q F id :=
    expectedObjective_congr_map hF_slice measurable_id.aemeasurable (hmξ 0).aemeasurable
      (by simpa only [Measure.map_id] using hξ_map 0)
  have hexp_sum : ∀ s : ℝ, Optimization.expectedObjective P F (ξ_proc 0) s =
      (m : ℝ)⁻¹ * ∑ j : Fin m, F s (ξ j) := by
    intro s; rw [hexp_eq, Optimization.expectedObjective_apply]
    dsimp only [Q, id_eq]
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (hF_slice s).stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
  have hcomp_eq : compositeObj (Optimization.expectedObjective P F (ξ_proc 0)) r =
      empiricalTuningObj F ξ σ_min σ_max := by
    rw [hexp_eq]
    exact (empiricalTuningObj_eq_expectedObj_uniform F ξ σ_min σ_max hF_slice).symm
  have hwc : IsWeaklyConvex ρ (Optimization.expectedObjective P F (ξ_proc 0)) := by
    rw [show Optimization.expectedObjective P F (ξ_proc 0) =
        fun s : ℝ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, F s (ξ j) from funext hexp_sum, isWeaklyConvex_iff]
    have hsum : ConvexOn ℝ Set.univ (fun s : ℝ ↦ ∑ j : Fin m, (F s (ξ j) + (ρ / 2) * ‖s‖ ^ 2)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ (isWeaklyConvex_iff.1 (hF_wc j)).2
        (mem_univ x) (mem_univ y) ha hb hab
    convert hsum.smul (inv_nonneg.2 (Nat.cast_nonneg m)) using 1
    ext s; simp only [smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    field_simp [hm_ne]
  have h_ae_mem : ∀ᵐ z ∂Q, ∃ j : Fin m, z = ξ j := by
    rw [ae_iff, show {z : Ξ | ¬ ∃ j : Fin m, z = ξ j} = (Set.range ξ)ᶜ by ext z; simp [eq_comm]]
    dsimp only [Q]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      (Set.finite_range ξ).measurableSet.compl]
    simp
  have h_ae_P : ∀ᵐ ω ∂P, ∃ j : Fin m, ξ_proc 0 ω = ξ j :=
    ae_of_ae_map (hmξ 0).aemeasurable (hξ_map 0 ▸ h_ae_mem)
  have hF_lp : ∀ s : ℝ, MemLp (fun ω ↦ F s (ξ_proc 0 ω)) 2 P := fun s ↦ by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j : Fin m, |F s (ξ j)| ≤ B :=
      ⟨Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ |F s (ξ j)|),
        fun j ↦ Finset.le_sup' (fun k : Fin m ↦ |F s (ξ k)|) (Finset.mem_univ j)⟩
    refine MemLp.of_bound (hF_slice s |>.comp (hmξ 0)).aestronglyMeasurable B
      (h_ae_P.mono fun ω ⟨j, hj⟩ ↦ by rw [Real.norm_eq_abs, hj]; exact hB j)
  have hswc : IsStochasticWeaklyConvex P F (ξ_proc 0) ρ C :=
    ⟨hF_meas, (hmξ 0).aemeasurable, hF_lp, hρ.le, hwc, memLp_const (L : ℝ),
      (hξ_map 0).symm ▸ (h_ae_mem.mono fun z ⟨j, hj⟩ x₁ x₂ ↦ by
        rw [hj]; simpa [Real.dist_eq, C] using (hF_lip j).dist_le_mul x₁ x₂)⟩
  have hC_sq : ∫ ω, C (ξ_proc 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2 := by simp [C]
  have hr_ccp : IsClosedConvexProper r := isClosedConvexProper_charIndicator_Icc hσ
  have hproc : IsZProxSGProcess P F r ρ C U ξ_proc := isZProxSGProcess_infinitePi hswc hr_ccp
  have hmin : ∀ y : ℝ, (φ_min : EReal) ≤
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ_proc 0))) r y :=
    fun y ↦ by
    by_cases hy : y ∈ Set.Icc σ_min σ_max
    · rw [compositeObj_apply, show r y = (0 : EReal) from
        VariationalAnalysis.charIndicator_of_mem hy, add_zero, EReal.coe_le_coe_iff,
        gaussianSmoothedFun_apply]
      have hconst : (∫ _ : ℝ, φ_min ∂stdGaussian ℝ) = φ_min := by
        simp [integral_const, probReal_univ]
      have hf_lip := lipschitzWith_expectedObj_of_sq_le hswc hC_sq
      have hint_s : Integrable
          (fun u : ℝ ↦ Optimization.expectedObjective P F (ξ_proc 0) (y + μ • u))
          (stdGaussian ℝ) := integrable_comp_add_smul_stdGaussian hf_lip μ y
      calc φ_min = ∫ _ : ℝ, φ_min ∂stdGaussian ℝ := hconst.symm
        _ ≤ ∫ u : ℝ, Optimization.expectedObjective P F (ξ_proc 0) (y + μ • u) ∂stdGaussian ℝ := by
            refine integral_mono (integrable_const φ_min) hint_s fun u ↦ ?_
            rw [hexp_sum]
            have hle_sum : (m : ℝ) * φ_min ≤ ∑ j : Fin m, F (y + μ • u) (ξ j) := by
              have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ ↦
                hF_min j (y + μ • u)
              simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
            calc φ_min = (m : ℝ)⁻¹ * ((m : ℝ) * φ_min) := by field_simp [hm_ne]
              _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, F (y + μ • u) (ξ j) :=
                  mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.2 (Nat.cast_nonneg m))
    · rw [compositeObj_apply, show r y = ⊤ from VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.coe_add_top]; exact le_top
  have hα_pos : 0 < α := zProxSGConstStep_pos Nat.one_pos hρ hΔ hL_pos T
  have hiter_mem : ∀ t ω,
      zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc t ω ∈ Set.Icc σ_min σ_max := by
    intro t
    induction t with
    | zero => intro ω; simpa [zProxSGIterate_zero] using hσ₀
    | succ t _ =>
        intro ω; rw [zProxSGIterate_succ, zProxSGStep_apply]
        have hnt := TauCeti.apply_proximalMap_ne_top hr_ccp.isProper hr_ccp.convex_epigraph
          hr_ccp.lowerSemicontinuous hα_pos
          (zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc t ω -
            (α : ℝ) • zProxSGEst F μ (zProxSGIterate F r μ (fun _ ↦ α) σ₀ U ξ_proc t ω)
              (U t ω) (ξ_proc t ω))
        by_contra hnot; exact hnt (VariationalAnalysis.charIndicator_of_notMem hnot)
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 (by positivity : 0 < 2 * ρ))
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    change 0 < 1 - ρ * (2 * ρ)⁻¹
    have : ρ * (2 * ρ)⁻¹ = 1 / 2 := by field_simp [hρ.ne']
    linarith
  have hf_lip : LipschitzWith L (Optimization.expectedObjective P F (ξ_proc 0)) :=
    lipschitzWith_expectedObj_of_sq_le hswc hC_sq
  have hfμ_wc : IsWeaklyConvex ρ fμ := hswc.isWeaklyConvex_gaussianSmoothedFun hf_lip μ
  have hfμ_cont : Continuous fμ := (hswc.contDiff_gaussianSmoothedFun_expectedObj hμ).continuous
  have hσhat_mem : ∀ p, σhat_out p ∈ Set.Icc σ_min σ_max := fun p ↦
    proximalMap_compositeObj_charIndicator_mem hfμ_wc hfμ_cont.lowerSemicontinuous
      (Set.nonempty_Icc.2 hσ) isClosed_Icc (convex_Icc σ_min σ_max) hγ_pos hργ (σ_out p)
  have hΔ_ge' : TauCeti.moreauEnvelope (compositeObj fμ r) γ σ₀ - φ_min ≤ Δ := by
    simpa only [fμ, hexp_eq, r] using hΔ_ge
  have hrate := hproc.integral_norm_grad_moreauEnvelope_surrogate_and_orig
    hC_sq hL_pos hμ hρ hΔ hmin σ₀ T hΔ_ge'
  dsimp only at hrate
  rw [Module.finrank_self] at hrate
  set M : ℝ := 8 * max ((Δ * ρ) / ((T : ℝ) + 1))
    ((L : ℝ) * Real.sqrt ((Δ * ρ * 3) / ((T : ℝ) + 1)))
  have hγ_eq : (⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ : ℝ≥0) = γ := rfl
  have hr1 : ∫ p, ‖∇ (TauCeti.moreauEnvelope (empiricalTuningObj F ξ σ_min σ_max) γ)
      (σhat_out p)‖ ∂P_out ≤
      2 * Real.sqrt M + (2 * ρ) * Real.sqrt ((2 * μ * (L : ℝ)) / ρ) := by
    have h1 := hrate.2.2.2.2.1
    rw [hcomp_eq, hγ_eq] at h1
    simpa only [Nat.cast_one, Real.sqrt_one, mul_one, show (1 : ℝ) + 2 = 3 by norm_num] using h1
  have hr2 : ∫ p, ‖∇ (TauCeti.moreauEnvelope (empiricalTuningObj F ξ σ_min σ_max) γ)
      (σhat_out p)‖ ^ 2 ∂P_out ≤ 4 * (M + 4 * ρ * μ * (L : ℝ)) := by
    have h2 := hrate.2.2.2.2.2
    rw [hcomp_eq, hγ_eq] at h2
    simpa only [Nat.cast_one, Real.sqrt_one, mul_one, show (1 : ℝ) + 2 = 3 by norm_num] using h2
  exact ⟨hP_prob, hswc, hproc, hcomp_eq, hiter_mem, hσhat_mem, hr1, hr2⟩

end PhaseRetrievalEndToEnd

end Papers.arxiv_2205_01633
