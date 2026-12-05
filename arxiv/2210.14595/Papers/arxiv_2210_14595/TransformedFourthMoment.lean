module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2210_14595.RenewalMoments

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Uniform Fourth-Moment Bound for the Transformed State Sequence

This module establishes $L^4$ integrability of the switched and transformed state trajectories
and proves the uniform fourth-moment bound `transformedState_fourth_moment_bound` for the
renewal-indexed transformed state $\tilde{x}_j = x_{i(j)}$ (`proof_opt.tex`, Lemmas 3 and 6).

## Main declarations

- `Papers.«arxiv-2210.14595».memLp_switchedState_four`: $L^4$ membership of $x_k$.
- `Papers.«arxiv-2210.14595».memLp_transformedState_four`: $L^4$ membership of $\tilde{x}_j$.
- `Papers.«arxiv-2210.14595».transformedState_fourth_moment_bound`: uniform fourth-moment bound
  $\mathbb{E}[\|\tilde{x}_j\|_P^4] \le \frac{6\rho c_2^2 + (1-\rho)c_4}{(1-\rho)(1-\rho^2)}$
  (Lemmas 3 and 6).

## Source correspondence

- `proof_opt.tex` (`\label{lemma:EV2}`,
  `\label{lemma:EV2_heavytail}`, lines 33–90, 208–224): `transformedState_fourth_moment_bound`.

## Formalization notes

None in the results proved here; `transformedState_fourth_moment_bound` makes explicit the
distributional symmetry assumption $w_k \stackrel{d}{=} -w_k$ used in `proof_opt.tex` line 80.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2210_14595

section TransformedFourthMoment

variable {n m : ℕ}

private noncomputable def weightedInnerBilin (P : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) u,
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun r v ↦ by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [inner_add_left]
      map_smul' := fun r u ↦ by ext v; simp [inner_smul_left] }
    (‖CFC.sqrt P‖ ^ 2)
    (fun u v ↦ by
      calc |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) u,
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v⟫_ℝ|
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) u‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)‖ * ‖u‖) *
              (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)‖ * ‖v‖) :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _) (by positivity)
        _ = ‖CFC.sqrt P‖ ^ 2 * ‖u‖ * ‖v‖ := by
            rw [Matrix.l2_opNorm_toEuclideanCLM]; ring)

private lemma weightedInnerBilin_apply (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInnerBilin P u v =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) u,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v⟫_ℝ := rfl

private lemma posDefVecNorm_add_sq_eq (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P (u + v) ^ 2 =
      posDefVecNorm P u ^ 2 + 2 * weightedInnerBilin P u v + posDefVecNorm P v ^ 2 := by
  rw [posDefVecNorm_def, posDefVecNorm_def, posDefVecNorm_def, weightedInnerBilin_apply,
    map_add, norm_add_sq_real]

private lemma weightedInnerBilin_sq_le (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInnerBilin P u v ^ 2 ≤ posDefVecNorm P u ^ 2 * posDefVecNorm P v ^ 2 := by
  rw [weightedInnerBilin_apply, posDefVecNorm_def, posDefVecNorm_def]
  have hcs := abs_real_inner_le_norm
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) u)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rwa [sq_abs, mul_pow] at hsq

private lemma integrable_cubic_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Matrix (Fin n) (Fin n) ℝ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY4 : MemLp Y 4 μ) :
    Integrable (fun ω ↦ posDefVecNorm P (Y ω) ^ 2 • Y ω) μ := by
  have hnorm4 : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) μ := by
    have hr := hY4.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [ENNReal.toReal_ofNat] using hr
  have hmeas : AEStronglyMeasurable (fun ω ↦ posDefVecNorm P (Y ω) ^ 2 • Y ω) μ := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P y ^ 2 • y) :=
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm).pow 2).smul continuous_id
    exact (hcont.measurable.comp_aemeasurable hY4.aemeasurable).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hnorm4 |>.const_mul (‖CFC.sqrt P‖ ^ 2)).mono'
    hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (posDefVecNorm P (Y ω)))]
  have hy3 : ‖Y ω‖ ^ 3 ≤ 1 + ‖Y ω‖ ^ 4 := by
    rcases le_or_gt ‖Y ω‖ 1 with h1 | h1
    · have : ‖Y ω‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3
      linarith [pow_nonneg (norm_nonneg (Y ω)) 4]
    · have : ‖Y ω‖ ^ 3 ≤ ‖Y ω‖ ^ 4 := by
        calc ‖Y ω‖ ^ 3 = ‖Y ω‖ ^ 3 * 1 := by ring
          _ ≤ ‖Y ω‖ ^ 3 * ‖Y ω‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)
          _ = ‖Y ω‖ ^ 4 := by ring
      linarith
  calc posDefVecNorm P (Y ω) ^ 2 * ‖Y ω‖
      ≤ (‖CFC.sqrt P‖ * ‖Y ω‖) ^ 2 * ‖Y ω‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (posDefVecNorm_nonneg P (Y ω))
            (posDefVecNorm_le_sqrt_opNorm_mul P (Y ω)) 2)
          (norm_nonneg (Y ω))
    _ = ‖CFC.sqrt P‖ ^ 2 * ‖Y ω‖ ^ 3 := by ring
    _ ≤ ‖CFC.sqrt P‖ ^ 2 * (1 + ‖Y ω‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hy3 (sq_nonneg _)

private lemma integral_cubic_symm_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Matrix (Fin n) (Fin n) ℝ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY4 : MemLp Y 4 μ)
    (hY_symm : μ.map (fun ω ↦ -Y ω) = μ.map Y) :
    ∫ ω, posDefVecNorm P (Y ω) ^ 2 • Y ω ∂μ = 0 := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ posDefVecNorm P y ^ 2 • y
  have hg_cont : Continuous g :=
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm).pow 2).smul continuous_id
  have hg_neg : ∀ y, g (-y) = -g y := fun y ↦ by
    simp [g, posDefVecNorm_neg, smul_neg]
  have hmap1 : ∫ ω, g (Y ω) ∂μ = ∫ y, g y ∂(μ.map Y) :=
    (integral_map hY4.aemeasurable hg_cont.aestronglyMeasurable).symm
  have hmap2 : ∫ ω, g (-Y ω) ∂μ = ∫ y, g y ∂(μ.map (fun ω ↦ -Y ω)) :=
    (integral_map (measurable_neg.comp_aemeasurable hY4.aemeasurable)
      hg_cont.aestronglyMeasurable).symm
  have hneg_int : ∫ ω, g (-Y ω) ∂μ = -∫ ω, g (Y ω) ∂μ := by
    simp_rw [hg_neg]
    exact integral_neg (fun ω ↦ g (Y ω))
  have heq : (∫ ω, g (Y ω) ∂μ) = -∫ ω, g (Y ω) ∂μ := calc
    ∫ ω, g (Y ω) ∂μ = ∫ y, g y ∂(μ.map Y) := hmap1
    _ = ∫ y, g y ∂(μ.map fun ω ↦ -Y ω) := by rw [hY_symm]
    _ = ∫ ω, g (-Y ω) ∂μ := hmap2.symm
    _ = -∫ ω, g (Y ω) ∂μ := hneg_int
  have h2 : (2 : ℝ) • ∫ ω, g (Y ω) ∂μ = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp heq
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `MemLp` of order `4` for the switched state sequence $x_k$. -/
theorem memLp_switchedState_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (k : ℕ) :
    MemLp (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) 4 μ := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  have hx_meas : ∀ j, Measurable (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j) :=
    fun j ↦ (measurable_switchedState A B K₁ K₀ M t j).comp hw_path
  have hu_meas : ∀ j, Measurable (fun ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) j) :=
    fun j ↦ (measurable_switchedInput A B K₁ K₀ M t j).comp hw_path
  have hdiff_mem : ∀ j, MemLp (fun ω ↦
      switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) j -
        Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j)) 4 μ := by
    intro j
    refine MemLp.of_bound
      ((hu_meas j).sub ((measurable_toEuclideanLin K₀).comp (hx_meas j))).aestronglyMeasurable
      (max M 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hM : 0 ≤ M
    · exact (switchStep_diff_norm_le K₁ K₀ hM t _ _).trans (le_max_left M 0)
    · rw [not_le] at hM
      change ‖(switchStep K₁ K₀ M t
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j)
          (switchedCounter A B K₁ K₀ M t (fun s ↦ w s ω) j)).1 -
          Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j)‖ ≤ max M 0
      rw [switchStep_def]
      split_ifs with hξ hx
      · simp [le_max_right M 0]
      · simp [le_max_right M 0]
      · rw [not_le] at hx
        linarith [norm_nonneg (Matrix.toEuclideanLin (K₁ - K₀)
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j))]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : MemLp (fun ω ↦ (Matrix.toEuclideanLin (A + B * K₀)).toContinuousLinearMap
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) 4 μ :=
      (Matrix.toEuclideanLin (A + B * K₀)).toContinuousLinearMap.comp_memLp' ih
    have h2 : MemLp (fun ω ↦ (Matrix.toEuclideanLin B).toContinuousLinearMap
        (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k -
          Matrix.toEuclideanLin K₀
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k))) 4 μ :=
      (Matrix.toEuclideanLin B).toContinuousLinearMap.comp_memLp' (hdiff_mem k)
    have heq : (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1)) =
        fun ω ↦ (Matrix.toEuclideanLin (A + B * K₀)).toContinuousLinearMap
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) +
          (Matrix.toEuclideanLin B).toContinuousLinearMap
            (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k -
              Matrix.toEuclideanLin K₀
                (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) +
          w k ω := by
      ext ω
      rw [switchedState_succ_eq_K₀_add]
      rfl
    rw [heq]
    exact (h1.add h2).add (hw_mem4 k)

/-- `MemLp` of order `4` for the transformed state sequence $\tilde{x}_j$. -/
theorem memLp_transformedState_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (j : ℕ) :
    MemLp (fun ω ↦ transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) 4 μ := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) μ :=
    ((measurable_transformedState A B K₁ K₀ M t j).comp hw_path).aestronglyMeasurable
  have hsum_mem : MemLp (fun ω ↦ ∑ k ∈ Finset.range (j * (t + 1) + 1),
      ‖switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k‖) 4 μ :=
    memLp_finsetSum _ fun k _ ↦ (memLp_switchedState_four A B K₁ K₀ M t hw_meas hw_mem4 k).norm
  refine hsum_mem.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hle_idx : renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j ∈
      Finset.range (j * (t + 1) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (renewalIndex_le_mul_succ A B K₁ K₀ M t (fun s ↦ w s ω) j))
  rw [transformedState_def]
  exact Finset.single_le_sum (f := fun k ↦ ‖switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k‖)
    (fun k _ ↦ norm_nonneg _) hle_idx

private lemma integral_renewal_bilin_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) {t : ℕ}
    (ht : 1 ≤ t) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (r : ℕ)
    (F : Ω → ℝ)
    (X₀ X₁ : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (Y₀ Y₁ : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (hX₀_meas : ∀ k, Measurable (X₀ k)) (hX₁_meas : ∀ k, Measurable (X₁ k))
    (hY₀_meas : ∀ k, Measurable (Y₀ k)) (hY₁_meas : ∀ k, Measurable (Y₁ k))
    (hX₀_congr : ∀ k u₁ u₂, (∀ q < k, u₁ q = u₂ q) →
      renewalNoFallbackPred A B K₁ K₀ M t r k u₁ → X₀ k u₁ = X₀ k u₂)
    (hX₁_congr : ∀ k u₁ u₂, (∀ q < k, u₁ q = u₂ q) →
      renewalFallbackPred A B K₁ K₀ M t r k u₁ → X₁ k u₁ = X₁ k u₂)
    (hY₀_congr : ∀ k u₁ u₂, (∀ q ∈ Finset.Ico k (k + 1), u₁ q = u₂ q) → Y₀ k u₁ = Y₀ k u₂)
    (hY₁_congr : ∀ k u₁ u₂, (∀ q ∈ Finset.Ico k (k + t), u₁ q = u₂ q) → Y₁ k u₁ = Y₁ k u₂)
    (hX₀_int : ∀ k, Integrable (fun ω ↦
      ({u | renewalNoFallbackPred A B K₁ K₀ M t r k u}.indicator (X₀ k)) (fun s ↦ w s ω)) μ)
    (hX₁_int : ∀ k, Integrable (fun ω ↦
      ({u | renewalFallbackPred A B K₁ K₀ M t r k u}.indicator (X₁ k)) (fun s ↦ w s ω)) μ)
    (hY₀_int : ∀ k, Integrable (fun ω ↦ Y₀ k (fun s ↦ w s ω)) μ)
    (hY₁_int : ∀ k, Integrable (fun ω ↦ Y₁ k (fun s ↦ w s ω)) μ)
    (hY₀_mean : ∀ k, ∫ ω, Y₀ k (fun s ↦ w s ω) ∂μ = 0)
    (hY₁_mean : ∀ k, ∫ ω, Y₁ k (fun s ↦ w s ω) ∂μ = 0)
    (hF_no : ∀ ω k, renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      F ω = weightedInnerBilin P (X₀ k (fun s ↦ w s ω)) (Y₀ k (fun s ↦ w s ω)))
    (hF_fb : ∀ ω k, renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      F ω = weightedInnerBilin P (X₁ k (fun s ↦ w s ω)) (Y₁ k (fun s ↦ w s ω))) :
    ∫ ω, F ω ∂μ = 0 := by
  classical
  let N : ℕ := r * (t + 1) + 1
  let X₀' : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    if renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) then
      X₀ k (fun s ↦ w s ω) else 0
  let X₁' : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    if renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) then
      X₁ k (fun s ↦ w s ω) else 0
  have hX₀_int' : ∀ k, Integrable (X₀' k) μ := fun k ↦ by
    simpa only [X₀', Set.indicator_apply, Set.mem_ofPred_eq] using hX₀_int k
  have hX₁_int' : ∀ k, Integrable (X₁' k) μ := fun k ↦ by
    simpa only [X₁', Set.indicator_apply, Set.mem_ofPred_eq] using hX₁_int k
  have hsum_pt : F = fun ω ↦ ∑ k ∈ Finset.range N,
      (weightedInnerBilin P (X₀' k ω) (Y₀ k (fun s ↦ w s ω)) +
        weightedInnerBilin P (X₁' k ω) (Y₁ k (fun s ↦ w s ω))) := by
    ext ω
    let k₀ := renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) r
    have hk₀_mem : k₀ ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ r))
    symm
    rw [Finset.sum_eq_single k₀]
    · by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖ < M
      · have hp0 : renewalNoFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := ⟨rfl, hlt⟩
        have hp1 : ¬renewalFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := fun h ↦ h.2 hlt
        simp only [X₀', X₁', ite_eq_left hp0, ite_eq_right hp1, map_zero, zero_apply, add_zero]
        exact (hF_no ω k₀ hp0).symm
      · have hp0 : ¬renewalNoFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := fun h ↦ hlt h.2
        have hp1 : renewalFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := ⟨rfl, hlt⟩
        simp only [X₀', X₁', ite_eq_right hp0, ite_eq_left hp1, map_zero, zero_apply, zero_add]
        exact (hF_fb ω k₀ hp1).symm
    · intro k _ hne
      have hp0 : ¬renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) := fun h ↦ hne h.1.symm
      have hp1 : ¬renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) := fun h ↦ hne h.1.symm
      simp only [X₀', X₁', ite_eq_right hp0, ite_eq_right hp1, map_zero, zero_apply, add_zero]
    · intro hnot; exact (hnot hk₀_mem).elim
  have hi0 : ∀ k, IndepFun (X₀' k) (fun ω ↦ Y₀ k (fun s ↦ w s ω)) μ := fun k ↦ by
    simpa [X₀'] using indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep r k (k + 1) false
      (hX₀_meas k) (hX₀_congr k) (hY₀_meas k) (hY₀_congr k) 0
  have hi1 : ∀ k, IndepFun (X₁' k) (fun ω ↦ Y₁ k (fun s ↦ w s ω)) μ := fun k ↦ by
    simpa [X₁'] using indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep r k (k + t) true
      (hX₁_meas k) (hX₁_congr k) (hY₁_meas k) (hY₁_congr k) 0
  have hterm_int : ∀ k ∈ Finset.range N,
      Integrable (fun ω ↦ weightedInnerBilin P (X₀' k ω) (Y₀ k (fun s ↦ w s ω)) +
        weightedInnerBilin P (X₁' k ω) (Y₁ k (fun s ↦ w s ω))) μ := fun k _ ↦
    ((hi0 k).integrable_bilin (hX₀_int' k) (hY₀_int k) (weightedInnerBilin P)).add
      ((hi1 k).integrable_bilin (hX₁_int' k) (hY₁_int k) (weightedInnerBilin P))
  rw [hsum_pt, integral_finsetSum _ hterm_int]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_add
    ((hi0 k).integrable_bilin (hX₀_int' k) (hY₀_int k) (weightedInnerBilin P))
    ((hi1 k).integrable_bilin (hX₁_int' k) (hY₁_int k) (weightedInnerBilin P)),
    (hi0 k).integral_bilin (hX₀_int' k) (hY₀_int k) (weightedInnerBilin P),
    (hi1 k).integral_bilin (hX₁_int' k) (hY₁_int k) (weightedInnerBilin P),
    hY₀_mean k, hY₁_mean k, map_zero, map_zero, add_zero]

private lemma integral_renewal_nonneg_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (r : ℕ)
    (G H : Ω → ℝ)
    (φ : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → ℝ)
    (ψ₀ ψ₁ : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → ℝ)
    (hφ_meas : ∀ k, Measurable (φ k)) (hψ₀_meas : ∀ k, Measurable (ψ₀ k))
    (hψ₁_meas : ∀ k, Measurable (ψ₁ k))
    (hφ_congr : ∀ k u₁ u₂, (∀ q < k, u₁ q = u₂ q) → φ k u₁ = φ k u₂)
    (hψ₀_congr : ∀ k u₁ u₂, (∀ q ∈ Finset.Ico k (k + 1), u₁ q = u₂ q) → ψ₀ k u₁ = ψ₀ k u₂)
    (hψ₁_congr : ∀ k u₁ u₂, (∀ q ∈ Finset.Ico k (k + t), u₁ q = u₂ q) → ψ₁ k u₁ = ψ₁ k u₂)
    (hφ_nn : ∀ k u, 0 ≤ φ k u)
    (hφ_int : ∀ k, Integrable (fun ω ↦ φ k (fun s ↦ w s ω)) μ)
    (hψ₀_int : ∀ k, Integrable (fun ω ↦ ψ₀ k (fun s ↦ w s ω)) μ)
    (hψ₁_int : ∀ k, Integrable (fun ω ↦ ψ₁ k (fun s ↦ w s ω)) μ)
    {C : ℝ} (hψ₀_le : ∀ k, ∫ ω, ψ₀ k (fun s ↦ w s ω) ∂μ ≤ C)
    (hψ₁_le : ∀ k, ∫ ω, ψ₁ k (fun s ↦ w s ω) ∂μ ≤ C)
    (hG_eq : ∀ ω, G ω = φ (renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) r) (fun s ↦ w s ω))
    (hGH_no : ∀ ω k, renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      G ω * H ω = φ k (fun s ↦ w s ω) * ψ₀ k (fun s ↦ w s ω))
    (hGH_fb : ∀ ω k, renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      G ω * H ω = φ k (fun s ↦ w s ω) * ψ₁ k (fun s ↦ w s ω)) :
    ∫ ω, G ω * H ω ∂μ ≤ C * ∫ ω, G ω ∂μ := by
  classical
  let N : ℕ := r * (t + 1) + 1
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let φ₀ : ℕ → Ω → ℝ := fun k ω ↦
    if renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) then φ k (fun s ↦ w s ω) else 0
  let φ₁ : ℕ → Ω → ℝ := fun k ω ↦
    if renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) then φ k (fun s ↦ w s ω) else 0
  have hφ₀_meas : ∀ k, Measurable (fun u ↦
      if renewalNoFallbackPred A B K₁ K₀ M t r k u then φ k u else 0) := fun k ↦
    Measurable.ite (measurableSet_renewalNoFallbackPred A B K₁ K₀ M t r k)
      (hφ_meas k) measurable_const
  have hφ₁_meas : ∀ k, Measurable (fun u ↦
      if renewalFallbackPred A B K₁ K₀ M t r k u then φ k u else 0) := fun k ↦
    Measurable.ite (measurableSet_renewalFallbackPred A B K₁ K₀ M t r k)
      (hφ_meas k) measurable_const
  have hφ₀_int : ∀ k, Integrable (φ₀ k) μ := fun k ↦
    (hφ_int k).mono' ((hφ₀_meas k).comp hw_path).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [φ₀]
        split_ifs
        · rw [abs_of_nonneg (hφ_nn k _)]
        · simpa using hφ_nn k (fun s ↦ w s ω))
  have hφ₁_int : ∀ k, Integrable (φ₁ k) μ := fun k ↦
    (hφ_int k).mono' ((hφ₁_meas k).comp hw_path).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [φ₁]
        split_ifs
        · rw [abs_of_nonneg (hφ_nn k _)]
        · simpa using hφ_nn k (fun s ↦ w s ω))
  have hsum_G : G = fun ω ↦ ∑ k ∈ Finset.range N, (φ₀ k ω + φ₁ k ω) := by
    ext ω
    let k₀ := renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) r
    have hk₀_mem : k₀ ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ r))
    symm
    rw [Finset.sum_eq_single k₀]
    · by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖ < M
      · have hp0 : renewalNoFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := ⟨rfl, hlt⟩
        have hp1 : ¬renewalFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := fun h ↦ h.2 hlt
        simp [φ₀, φ₁, hp0, hp1, hG_eq ω, k₀]
      · have hp0 : ¬renewalNoFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := fun h ↦ hlt h.2
        have hp1 : renewalFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := ⟨rfl, hlt⟩
        simp [φ₀, φ₁, hp0, hp1, hG_eq ω, k₀]
    · intro k _ hne
      have hp0 : ¬renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) := fun h ↦ hne h.1.symm
      have hp1 : ¬renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) := fun h ↦ hne h.1.symm
      simp [φ₀, φ₁, hp0, hp1]
    · intro hnot; exact (hnot hk₀_mem).elim
  have hsum_GH : (fun ω ↦ G ω * H ω) = fun ω ↦ ∑ k ∈ Finset.range N,
      (φ₀ k ω * ψ₀ k (fun s ↦ w s ω) + φ₁ k ω * ψ₁ k (fun s ↦ w s ω)) := by
    ext ω
    let k₀ := renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) r
    have hk₀_mem : k₀ ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ r))
    symm
    rw [Finset.sum_eq_single k₀]
    · by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖ < M
      · have hp0 : renewalNoFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := ⟨rfl, hlt⟩
        have hp1 : ¬renewalFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := fun h ↦ h.2 hlt
        simp only [φ₀, φ₁, ite_eq_left hp0, ite_eq_right hp1, zero_mul, add_zero]
        exact (hGH_no ω k₀ hp0).symm
      · have hp0 : ¬renewalNoFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := fun h ↦ hlt h.2
        have hp1 : renewalFallbackPred A B K₁ K₀ M t r k₀ (fun s ↦ w s ω) := ⟨rfl, hlt⟩
        simp only [φ₀, φ₁, ite_eq_right hp0, ite_eq_left hp1, zero_mul, zero_add]
        exact (hGH_fb ω k₀ hp1).symm
    · intro k _ hne
      have hp0 : ¬renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) := fun h ↦ hne h.1.symm
      have hp1 : ¬renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) := fun h ↦ hne h.1.symm
      simp [φ₀, φ₁, hp0, hp1]
    · intro hnot; exact (hnot hk₀_mem).elim
  have hi0 : ∀ k, IndepFun (φ₀ k) (fun ω ↦ ψ₀ k (fun s ↦ w s ω)) μ := fun k ↦ by
    simpa [φ₀] using indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep r k (k + 1) false
      (hφ_meas k) (fun u₁ u₂ hu _ ↦ hφ_congr k u₁ u₂ hu) (hψ₀_meas k) (hψ₀_congr k) 0
  have hi1 : ∀ k, IndepFun (φ₁ k) (fun ω ↦ ψ₁ k (fun s ↦ w s ω)) μ := fun k ↦ by
    simpa [φ₁] using indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep r k (k + t) true
      (hφ_meas k) (fun u₁ u₂ hu _ ↦ hφ_congr k u₁ u₂ hu) (hψ₁_meas k) (hψ₁_congr k) 0
  have hterm_int : ∀ k ∈ Finset.range N,
      Integrable (fun ω ↦ φ₀ k ω * ψ₀ k (fun s ↦ w s ω) + φ₁ k ω * ψ₁ k (fun s ↦ w s ω)) μ :=
    fun k _ ↦ ((hi0 k).integrable_mul (hφ₀_int k) (hψ₀_int k)).add
      ((hi1 k).integrable_mul (hφ₁_int k) (hψ₁_int k))
  have hsum_int_G : ∑ k ∈ Finset.range N, ((∫ ω, φ₀ k ω ∂μ) + ∫ ω, φ₁ k ω ∂μ) = ∫ ω, G ω ∂μ := by
    have h1 : (∫ ω, G ω ∂μ) = ∫ ω, ∑ k ∈ Finset.range N, (φ₀ k ω + φ₁ k ω) ∂μ :=
      congrArg (fun f ↦ ∫ ω, f ω ∂μ) hsum_G
    have hsum_int := integral_finsetSum (Finset.range N) (f := fun k ω ↦ φ₀ k ω + φ₁ k ω)
      fun k _ ↦ (hφ₀_int k).add (hφ₁_int k)
    rw [hsum_int] at h1
    have hterm_eq : ∀ k ∈ Finset.range N,
        ∫ ω, (φ₀ k ω + φ₁ k ω) ∂μ = (∫ ω, φ₀ k ω ∂μ) + ∫ ω, φ₁ k ω ∂μ := fun k _ ↦
      integral_add (hφ₀_int k) (hφ₁_int k)
    rw [Finset.sum_congr rfl hterm_eq] at h1
    exact h1.symm
  rw [hsum_GH, integral_finsetSum _ hterm_int]
  calc ∑ k ∈ Finset.range N,
        ∫ ω, (φ₀ k ω * ψ₀ k (fun s ↦ w s ω) + φ₁ k ω * ψ₁ k (fun s ↦ w s ω)) ∂μ
      = ∑ k ∈ Finset.range N,
          ((∫ ω, φ₀ k ω * ψ₀ k (fun s ↦ w s ω) ∂μ) +
            ∫ ω, φ₁ k ω * ψ₁ k (fun s ↦ w s ω) ∂μ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact integral_add ((hi0 k).integrable_mul (hφ₀_int k) (hψ₀_int k))
            ((hi1 k).integrable_mul (hφ₁_int k) (hψ₁_int k))
    _ = ∑ k ∈ Finset.range N,
          ((∫ ω, φ₀ k ω ∂μ) * (∫ ω, ψ₀ k (fun s ↦ w s ω) ∂μ) +
            (∫ ω, φ₁ k ω ∂μ) * ∫ ω, ψ₁ k (fun s ↦ w s ω) ∂μ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [(hi0 k).integral_fun_mul_eq_mul_integral (hφ₀_int k).aestronglyMeasurable
              (hψ₀_int k).aestronglyMeasurable,
            (hi1 k).integral_fun_mul_eq_mul_integral (hφ₁_int k).aestronglyMeasurable
              (hψ₁_int k).aestronglyMeasurable]
    _ ≤ ∑ k ∈ Finset.range N, ((∫ ω, φ₀ k ω ∂μ) * C + (∫ ω, φ₁ k ω ∂μ) * C) := by
          refine Finset.sum_le_sum fun k _ ↦ add_le_add
            (mul_le_mul_of_nonneg_left (hψ₀_le k)
              (integral_nonneg fun ω ↦ by
                dsimp [φ₀]; split_ifs <;> [exact hφ_nn k _; exact le_rfl]))
            (mul_le_mul_of_nonneg_left (hψ₁_le k)
              (integral_nonneg fun ω ↦ by
                dsimp [φ₁]; split_ifs <;> [exact hφ_nn k _; exact le_rfl]))
    _ = C * ∑ k ∈ Finset.range N, ((∫ ω, φ₀ k ω ∂μ) + ∫ ω, φ₁ k ω ∂μ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = C * ∫ ω, G ω ∂μ := by rw [hsum_int_G]

/-- **Uniform fourth-moment bound for the transformed state sequence** (`proof_opt.tex`,
`\label{lemma:EV2}` and `\label{lemma:EV2_heavytail}`): under common quadratic Lyapunov decay
and symmetric i.i.d. noise,
$$\mathbb{E}[\|\tilde{x}_j\|_P^4] \le
  \frac{6 \rho c_2^2 + (1 - \rho) c_4}{(1 - \rho)(1 - \rho^2)}.$$
-/
theorem transformedState_fourth_moment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (M ρ c₂ c₄ : ℝ) (t : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP : P.PosDef) (hρ : 0 < ρ ∧ ρ < 1) (ht : 1 ≤ t)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ k, Measurable (w k)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_symm : ∀ k, μ.map (fun ω ↦ -w k ω) = μ.map (w k))
    (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄)
    (hw_sq_le : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 2 ∂μ ≤ c₂)
    (hbn_sq_le : ∀ k, ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 2 ∂μ ≤ c₂)
    (hw_four_le : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤ c₄)
    (hbn_four_le : ∀ k, ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 4 ∂μ ≤ c₄)
    (j : ℕ) :
    ∫ ω, posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ∂μ ≤
      (6 * ρ * c₂ ^ 2 + (1 - ρ) * c₄) / ((1 - ρ) * (1 - ρ ^ 2)) := by
  classical
  have hht : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
      ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
    congr 1; norm_num
  obtain ⟨hρ_pos, hρ_lt⟩ := hρ
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  have hmem2_of_4 : ∀ {E : Type} [NormedAddCommGroup E] {f : Ω → E},
      MemLp f 4 μ → MemLp f 2 μ := fun hf ↦ hf.mono_exponent (by norm_num)
  have hbn_mem4 : ∀ k, MemLp (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k t) 4 μ :=
    fun k ↦ memLp_blockNoise A B K₀ hw_mem4 k t
  have hbn_mean : ∀ k, ∫ ω, blockNoise A B K₀ (fun s ↦ w s ω) k t ∂μ = 0 :=
    fun k ↦ integral_blockNoise_eq_zero A B K₀
      (fun s ↦ (hw_mem4 s).integrable (by norm_num)) hw_mean k t
  have hbn_symm : ∀ k, μ.map (fun ω ↦ -blockNoise A B K₀ (fun s ↦ w s ω) k t) =
      μ.map (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k t) :=
    fun k ↦ blockNoise_symm A B K₀ hw_meas hw_indep hw_symm k t
  have hint_norm2 : ∀ {Y : Ω → EuclideanSpace ℝ (Fin n)}, MemLp Y 2 μ →
      Integrable (fun ω ↦ posDefVecNorm P (Y ω) ^ 2) μ := fun hY ↦
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' hY).norm.integrable_sq
  have hint_norm4 : ∀ {Y : Ω → EuclideanSpace ℝ (Fin n)}, MemLp Y 4 μ →
      Integrable (fun ω ↦ posDefVecNorm P (Y ω) ^ 4) μ := by
    intro Y hY
    have h4 : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) (Y ω)) 4 μ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' hY
    have hr := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [posDefVecNorm_def, ENNReal.toReal_ofNat, Real.rpow_ofNat] using hr
  have hx_mem4 : ∀ k, MemLp (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) 4 μ :=
    fun k ↦ memLp_switchedState_four A B K₁ K₀ M t hw_meas hw_mem4 k
  have hxtilde_mem4 : ∀ r, MemLp (fun ω ↦ transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r) 4 μ :=
    fun r ↦ memLp_transformedState_four A B K₁ K₀ M t hw_meas hw_mem4 r
  have hwtilde_mem4 : ∀ r,
      MemLp (fun ω ↦ transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) 4 μ := by
    intro r
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) μ :=
      ((measurable_transformedNoise A B K₁ K₀ M t r).comp hw_path).aestronglyMeasurable
    have hsum_mem : MemLp (fun ω ↦ ∑ k ∈ Finset.range (r * (t + 1) + 1),
        (‖w k ω‖ + ‖blockNoise A B K₀ (fun s ↦ w s ω) k t‖)) 4 μ :=
      memLp_finsetSum _ fun k _ ↦ (hw_mem4 k).norm.add (hbn_mem4 k).norm
    refine hsum_mem.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hle_idx : renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) r ∈
        Finset.range (r * (t + 1) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        (renewalIndex_le_mul_succ A B K₁ K₀ M t (fun s ↦ w s ω) r))
    have hpt : ‖transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r‖ ≤
        ‖w (renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) r) ω‖ +
          ‖blockNoise A B K₀ (fun s ↦ w s ω)
            (renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) r) t‖ := by
      rw [transformedNoise_def]
      split_ifs
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    exact hpt.trans (Finset.single_le_sum
      (f := fun k ↦ ‖w k ω‖ + ‖blockNoise A B K₀ (fun s ↦ w s ω) k t‖)
      (fun k _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hle_idx)
  let y_fn : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun r ω ↦
    Matrix.toEuclideanLin (transformedMat A B K₁ K₀ M t (fun s ↦ w s ω) r)
      (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)
  have hy_mem4 : ∀ r, MemLp (y_fn r) 4 μ := by
    intro r
    let C_A : ℝ := max ‖A + B * K₁‖ ‖(A + B * K₀) ^ t‖
    have hmeas : AEStronglyMeasurable (y_fn r) μ := by
      have hm1 : Measurable (fun ω ↦ Matrix.toEuclideanLin (A + B * K₁)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)) :=
        (measurable_toEuclideanLin (A + B * K₁)).comp
          ((measurable_transformedState A B K₁ K₀ M t r).comp hw_path)
      have hm2 : Measurable (fun ω ↦ Matrix.toEuclideanLin ((A + B * K₀) ^ t)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)) :=
        (measurable_toEuclideanLin ((A + B * K₀) ^ t)).comp
          ((measurable_transformedState A B K₁ K₀ M t r).comp hw_path)
      have hcond : MeasurableSet {ω : Ω |
          ‖Matrix.toEuclideanLin (K₁ - K₀)
            (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖ < M} :=
        measurableSet_lt
          (((continuous_toEuclideanLin (K₁ - K₀)).norm.measurable.comp
            (measurable_transformedState A B K₁ K₀ M t r)).comp hw_path)
          measurable_const
      have heq : y_fn r = fun ω ↦ if ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖ < M then
          Matrix.toEuclideanLin (A + B * K₁)
            (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)
        else
          Matrix.toEuclideanLin ((A + B * K₀) ^ t)
            (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r) := by
        ext ω
        dsimp [y_fn]
        rw [transformedMat_def]
        split_ifs <;> rfl
      rw [heq]
      exact (Measurable.ite hcond hm1 hm2).aestronglyMeasurable
    refine ((hxtilde_mem4 r).norm.const_mul C_A).mono' hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine ((transformedMat A B K₁ K₀ M t (fun s ↦ w s ω) r).l2_opNorm_mulVec _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [transformedMat_def]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hnorm_p_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P y) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm.measurable
  have hbil_mem2 : ∀ r, MemLp (fun ω ↦ weightedInnerBilin P (y_fn r ω)
      (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r)) 2 μ := by
    intro r
    have hmeas : AEStronglyMeasurable (fun ω ↦ weightedInnerBilin P (y_fn r ω)
        (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r)) μ :=
      ((weightedInnerBilin P).continuous₂.measurable.comp_aemeasurable
        ((hy_mem4 r).aemeasurable.prodMk (hwtilde_mem4 r).aemeasurable)).aestronglyMeasurable
    have hmul : MemLp (fun ω ↦ ‖CFC.sqrt P‖ ^ 2 * ‖y_fn r ω‖ *
        ‖transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r‖) 2 μ := by
      have hp : MemLp (fun ω ↦ ‖y_fn r ω‖ *
          ‖transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r‖) 2 μ :=
        (hy_mem4 r).norm.mul (hwtilde_mem4 r).norm
      simpa only [mul_assoc] using hp.const_mul (‖CFC.sqrt P‖ ^ 2)
    refine hmul.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, weightedInnerBilin_apply]
    exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _) (by positivity)).trans_eq <| by
        rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
  let V : ℕ → Ω → ℝ := fun r ω ↦
    posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2
  let η : ℕ → Ω → ℝ := fun r ω ↦
    2 * weightedInnerBilin P (y_fn r ω) (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) +
      posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2
  have hV_mem2 : ∀ r, MemLp (V r) 2 μ := fun r ↦ by
    have h4 : MemLp (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
        (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖) 4 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' (hxtilde_mem4 r)).norm
    have h2 : MemLp (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
        (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖) 2 μ := h4.mul h4
    simpa only [V, posDefVecNorm_def, sq] using h2
  have hwtilde_sq_mem2 : ∀ r,
      MemLp (fun ω ↦ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) 2 μ :=
    fun r ↦ by
    have h4 : MemLp (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
        (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r)‖) 4 μ :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' (hwtilde_mem4 r)).norm
    have h2 : MemLp (fun ω ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
        (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
          (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r)‖) 2 μ := h4.mul h4
    simpa only [posDefVecNorm_def, sq] using h2
  have hη_mem2 : ∀ r, MemLp (η r) 2 μ := fun r ↦
    ((hbil_mem2 r).const_mul 2).add (hwtilde_sq_mem2 r)
  have hy_contr : ∀ r ω, posDefVecNorm P (y_fn r ω) ^ 2 ≤ ρ * V r ω := by
    intro r ω
    dsimp [y_fn, V]
    rw [transformedMat_def]
    split_ifs
    · exact posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP.posSemidef hdec_K₁ _
    · exact posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP.posSemidef hdec_K₀t _
  have hy_fn_no : ∀ ω r k, renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      y_fn r ω = Matrix.toEuclideanLin (A + B * K₁)
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) := by
    intro ω r k ⟨hk, hlt⟩
    dsimp [y_fn]
    rw [transformedMat_def, ite_eq_left hlt, transformedState_def, hk]
  have hy_fn_fb : ∀ ω r k, renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      y_fn r ω = Matrix.toEuclideanLin ((A + B * K₀) ^ t)
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) := by
    intro ω r k ⟨hk, hlt⟩
    dsimp [y_fn]
    rw [transformedMat_def, ite_eq_right hlt, transformedState_def, hk]
  have hwtilde_no : ∀ ω r k, renewalNoFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r = w k ω := by
    intro ω r k ⟨hk, hlt⟩
    rw [transformedNoise_def, ite_eq_left hlt, hk]
  have hwtilde_fb : ∀ ω r k, renewalFallbackPred A B K₁ K₀ M t r k (fun s ↦ w s ω) →
      transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r =
        blockNoise A B K₀ (fun s ↦ w s ω) k t := by
    intro ω r k ⟨hk, hlt⟩
    rw [transformedNoise_def, ite_eq_right hlt, hk]
  have hX_lin_no_int : ∀ (M_mat : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ),
      Integrable (fun ω ↦
        ({u | renewalNoFallbackPred A B K₁ K₀ M t r k u}.indicator
          (fun u ↦ Matrix.toEuclideanLin M_mat (switchedState A B K₁ K₀ M t u k)))
          (fun s ↦ w s ω)) μ := by
    intro M_mat r k
    have hm : Measurable ({u | renewalNoFallbackPred A B K₁ K₀ M t r k u}.indicator
        (fun u ↦ Matrix.toEuclideanLin M_mat (switchedState A B K₁ K₀ M t u k))) :=
      ((measurable_toEuclideanLin M_mat).comp (measurable_switchedState A B K₁ K₀ M t k)).indicator
        (measurableSet_renewalNoFallbackPred A B K₁ K₀ M t r k)
    refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) M_mat).integrable_comp
      ((hx_mem4 k).integrable (by norm_num))).mono (hm.comp hw_path).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs
    · simp [Matrix.toEuclideanCLM_apply]
    · simp [norm_nonneg]
  have hX_lin_fb_int : ∀ (M_mat : Matrix (Fin n) (Fin n) ℝ) (r k : ℕ),
      Integrable (fun ω ↦
        ({u | renewalFallbackPred A B K₁ K₀ M t r k u}.indicator
          (fun u ↦ Matrix.toEuclideanLin M_mat (switchedState A B K₁ K₀ M t u k)))
          (fun s ↦ w s ω)) μ := by
    intro M_mat r k
    have hm : Measurable ({u | renewalFallbackPred A B K₁ K₀ M t r k u}.indicator
        (fun u ↦ Matrix.toEuclideanLin M_mat (switchedState A B K₁ K₀ M t u k))) :=
      ((measurable_toEuclideanLin M_mat).comp (measurable_switchedState A B K₁ K₀ M t k)).indicator
        (measurableSet_renewalFallbackPred A B K₁ K₀ M t r k)
    refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) M_mat).integrable_comp
      ((hx_mem4 k).integrable (by norm_num))).mono (hm.comp hw_path).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs
    · simp [Matrix.toEuclideanCLM_apply]
    · simp [norm_nonneg]
  have hcub_int : ∀ (M_mat : Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
      Integrable (fun ω ↦ posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 •
        Matrix.toEuclideanLin M_mat (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) μ := by
    intro M_mat k
    have hxk := hx_mem4 k
    have hnorm4 : Integrable (fun ω ↦
        ‖switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k‖ ^ 4) μ := by
      have hr := hxk.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [ENNReal.toReal_ofNat] using hr
    have hmeas : AEStronglyMeasurable (fun ω ↦
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 •
          Matrix.toEuclideanLin M_mat (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) μ := by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          posDefVecNorm P y ^ 2 • Matrix.toEuclideanLin M_mat y) :=
        (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm).pow 2).smul
          (continuous_toEuclideanLin M_mat)
      exact (hcont.measurable.comp_aemeasurable hxk.aemeasurable).aestronglyMeasurable
    refine ((integrable_const (1 : ℝ)).add hnorm4 |>.const_mul
      (‖CFC.sqrt P‖ ^ 2 * ‖M_mat‖)).mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    set xk := switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k
    have hy3 : ‖xk‖ ^ 3 ≤ 1 + ‖xk‖ ^ 4 := by
      rcases le_or_gt ‖xk‖ 1 with h1 | h1
      · have : ‖xk‖ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3
        linarith [pow_nonneg (norm_nonneg xk) 4]
      · have : ‖xk‖ ^ 3 ≤ ‖xk‖ ^ 4 := by
          calc ‖xk‖ ^ 3 = ‖xk‖ ^ 3 * 1 := by ring
            _ ≤ ‖xk‖ ^ 3 * ‖xk‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)
            _ = ‖xk‖ ^ 4 := by ring
        linarith
    calc posDefVecNorm P xk ^ 2 * ‖Matrix.toEuclideanLin M_mat xk‖
        ≤ (‖CFC.sqrt P‖ * ‖xk‖) ^ 2 * (‖M_mat‖ * ‖xk‖) :=
          mul_le_mul (pow_le_pow_left₀ (posDefVecNorm_nonneg P xk)
            (posDefVecNorm_le_sqrt_opNorm_mul P xk) 2)
            (M_mat.l2_opNorm_mulVec xk) (norm_nonneg _) (by positivity)
      _ = ‖CFC.sqrt P‖ ^ 2 * ‖M_mat‖ * ‖xk‖ ^ 3 := by ring
      _ ≤ ‖CFC.sqrt P‖ ^ 2 * ‖M_mat‖ * (1 + ‖xk‖ ^ 4) :=
          mul_le_mul_of_nonneg_left hy3 (by positivity)
  have hcross1_zero : ∀ r, ∫ ω, weightedInnerBilin P (y_fn r ω)
      (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ∂μ = 0 := fun r ↦
    integral_renewal_bilin_eq_zero A B K₁ K₀ P M ht hw_meas hw_indep r _
      (fun k u ↦ Matrix.toEuclideanLin (A + B * K₁) (switchedState A B K₁ K₀ M t u k))
      (fun k u ↦ Matrix.toEuclideanLin ((A + B * K₀) ^ t) (switchedState A B K₁ K₀ M t u k))
      (fun k u ↦ u k)
      (fun k u ↦ blockNoise A B K₀ u k t)
      (fun k ↦ (measurable_toEuclideanLin (A + B * K₁)).comp
        (measurable_switchedState A B K₁ K₀ M t k))
      (fun k ↦ (measurable_toEuclideanLin ((A + B * K₀) ^ t)).comp
        (measurable_switchedState A B K₁ K₀ M t k))
      (fun k ↦ measurable_pi_apply k)
      (fun k ↦ measurable_blockNoise A B K₀ k t)
      (fun k _ _ hu _ ↦ by rw [switchedState_congr_of_lt A B K₁ K₀ M t hu])
      (fun k _ _ hu _ ↦ by rw [switchedState_congr_of_lt A B K₁ K₀ M t hu])
      (fun k _ _ hu ↦ hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩))
      (fun _ _ _ hu ↦ blockNoise_congr_of_mem_Ico A B K₀ hu)
      (fun k ↦ hX_lin_no_int (A + B * K₁) r k)
      (fun k ↦ hX_lin_fb_int ((A + B * K₀) ^ t) r k)
      (fun k ↦ (hw_mem4 k).integrable (by norm_num))
      (fun k ↦ (hbn_mem4 k).integrable (by norm_num))
      hw_mean hbn_mean
      (fun ω k hp ↦ by rw [hy_fn_no ω r k hp, hwtilde_no ω r k hp])
      (fun ω k hp ↦ by rw [hy_fn_fb ω r k hp, hwtilde_fb ω r k hp])
  have hcross2_zero : ∀ r, ∫ ω, V r ω * weightedInnerBilin P (y_fn r ω)
      (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ∂μ = 0 := fun r ↦
    integral_renewal_bilin_eq_zero A B K₁ K₀ P M ht hw_meas hw_indep r _
      (fun k u ↦ posDefVecNorm P (switchedState A B K₁ K₀ M t u k) ^ 2 •
        Matrix.toEuclideanLin (A + B * K₁) (switchedState A B K₁ K₀ M t u k))
      (fun k u ↦ posDefVecNorm P (switchedState A B K₁ K₀ M t u k) ^ 2 •
        Matrix.toEuclideanLin ((A + B * K₀) ^ t) (switchedState A B K₁ K₀ M t u k))
      (fun k u ↦ u k)
      (fun k u ↦ blockNoise A B K₀ u k t)
      (fun k ↦ ((hnorm_p_meas.comp (measurable_switchedState A B K₁ K₀ M t k)).pow_const 2).smul
        ((measurable_toEuclideanLin (A + B * K₁)).comp (measurable_switchedState A B K₁ K₀ M t k)))
      (fun k ↦ ((hnorm_p_meas.comp (measurable_switchedState A B K₁ K₀ M t k)).pow_const 2).smul
        ((measurable_toEuclideanLin ((A + B * K₀) ^ t)).comp
          (measurable_switchedState A B K₁ K₀ M t k)))
      (fun k ↦ measurable_pi_apply k)
      (fun k ↦ measurable_blockNoise A B K₀ k t)
      (fun k _ _ hu _ ↦ by rw [switchedState_congr_of_lt A B K₁ K₀ M t hu])
      (fun k _ _ hu _ ↦ by rw [switchedState_congr_of_lt A B K₁ K₀ M t hu])
      (fun k _ _ hu ↦ hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩))
      (fun _ _ _ hu ↦ blockNoise_congr_of_mem_Ico A B K₀ hu)
      (fun k ↦ by
        have hm : Measurable ({u | renewalNoFallbackPred A B K₁ K₀ M t r k u}.indicator
            (fun u ↦ posDefVecNorm P (switchedState A B K₁ K₀ M t u k) ^ 2 •
              Matrix.toEuclideanLin (A + B * K₁) (switchedState A B K₁ K₀ M t u k))) :=
          (((hnorm_p_meas.comp (measurable_switchedState A B K₁ K₀ M t k)).pow_const 2).smul
            ((measurable_toEuclideanLin (A + B * K₁)).comp
              (measurable_switchedState A B K₁ K₀ M t k))).indicator
            (measurableSet_renewalNoFallbackPred A B K₁ K₀ M t r k)
        refine (hcub_int (A + B * K₁) k).mono (hm.comp hw_path).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Set.indicator_apply]
        split_ifs
        · exact le_rfl
        · simp [norm_nonneg])
      (fun k ↦ by
        have hm : Measurable ({u | renewalFallbackPred A B K₁ K₀ M t r k u}.indicator
            (fun u ↦ posDefVecNorm P (switchedState A B K₁ K₀ M t u k) ^ 2 •
              Matrix.toEuclideanLin ((A + B * K₀) ^ t) (switchedState A B K₁ K₀ M t u k))) :=
          (((hnorm_p_meas.comp (measurable_switchedState A B K₁ K₀ M t k)).pow_const 2).smul
            ((measurable_toEuclideanLin ((A + B * K₀) ^ t)).comp
              (measurable_switchedState A B K₁ K₀ M t k))).indicator
            (measurableSet_renewalFallbackPred A B K₁ K₀ M t r k)
        refine (hcub_int ((A + B * K₀) ^ t) k).mono (hm.comp hw_path).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Set.indicator_apply]
        split_ifs
        · exact le_rfl
        · simp [norm_nonneg])
      (fun k ↦ (hw_mem4 k).integrable (by norm_num))
      (fun k ↦ (hbn_mem4 k).integrable (by norm_num))
      hw_mean hbn_mean
      (fun ω k hp ↦ by
        have hV : V r ω = posDefVecNorm P
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 := by
          dsimp [V]; rw [transformedState_def, hp.1]
        rw [hV, hy_fn_no ω r k hp, hwtilde_no ω r k hp, map_smul, smul_apply, smul_eq_mul])
      (fun ω k hp ↦ by
        have hV : V r ω = posDefVecNorm P
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 := by
          dsimp [V]; rw [transformedState_def, hp.1]
        rw [hV, hy_fn_fb ω r k hp, hwtilde_fb ω r k hp, map_smul, smul_apply, smul_eq_mul])
  have hcross3_zero : ∀ r, ∫ ω, weightedInnerBilin P (y_fn r ω)
      (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) *
      posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ∂μ = 0 := fun r ↦
    integral_renewal_bilin_eq_zero A B K₁ K₀ P M ht hw_meas hw_indep r _
      (fun k u ↦ Matrix.toEuclideanLin (A + B * K₁) (switchedState A B K₁ K₀ M t u k))
      (fun k u ↦ Matrix.toEuclideanLin ((A + B * K₀) ^ t) (switchedState A B K₁ K₀ M t u k))
      (fun k u ↦ posDefVecNorm P (u k) ^ 2 • u k)
      (fun k u ↦ posDefVecNorm P (blockNoise A B K₀ u k t) ^ 2 • blockNoise A B K₀ u k t)
      (fun k ↦ (measurable_toEuclideanLin (A + B * K₁)).comp
        (measurable_switchedState A B K₁ K₀ M t k))
      (fun k ↦ (measurable_toEuclideanLin ((A + B * K₀) ^ t)).comp
        (measurable_switchedState A B K₁ K₀ M t k))
      (fun k ↦ ((hnorm_p_meas.comp (measurable_pi_apply k)).pow_const 2).smul
        (measurable_pi_apply k))
      (fun k ↦ ((hnorm_p_meas.comp (measurable_blockNoise A B K₀ k t)).pow_const 2).smul
        (measurable_blockNoise A B K₀ k t))
      (fun k _ _ hu _ ↦ by rw [switchedState_congr_of_lt A B K₁ K₀ M t hu])
      (fun k _ _ hu _ ↦ by rw [switchedState_congr_of_lt A B K₁ K₀ M t hu])
      (fun k _ _ hu ↦ by
        have hk := hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)
        simp [hk])
      (fun _ _ _ hu ↦ by rw [blockNoise_congr_of_mem_Ico A B K₀ hu])
      (fun k ↦ hX_lin_no_int (A + B * K₁) r k)
      (fun k ↦ hX_lin_fb_int ((A + B * K₀) ^ t) r k)
      (fun k ↦ integrable_cubic_of_memLp_four P (hw_mem4 k))
      (fun k ↦ integrable_cubic_of_memLp_four P (hbn_mem4 k))
      (fun k ↦ integral_cubic_symm_eq_zero P (hw_mem4 k) (hw_symm k))
      (fun k ↦ integral_cubic_symm_eq_zero P (hbn_mem4 k) (hbn_symm k))
      (fun ω k hp ↦ by
        rw [hy_fn_no ω r k hp, hwtilde_no ω r k hp, map_smul, smul_eq_mul, mul_comm])
      (fun ω k hp ↦ by
        rw [hy_fn_fb ω r k hp, hwtilde_fb ω r k hp, map_smul, smul_eq_mul, mul_comm])
  have hwtilde_sq_le : ∀ r,
      ∫ ω, posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ∂μ ≤ c₂ :=
    fun r ↦ by
    have h1 := integral_renewal_nonneg_mul_le A B K₁ K₀ M ht hw_meas hw_indep r
      (fun _ ↦ (1 : ℝ))
      (fun ω ↦ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2)
      (fun _ _ ↦ 1)
      (fun k u ↦ posDefVecNorm P (u k) ^ 2)
      (fun k u ↦ posDefVecNorm P (blockNoise A B K₀ u k t) ^ 2)
      (fun _ ↦ measurable_const)
      (fun k ↦ (hnorm_p_meas.comp (measurable_pi_apply k)).pow_const 2)
      (fun k ↦ (hnorm_p_meas.comp (measurable_blockNoise A B K₀ k t)).pow_const 2)
      (fun _ _ _ _ ↦ rfl)
      (fun k _ _ hu ↦ by simp [hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)])
      (fun _ _ _ hu ↦ by rw [blockNoise_congr_of_mem_Ico A B K₀ hu])
      (fun _ _ ↦ zero_le_one)
      (fun _ ↦ integrable_const 1)
      (fun k ↦ hint_norm2 (hmem2_of_4 (hw_mem4 k)))
      (fun k ↦ hint_norm2 (hmem2_of_4 (hbn_mem4 k)))
      hw_sq_le hbn_sq_le
      (fun _ ↦ rfl)
      (fun ω k hp ↦ by rw [hwtilde_no ω r k hp, one_mul])
      (fun ω k hp ↦ by rw [hwtilde_fb ω r k hp, one_mul])
    simpa using h1
  have hV_wtilde_sq_le : ∀ r,
      ∫ ω, V r ω * posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ∂μ ≤
        c₂ * ∫ ω, V r ω ∂μ := fun r ↦
    integral_renewal_nonneg_mul_le A B K₁ K₀ M ht hw_meas hw_indep r
      (V r)
      (fun ω ↦ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2)
      (fun k u ↦ posDefVecNorm P (switchedState A B K₁ K₀ M t u k) ^ 2)
      (fun k u ↦ posDefVecNorm P (u k) ^ 2)
      (fun k u ↦ posDefVecNorm P (blockNoise A B K₀ u k t) ^ 2)
      (fun k ↦ (hnorm_p_meas.comp (measurable_switchedState A B K₁ K₀ M t k)).pow_const 2)
      (fun k ↦ (hnorm_p_meas.comp (measurable_pi_apply k)).pow_const 2)
      (fun k ↦ (hnorm_p_meas.comp (measurable_blockNoise A B K₀ k t)).pow_const 2)
      (fun k _ _ hu ↦ by rw [switchedState_congr_of_lt A B K₁ K₀ M t hu])
      (fun k _ _ hu ↦ by simp [hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)])
      (fun _ _ _ hu ↦ by rw [blockNoise_congr_of_mem_Ico A B K₀ hu])
      (fun _ _ ↦ sq_nonneg _)
      (fun k ↦ hint_norm2 (hmem2_of_4 (hx_mem4 k)))
      (fun k ↦ hint_norm2 (hmem2_of_4 (hw_mem4 k)))
      (fun k ↦ hint_norm2 (hmem2_of_4 (hbn_mem4 k)))
      hw_sq_le hbn_sq_le
      (fun ω ↦ by dsimp [V]; rw [transformedState_def])
      (fun ω k hp ↦ by
        have hV : V r ω = posDefVecNorm P
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 := by
          dsimp [V]; rw [transformedState_def, hp.1]
        rw [hV, hwtilde_no ω r k hp])
      (fun ω k hp ↦ by
        have hV : V r ω = posDefVecNorm P
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 := by
          dsimp [V]; rw [transformedState_def, hp.1]
        rw [hV, hwtilde_fb ω r k hp])
  have hwtilde_four_le : ∀ r,
      ∫ ω, posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 ∂μ ≤ c₄ :=
    fun r ↦ by
    have h1 := integral_renewal_nonneg_mul_le A B K₁ K₀ M ht hw_meas hw_indep r
      (fun _ ↦ (1 : ℝ))
      (fun ω ↦ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4)
      (fun _ _ ↦ 1)
      (fun k u ↦ posDefVecNorm P (u k) ^ 4)
      (fun k u ↦ posDefVecNorm P (blockNoise A B K₀ u k t) ^ 4)
      (fun _ ↦ measurable_const)
      (fun k ↦ (hnorm_p_meas.comp (measurable_pi_apply k)).pow_const 4)
      (fun k ↦ (hnorm_p_meas.comp (measurable_blockNoise A B K₀ k t)).pow_const 4)
      (fun _ _ _ _ ↦ rfl)
      (fun k _ _ hu ↦ by simp [hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)])
      (fun _ _ _ hu ↦ by rw [blockNoise_congr_of_mem_Ico A B K₀ hu])
      (fun _ _ ↦ zero_le_one)
      (fun _ ↦ integrable_const 1)
      (fun k ↦ hint_norm4 (hw_mem4 k))
      (fun k ↦ hint_norm4 (hbn_mem4 k))
      hw_four_le hbn_four_le
      (fun _ ↦ rfl)
      (fun ω k hp ↦ by rw [hwtilde_no ω r k hp, one_mul])
      (fun ω k hp ↦ by rw [hwtilde_fb ω r k hp, one_mul])
    simpa using h1
  -- Step 1: First moment bound E[V_r] ≤ c₂ / (1 - ρ)
  have hEV_le : ∀ r, ∫ ω, V r ω ∂μ ≤ c₂ / (1 - ρ) := by
    intro r
    induction r with
    | zero =>
      have h0 : V 0 = fun _ ↦ 0 := funext fun ω ↦ by simp [V, transformedState_zero]
      rw [h0, integral_zero]
      exact div_nonneg hc₂ h1mρ.le
    | succ r ih =>
      have hpt : ∀ ω, V (r + 1) ω ≤ ρ * V r ω + η r ω := by
        intro ω
        have hxsucc : transformedState A B K₁ K₀ M t (fun s ↦ w s ω) (r + 1) =
            y_fn r ω + transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r :=
          transformedState_succ A B K₁ K₀ M t (fun s ↦ w s ω) r
        have heq : V (r + 1) ω = posDefVecNorm P (y_fn r ω) ^ 2 + η r ω := by
          dsimp [V, η]
          rw [hxsucc, posDefVecNorm_add_sq_eq]
          ring
        linarith [hy_contr r ω]
      have hEη : ∫ ω, η r ω ∂μ ≤ c₂ := by
        dsimp [η]
        rw [integral_add (((hbil_mem2 r).integrable one_le_two).const_mul 2)
          ((hwtilde_sq_mem2 r).integrable one_le_two),
          integral_const_mul, hcross1_zero r, mul_zero, zero_add]
        exact hwtilde_sq_le r
      have hEV_succ : ∫ ω, V (r + 1) ω ∂μ ≤ ρ * (∫ ω, V r ω ∂μ) + c₂ := by
        calc ∫ ω, V (r + 1) ω ∂μ
            ≤ ∫ ω, (ρ * V r ω + η r ω) ∂μ :=
              integral_mono ((hV_mem2 (r + 1)).integrable one_le_two)
                ((((hV_mem2 r).integrable one_le_two).const_mul ρ).add
                  ((hη_mem2 r).integrable one_le_two)) hpt
          _ = ρ * (∫ ω, V r ω ∂μ) + ∫ ω, η r ω ∂μ := by
              rw [integral_add (((hV_mem2 r).integrable one_le_two).const_mul ρ)
                ((hη_mem2 r).integrable one_le_two), integral_const_mul]
          _ ≤ ρ * (∫ ω, V r ω ∂μ) + c₂ := by linarith
      have hrec : ρ * (∫ ω, V r ω ∂μ) + c₂ ≤ ρ * (c₂ / (1 - ρ)) + c₂ := by
        have hmul := mul_le_mul_of_nonneg_left ih hρ_pos.le
        linarith
      calc ∫ ω, V (r + 1) ω ∂μ
          ≤ ρ * (∫ ω, V r ω ∂μ) + c₂ := hEV_succ
        _ ≤ ρ * (c₂ / (1 - ρ)) + c₂ := hrec
        _ = c₂ / (1 - ρ) := by field_simp [h1mρ.ne']; ring
  -- Step 2: Second moment bound E[V_r^2] ≤ (6 ρ c₂^2 + (1 - ρ) c₄) / ((1 - ρ)(1 - ρ^2))
  have hEV2_le : ∀ r, ∫ ω, V r ω ^ 2 ∂μ ≤
      (6 * ρ * c₂ ^ 2 + (1 - ρ) * c₄) / ((1 - ρ) * (1 - ρ ^ 2)) := by
    intro r
    induction r with
    | zero =>
      have h0 : (fun ω ↦ V 0 ω ^ 2) = fun _ ↦ 0 := funext fun ω ↦ by simp [V, transformedState_zero]
      rw [h0, integral_zero]
      positivity
    | succ r ih =>
      have hpt : ∀ ω, V (r + 1) ω ^ 2 ≤
          ρ ^ 2 * V r ω ^ 2 + 2 * ρ * (V r ω * η r ω) + η r ω ^ 2 := by
        intro ω
        have hxsucc : transformedState A B K₁ K₀ M t (fun s ↦ w s ω) (r + 1) =
            y_fn r ω + transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r :=
          transformedState_succ A B K₁ K₀ M t (fun s ↦ w s ω) r
        have heq : V (r + 1) ω = posDefVecNorm P (y_fn r ω) ^ 2 + η r ω := by
          dsimp [V, η]
          rw [hxsucc, posDefVecNorm_add_sq_eq]
          ring
        have hle1 : V (r + 1) ω ≤ ρ * V r ω + η r ω := by linarith [hy_contr r ω]
        have hV_nn : 0 ≤ V (r + 1) ω := sq_nonneg _
        calc V (r + 1) ω ^ 2
            ≤ (ρ * V r ω + η r ω) ^ 2 := pow_le_pow_left₀ hV_nn hle1 2
          _ = ρ ^ 2 * V r ω ^ 2 + 2 * ρ * (V r ω * η r ω) + η r ω ^ 2 := by ring
      have hint_Vη : Integrable (fun ω ↦ V r ω * η r ω) μ :=
        (hV_mem2 r).integrable_mul (hη_mem2 r)
      have hint_V_bil : Integrable (fun ω ↦ V r ω * weightedInnerBilin P (y_fn r ω)
          (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r)) μ :=
        (hV_mem2 r).integrable_mul (hbil_mem2 r)
      have hint_V_wsq : Integrable (fun ω ↦ V r ω *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) μ :=
        (hV_mem2 r).integrable_mul (hwtilde_sq_mem2 r)
      have hEVη : ∫ ω, V r ω * η r ω ∂μ ≤ c₂ * ∫ ω, V r ω ∂μ := by
        have heq : (fun ω ↦ V r ω * η r ω) = fun ω ↦
            2 * (V r ω * weightedInnerBilin P (y_fn r ω)
              (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r)) +
              V r ω * posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 := by
          ext ω; dsimp [η]; ring
        rw [heq, integral_add (hint_V_bil.const_mul 2) hint_V_wsq,
          integral_const_mul, hcross2_zero r, mul_zero, zero_add]
        exact hV_wtilde_sq_le r
      have hint_bil2 : Integrable (fun ω ↦ weightedInnerBilin P (y_fn r ω)
          (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) μ :=
        (hbil_mem2 r).integrable_sq
      have hint_bil_wsq : Integrable (fun ω ↦ weightedInnerBilin P (y_fn r ω)
          (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) μ :=
        (hbil_mem2 r).integrable_mul (hwtilde_sq_mem2 r)
      have hint_w4 : Integrable (fun ω ↦
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4) μ :=
        hint_norm4 (hwtilde_mem4 r)
      have hEη2 : ∫ ω, η r ω ^ 2 ∂μ ≤ 4 * ρ * c₂ * (∫ ω, V r ω ∂μ) + c₄ := by
        have heq : (fun ω ↦ η r ω ^ 2) = fun ω ↦
            4 * (weightedInnerBilin P (y_fn r ω)
              (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) +
              4 * (weightedInnerBilin P (y_fn r ω)
                (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) *
                posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) +
              posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 := by
          ext ω; dsimp [η]; ring
        have hbil2_le : ∫ ω, weightedInnerBilin P (y_fn r ω)
            (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ∂μ ≤
            ρ * (c₂ * ∫ ω, V r ω ∂μ) := by
          have hpt_bil : ∀ ω, weightedInnerBilin P (y_fn r ω)
              (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ≤
              ρ * (V r ω * posDefVecNorm P
                (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) := by
            intro ω
            calc weightedInnerBilin P (y_fn r ω)
                  (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2
                ≤ posDefVecNorm P (y_fn r ω) ^ 2 *
                    posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 :=
                  weightedInnerBilin_sq_le P _ _
              _ ≤ (ρ * V r ω) *
                    posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 :=
                  mul_le_mul_of_nonneg_right (hy_contr r ω) (sq_nonneg _)
              _ = ρ * (V r ω * posDefVecNorm P
                    (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) := by ring
          calc ∫ ω, weightedInnerBilin P (y_fn r ω)
                (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ∂μ
              ≤ ∫ ω, ρ * (V r ω * posDefVecNorm P
                  (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2) ∂μ :=
                integral_mono hint_bil2 (hint_V_wsq.const_mul ρ) hpt_bil
            _ = ρ * ∫ ω, V r ω * posDefVecNorm P
                  (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ∂μ :=
                integral_const_mul _ _
            _ ≤ ρ * (c₂ * ∫ ω, V r ω ∂μ) := mul_le_mul_of_nonneg_left (hV_wtilde_sq_le r) hρ_pos.le
        have hadd1 := integral_add ((hint_bil2.const_mul 4).add (hint_bil_wsq.const_mul 4)) hint_w4
        have hadd2 := integral_add (hint_bil2.const_mul 4) (hint_bil_wsq.const_mul 4)
        simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
        rw [heq, hadd1, hadd2, hcross3_zero r, mul_zero, add_zero]
        have h4bil : 4 * ∫ ω, weightedInnerBilin P (y_fn r ω)
              (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 2 ∂μ ≤
            4 * (ρ * (c₂ * ∫ ω, V r ω ∂μ)) :=
          mul_le_mul_of_nonneg_left hbil2_le (by norm_num)
        linarith [hwtilde_four_le r]
      have hEV2_succ : ∫ ω, V (r + 1) ω ^ 2 ∂μ ≤
          ρ ^ 2 * (∫ ω, V r ω ^ 2 ∂μ) + 6 * ρ * c₂ * (∫ ω, V r ω ∂μ) + c₄ := by
        calc ∫ ω, V (r + 1) ω ^ 2 ∂μ
            ≤ ∫ ω, (ρ ^ 2 * V r ω ^ 2 + 2 * ρ * (V r ω * η r ω) + η r ω ^ 2) ∂μ :=
              integral_mono (hV_mem2 (r + 1)).integrable_sq
                ((((hV_mem2 r).integrable_sq.const_mul (ρ ^ 2)).add
                  (hint_Vη.const_mul (2 * ρ))).add (hη_mem2 r).integrable_sq) hpt
          _ = ρ ^ 2 * (∫ ω, V r ω ^ 2 ∂μ) + 2 * ρ * (∫ ω, V r ω * η r ω ∂μ) +
                ∫ ω, η r ω ^ 2 ∂μ := by
              have hadd1 := integral_add
                (((hV_mem2 r).integrable_sq.const_mul (ρ ^ 2)).add (hint_Vη.const_mul (2 * ρ)))
                (hη_mem2 r).integrable_sq
              have hadd2 := integral_add ((hV_mem2 r).integrable_sq.const_mul (ρ ^ 2))
                (hint_Vη.const_mul (2 * ρ))
              simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
              rw [hadd1, hadd2]
          _ ≤ ρ ^ 2 * (∫ ω, V r ω ^ 2 ∂μ) + 2 * ρ * (c₂ * ∫ ω, V r ω ∂μ) +
                (4 * ρ * c₂ * (∫ ω, V r ω ∂μ) + c₄) := by
              have h2ρ : 2 * ρ * ∫ ω, V r ω * η r ω ∂μ ≤ 2 * ρ * (c₂ * ∫ ω, V r ω ∂μ) :=
                mul_le_mul_of_nonneg_left hEVη (by positivity)
              linarith
          _ = ρ ^ 2 * (∫ ω, V r ω ^ 2 ∂μ) + 6 * ρ * c₂ * (∫ ω, V r ω ∂μ) + c₄ := by ring
      calc ∫ ω, V (r + 1) ω ^ 2 ∂μ
          ≤ ρ ^ 2 * (∫ ω, V r ω ^ 2 ∂μ) + 6 * ρ * c₂ * (∫ ω, V r ω ∂μ) + c₄ := hEV2_succ
        _ ≤ ρ ^ 2 * ((6 * ρ * c₂ ^ 2 + (1 - ρ) * c₄) / ((1 - ρ) * (1 - ρ ^ 2))) +
              6 * ρ * c₂ * (c₂ / (1 - ρ)) + c₄ := by
            have h1 : ρ ^ 2 * (∫ ω, V r ω ^ 2 ∂μ) ≤
                ρ ^ 2 * ((6 * ρ * c₂ ^ 2 + (1 - ρ) * c₄) / ((1 - ρ) * (1 - ρ ^ 2))) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
            have h2 : 6 * ρ * c₂ * (∫ ω, V r ω ∂μ) ≤ 6 * ρ * c₂ * (c₂ / (1 - ρ)) :=
              mul_le_mul_of_nonneg_left (hEV_le r) (by positivity)
            linarith
        _ = (6 * ρ * c₂ ^ 2 + (1 - ρ) * c₄) / ((1 - ρ) * (1 - ρ ^ 2)) := by
            field_simp [h1mρ.ne', h1mρ2.ne']
            ring
  have hEV2_j := hEV2_le j
  have hpow4 : ∀ ω : Ω, V j ω ^ 2 =
      posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 := fun ω ↦ by
    dsimp [V]; ring
  simp_rw [hpow4] at hEV2_j
  exact hEV2_j

end TransformedFourthMoment

end Papers.arxiv_2210_14595
