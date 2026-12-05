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

public import Papers.arxiv_2210_14595.GapBound

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Heavy-Tail Disturbance Moments and Transformed-State Escape Bounds

This module formalizes Section 4 (`extension.tex`) and Appendix B (`proof_opt.tex`) of the paper
for i.i.d. centered process noise $\{w_k\}$ with finite fourth moment $\mathbb{E}[\|w_k\|^4] =
\mu_4$ and covariance $W$, without assuming Gaussianity or (for the main results) distributional
symmetry.

## Main declarations

- `Papers.«arxiv-2210.14595».HeavyTailNoiseAssumption`: i.i.d. centered finite-fourth-moment
  noise hypothesis (`extension.tex`, `\label{assumption:noise}`).
- `Papers.«arxiv-2210.14595».blockNoise_fourth_moment_le_repaired`,
  `Papers.«arxiv-2210.14595».transformedNoise_fourth_moment_le_repaired`: repaired
  fourth-moment bounds on the block and transformed disturbances without distributional symmetry.
- `Papers.«arxiv-2210.14595».lemma_ev2_heavytail_repaired`,
  `Papers.«arxiv-2210.14595».lemma_ev2_heavytail_repaired_of_symm`: transformed-state
  fourth-moment bounds without and with distributional symmetry.
- `Papers.«arxiv-2210.14595».lemma_escape_prob_heavytail_repaired`: polynomial escape-probability
  bound with the sharp $\|P^{-1}\|^2$ factor.

## Source correspondence

- `extension.tex` (`\label{assumption:noise}`):
  `HeavyTailNoiseAssumption`.
- `proof_opt.tex` (`\label{lemma:fourth_order_moment_of_response}`,
  `\label{lemma:EV2_heavytail}`, `\label{lemma:escape_prob_heavytail}`, lines 181–265):
  `blockNoise_fourth_moment_le_repaired`, `transformedNoise_fourth_moment_le_repaired`,
  `lemma_ev2_heavytail_repaired`, `lemma_ev2_heavytail_repaired_of_symm`,
  `lemma_escape_prob_heavytail_repaired`.

## Formalization notes

In `extension.tex` line 20 and `proof_opt.tex` lines 184–203, $\tilde{\mu}_4$ omits the square on
$\mathrm{tr}(W P_0)$ and omits quadratic cross-inner-product terms $(v_i^\top (A^i)^\top P_0 A^j
v_j)^2$, giving coefficient $2$ instead of the sharp $6$ in $6\rho_0 \mathrm{tr}(W P_0)^2$. In
`extension.tex` line 37 and `proof_opt.tex` lines 230–252, $\mathcal{P}(a)$ omits the factor
$\|P^{-1}\|^2$ from $\|v\| \le \|P^{-1}\|^{1/2}\|v\|_P$, and the clock-time transfer in
`proof_opt.tex` line 262 conditions on the random index event $k - \tau \in I$. The repaired
statements use $\tilde{\mu}_{4,\mathrm{sharp}}$, include $\|P^{-1}\|^2$, and avoid random-index
conditioning and unstated symmetry.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2210_14595

section NoiseAssumption

/-- Heavy-tail finite-fourth-moment noise assumption (`extension.tex`,
`\label{assumption:noise}`): the process noise sequence `w` is measurable, mutually independent,
in $L^4(\mu)$, centered with mean $0$, common covariance matrix $W$, and common fourth moment
$\mathbb{E}[\|w_k\|^4] = \mu_4$. -/
def HeavyTailNoiseAssumption {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (W : Matrix (Fin n) (Fin n) ℝ) (μ₄ : ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧ (∀ k, MemLp (w k) 4 μ) ∧
    (∀ k, ∫ ω, w k ω ∂μ = 0) ∧ (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
    (∀ k, ∫ ω, ‖w k ω‖ ^ 4 ∂μ = μ₄)

/-- Componentwise characterization of `HeavyTailNoiseAssumption`. -/
@[simp]
theorem heavyTailNoiseAssumption_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (W : Matrix (Fin n) (Fin n) ℝ) (μ₄ : ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    HeavyTailNoiseAssumption μ W μ₄ w ↔
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧ (∀ k, MemLp (w k) 4 μ) ∧
        (∀ k, ∫ ω, w k ω ∂μ = 0) ∧ (∀ k, TauCeti.covMatrix (μ.map (w k)) = W) ∧
        (∀ k, ∫ ω, ‖w k ω‖ ^ 4 ∂μ = μ₄) := Iff.rfl

end NoiseAssumption

section MomentAndTailHelpers

variable {n m : ℕ}

private noncomputable def htWeightedInner (P : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) u,
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v⟫_ℝ
          map_add' := fun _ _ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun _ _ ↦ by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun _ _ ↦ by ext v; simp [inner_add_left]
      map_smul' := fun _ _ ↦ by ext v; simp [inner_smul_left] }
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
        _ = ‖CFC.sqrt P‖ ^ 2 * ‖u‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring)

private lemma htPosDefVecNorm_add_sq_eq (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P (u + v) ^ 2 =
      posDefVecNorm P u ^ 2 + 2 * htWeightedInner P u v + posDefVecNorm P v ^ 2 := by
  simp only [posDefVecNorm_def, htWeightedInner, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_add, norm_add_sq_real]

private lemma htWeightedInner_sq_le (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    htWeightedInner P u v ^ 2 ≤ posDefVecNorm P u ^ 2 * posDefVecNorm P v ^ 2 := by
  simp only [htWeightedInner, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    posDefVecNorm_def]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) u)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) v)) 2
  rwa [sq_abs, mul_pow] at hsq

private lemma blockNoise_one (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    blockNoise A B K₀ w k 1 = w k := by
  rw [blockNoise_succ, blockNoise_zero, map_zero, zero_add, add_zero]

private lemma integrable_posDefVecNorm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Matrix (Fin n) (Fin n) ℝ) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ posDefVecNorm P (X ω) ^ 2) μ :=
  ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' hX).norm.integrable_sq

private lemma integrable_posDefVecNorm_pow_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Matrix (Fin n) (Fin n) ℝ) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 4 μ) :
    Integrable (fun ω ↦ posDefVecNorm P (X ω) ^ 4) μ := by
  have h4 : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) (X ω)) 4 μ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' hX
  simpa only [posDefVecNorm_def, ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    h4.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma integrable_cubic_posDef_of_memLp4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Matrix (Fin n) (Fin n) ℝ)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : MemLp Y 4 μ) :
    Integrable (fun ω ↦ posDefVecNorm P (Y ω) ^ 2 • Y ω) μ := by
  have hnorm4 : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) μ := by
    simpa [ENNReal.toReal_ofNat] using hY.integrable_norm_rpow (by norm_num) (by norm_num)
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P y ^ 2 • y) :=
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm).pow 2).smul continuous_id
  refine ((integrable_const (1 : ℝ)).add hnorm4 |>.const_mul (‖CFC.sqrt P‖ ^ 2)).mono'
    (hcont.measurable.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (posDefVecNorm P (Y ω)))]
  have hy3 : ‖Y ω‖ ^ 3 ≤ 1 + ‖Y ω‖ ^ 4 := by
    rcases le_or_gt ‖Y ω‖ 1 with h1 | h1
    · linarith [pow_le_pow_left₀ (norm_nonneg _) h1 3, pow_nonneg (norm_nonneg (Y ω)) 4]
    · have : ‖Y ω‖ ^ 3 ≤ ‖Y ω‖ ^ 4 := by
        calc ‖Y ω‖ ^ 3 = ‖Y ω‖ ^ 3 * 1 := (mul_one _).symm
          _ ≤ ‖Y ω‖ ^ 3 * ‖Y ω‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)
          _ = ‖Y ω‖ ^ 4 := by ring
      linarith
  calc posDefVecNorm P (Y ω) ^ 2 * ‖Y ω‖
      ≤ (‖CFC.sqrt P‖ * ‖Y ω‖) ^ 2 * ‖Y ω‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (posDefVecNorm_nonneg P _) (posDefVecNorm_le_sqrt_opNorm_mul P _) 2)
          (norm_nonneg _)
    _ = ‖CFC.sqrt P‖ ^ 2 * ‖Y ω‖ ^ 3 := by ring
    _ ≤ ‖CFC.sqrt P‖ ^ 2 * (1 + ‖Y ω‖ ^ 4) := mul_le_mul_of_nonneg_left hy3 (sq_nonneg _)

private lemma trace_cov_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {P₀ W : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_indep : iIndepFun w μ) (hw_mem4 : ∀ k, MemLp (w k) 4 μ)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W) : 0 ≤ (W * P₀).trace := by
  have hbn := integral_posDefVecNorm_blockNoise_sq A B 0 hP₀.posSemidef hw_indep
    (fun k ↦ (hw_mem4 k).mono_exponent (by norm_num)) hw_mean hw_cov 0 1
  simp only [blockNoise_one, blockNoiseCov_def, Finset.range_one, Finset.sum_singleton,
    pow_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hbn
  exact hbn ▸ integral_nonneg fun _ ↦ sq_nonneg _

private lemma muTilde4_nonneg {P₀ W : Matrix (Fin n) (Fin n) ℝ} {ρ₀ μ₄ : ℝ}
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hμ₄ : 0 ≤ μ₄) :
    0 ≤ ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
      6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀)) := by
  have h1m : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀.2
  have h1m2 : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hμ₄) h1m2.le)
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hρ₀.1.le) (sq_nonneg _))
      (mul_nonneg h1m2.le h1m.le))

private lemma memLp_transformedNoise_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) (j : ℕ) :
    MemLp (fun ω ↦ transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) j) 4 μ := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) j) μ :=
    ((measurable_transformedNoise A B K₁ K₀ M t j).comp hw_path).aestronglyMeasurable
  have hsum : MemLp (fun ω ↦ ∑ k ∈ Finset.range (j * (t + 1) + 1),
      (‖w k ω‖ + ‖blockNoise A B K₀ (fun s ↦ w s ω) k t‖)) 4 μ :=
    memLp_finsetSum _ fun k _ ↦ (hw_mem4 k).norm.add (memLp_blockNoise A B K₀ hw_mem4 k t).norm
  refine hsum.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hle : renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j ∈ Finset.range (j * (t + 1) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ j))
  have hpt : ‖transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) j‖ ≤
      ‖w (renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j) ω‖ +
        ‖blockNoise A B K₀ (fun s ↦ w s ω)
          (renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j) t‖ := by
    rw [transformedNoise_def]
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  exact hpt.trans (Finset.single_le_sum
    (f := fun k ↦ ‖w k ω‖ + ‖blockNoise A B K₀ (fun s ↦ w s ω) k t‖)
    (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hle)

private lemma blockNoise_posDefVecNorm_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) {P₀ W : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_mem4 : ∀ k, MemLp (w k) 4 μ)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W) (k r : ℕ) :
    ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 ∂μ ≤
      (W * P₀).trace / (1 - ρ₀) := by
  have htr_nn := trace_cov_nonneg A B hP₀ hw_indep hw_mem4 hw_mean hw_cov
  have h1m : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀.2
  have hw_sq : ∀ s, ∫ ω, posDefVecNorm P₀ (w s ω) ^ 2 ∂μ = (W * P₀).trace := fun s ↦ by
    simpa [blockNoise_one, blockNoiseCov_def] using integral_posDefVecNorm_blockNoise_sq A B K₀
      hP₀.posSemidef hw_indep (fun m ↦ (hw_mem4 m).mono_exponent (by norm_num)) hw_mean hw_cov s 1
  induction r with
  | zero => simp [div_nonneg htr_nn h1m.le]
  | succ r ih =>
    let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      Matrix.toEuclideanLin (A + B * K₀) (blockNoise A B K₀ (fun s ↦ w s ω) k r)
    let Y : Ω → EuclideanSpace ℝ (Fin n) := w (k + r)
    have hbn_mem2 : MemLp (fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r) 2 μ :=
      (memLp_blockNoise A B K₀ hw_mem4 k r).mono_exponent (by norm_num)
    have hX_mem2 : MemLp X 2 μ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)).comp_memLp' hbn_mem2
    have hY_mem2 : MemLp Y 2 μ := (hw_mem4 (k + r)).mono_exponent (by norm_num)
    have hind : IndepFun X Y μ := indepFun_of_factors_range_Ico hw_meas hw_indep (k + r) (k + r + 1)
      ((measurable_toEuclideanLin _).comp (measurable_blockNoise A B K₀ k r))
      (fun u₁ u₂ hu ↦ congrArg (fun v ↦ Matrix.toEuclideanLin (A + B * K₀) v)
        (blockNoise_congr_of_mem_Ico A B K₀ fun s hs ↦ hu s (Finset.mem_Ico.mp hs).2))
      (measurable_pi_apply (k + r))
      (fun _ _ hu ↦ hu (k + r) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩))
    have hbil_zero : ∫ ω, htWeightedInner P₀ (X ω) (Y ω) ∂μ = 0 := by
      rw [hind.integral_bilin (hX_mem2.integrable one_le_two) (hY_mem2.integrable one_le_two)
        (htWeightedInner P₀), hw_mean (k + r), map_zero]
    have hX2_int := integrable_posDefVecNorm_sq P₀ hX_mem2
    have hY2_int := integrable_posDefVecNorm_sq P₀ hY_mem2
    have hbil_int := hind.integrable_bilin (hX_mem2.integrable one_le_two)
      (hY_mem2.integrable one_le_two) (htWeightedInner P₀)
    have hpt : (fun ω ↦ posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) ^ 2) =
        fun ω ↦ posDefVecNorm P₀ (X ω) ^ 2 + 2 * htWeightedInner P₀ (X ω) (Y ω) +
          posDefVecNorm P₀ (Y ω) ^ 2 := by
      ext ω; rw [blockNoise_succ, htPosDefVecNorm_add_sq_eq]
    have hX2_le : ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 ∂μ ≤
        ρ₀ * ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 ∂μ := by
      calc ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 ∂μ
          ≤ ∫ ω, ρ₀ * posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 ∂μ :=
            integral_mono hX2_int ((integrable_posDefVecNorm_sq P₀ hbn_mem2).const_mul ρ₀) fun ω ↦
              posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP₀.posSemidef hdec₀ _
        _ = ρ₀ * ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 ∂μ :=
            integral_const_mul _ _
    have hlin : (∫ ω, (posDefVecNorm P₀ (X ω) ^ 2 + 2 * htWeightedInner P₀ (X ω) (Y ω) +
          posDefVecNorm P₀ (Y ω) ^ 2) ∂μ) =
        (∫ ω, posDefVecNorm P₀ (X ω) ^ 2 ∂μ) +
          2 * (∫ ω, htWeightedInner P₀ (X ω) (Y ω) ∂μ) +
          ∫ ω, posDefVecNorm P₀ (Y ω) ^ 2 ∂μ := by
      have h1 := integral_add (hX2_int.add (hbil_int.const_mul 2)) hY2_int
      have h2 := integral_add hX2_int (hbil_int.const_mul 2)
      simp only [Pi.add_apply, integral_const_mul] at h1 h2
      rw [h1, h2]
    rw [hpt, hlin, hbil_zero, mul_zero, add_zero, hw_sq (k + r)]
    have hle1 : ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 ∂μ ≤ ρ₀ * ((W * P₀).trace / (1 - ρ₀)) :=
      hX2_le.trans (mul_le_mul_of_nonneg_left ih hρ₀.1.le)
    have heq : ρ₀ * ((W * P₀).trace / (1 - ρ₀)) + (W * P₀).trace = (W * P₀).trace / (1 - ρ₀) := by
      field_simp [h1m.ne']; ring
    linarith

private lemma posDefVecNorm_pow_four_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P₀ P : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) (hP : P.PosDef)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : MemLp Z 4 μ) {B : ℝ}
    (hB : ∫ ω, posDefVecNorm P₀ (Z ω) ^ 4 ∂μ ≤ B) :
    ∫ ω, posDefVecNorm P (Z ω) ^ 4 ∂μ ≤ posDefMatNorm P₀ P ^ 2 * B := by
  calc ∫ ω, posDefVecNorm P (Z ω) ^ 4 ∂μ
      ≤ ∫ ω, posDefMatNorm P₀ P ^ 2 * posDefVecNorm P₀ (Z ω) ^ 4 ∂μ :=
        integral_mono (integrable_posDefVecNorm_pow_four P hZ)
          ((integrable_posDefVecNorm_pow_four P₀ hZ).const_mul _) fun ω ↦
          posDefVecNorm_pow_four_le hP₀ hP.posSemidef (Z ω)
    _ = posDefMatNorm P₀ P ^ 2 * ∫ ω, posDefVecNorm P₀ (Z ω) ^ 4 ∂μ := integral_const_mul _ _
    _ ≤ posDefMatNorm P₀ P ^ 2 * B := mul_le_mul_of_nonneg_left hB (sq_nonneg _)

end MomentAndTailHelpers

section RepairedMomentsAndEscapes

variable {n m : ℕ}

/-- **Repaired Lemma 5** (`proof_opt.tex`, `\label{lemma:fourth_order_moment_of_response}`):
uniform fourth-moment bound on `blockNoise`, proved without distributional symmetry via a 1-step
`blockNoise_succ` induction. Includes the sharp $(6\rho_0 \mathrm{tr}(W P_0)^2)$ cross-term
contribution. -/
theorem blockNoise_fourth_moment_le_repaired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (P₀ W : Matrix (Fin n) (Fin n) ℝ)
    (ρ₀ μ₄ : ℝ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hw_meas : ∀ s, Measurable (w s)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ s, MemLp (w s) 4 μ) (hw_mean : ∀ s, ∫ ω, w s ω ∂μ = 0)
    (hw_cov : ∀ s, TauCeti.covMatrix (μ.map (w s)) = W)
    (hw_four : ∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ ≤ μ₄) (k r : ℕ) :
    ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 4 ∂μ ≤
      ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
        6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀)) := by
  have htr_nn := trace_cov_nonneg A B hP₀ hw_indep hw_mem4 hw_mean hw_cov
  have hμ₄_nn : 0 ≤ μ₄ :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (w 0 ω)) 4).trans (hw_four 0)
  have h1m : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀.2
  have h1m2 : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
  set M_sharp : ℝ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
    6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
  have hM_nn : 0 ≤ M_sharp := muTilde4_nonneg hρ₀ hμ₄_nn
  induction r with
  | zero => simp [hM_nn]
  | succ r ih =>
    let B_r : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ blockNoise A B K₀ (fun s ↦ w s ω) k r
    let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ Matrix.toEuclideanLin (A + B * K₀) (B_r ω)
    let Y : Ω → EuclideanSpace ℝ (Fin n) := w (k + r)
    have hB_mem4 : MemLp B_r 4 μ := memLp_blockNoise A B K₀ hw_mem4 k r
    have hX_mem4 : MemLp X 4 μ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀)).comp_memLp' hB_mem4
    have hY_mem4 : MemLp Y 4 μ := hw_mem4 (k + r)
    have hX_mean : ∫ ω, X ω ∂μ = 0 := by
      change ∫ ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (A + B * K₀) (B_r ω) ∂μ = 0
      rw [ContinuousLinearMap.integral_comp_comm _ (hB_mem4.integrable (by norm_num)),
        integral_blockNoise_eq_zero A B K₀ (fun s ↦ (hw_mem4 s).integrable (by norm_num))
          hw_mean k r, map_zero]
    have hind_fn : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
        (φ : EuclideanSpace ℝ (Fin n) → α) (ψ : EuclideanSpace ℝ (Fin n) → β),
        Measurable φ → Measurable ψ → IndepFun (fun ω ↦ φ (X ω)) (fun ω ↦ ψ (Y ω)) μ := by
      intro α β _ _ φ ψ hφ hψ
      exact indepFun_of_factors_range_Ico hw_meas hw_indep (k + r) (k + r + 1)
        (hφ.comp ((measurable_toEuclideanLin _).comp (measurable_blockNoise A B K₀ k r)))
        (fun _ _ hu ↦ congrArg (fun v ↦ φ (Matrix.toEuclideanLin _ v))
          (blockNoise_congr_of_mem_Ico A B K₀ fun s hs ↦ hu s (Finset.mem_Ico.mp hs).2))
        (hψ.comp (measurable_pi_apply (k + r)))
        (fun _ _ hu ↦ congrArg ψ (hu (k + r) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)))
    have hmeas_P : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P₀ v) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).continuous.norm.measurable
    have hX_cub := integrable_cubic_posDef_of_memLp4 P₀ hX_mem4
    have hY_cub := integrable_cubic_posDef_of_memLp4 P₀ hY_mem4
    have hind_cY := hind_fn (fun x : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P₀ x ^ 2 • x)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ y)
      ((hmeas_P.pow_const 2).smul measurable_id) measurable_id
    have hind_cX := hind_fn (fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P₀ y ^ 2 • y)
      measurable_id ((hmeas_P.pow_const 2).smul measurable_id)
    have hc1_eq : (fun ω ↦ posDefVecNorm P₀ (X ω) ^ 2 * htWeightedInner P₀ (X ω) (Y ω)) =
        fun ω ↦ htWeightedInner P₀ (posDefVecNorm P₀ (X ω) ^ 2 • X ω) (Y ω) := by
      ext ω; simp [map_smul, smul_eq_mul]
    have hc2_eq : (fun ω ↦ htWeightedInner P₀ (X ω) (Y ω) * posDefVecNorm P₀ (Y ω) ^ 2) =
        fun ω ↦ htWeightedInner P₀ (X ω) (posDefVecNorm P₀ (Y ω) ^ 2 • Y ω) := by
      ext ω; simp [map_smul, smul_eq_mul, mul_comm]
    have hc1_int : Integrable (fun ω ↦
        posDefVecNorm P₀ (X ω) ^ 2 * htWeightedInner P₀ (X ω) (Y ω)) μ := by
      rw [hc1_eq]; exact hind_cY.integrable_bilin hX_cub (hY_mem4.integrable (by norm_num)) _
    have hc2_int : Integrable (fun ω ↦
        htWeightedInner P₀ (X ω) (Y ω) * posDefVecNorm P₀ (Y ω) ^ 2) μ := by
      rw [hc2_eq]; exact hind_cX.integrable_bilin (hX_mem4.integrable (by norm_num)) hY_cub _
    have hc1_zero : ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 * htWeightedInner P₀ (X ω) (Y ω) ∂μ = 0 := by
      rw [hc1_eq, hind_cY.integral_bilin hX_cub (hY_mem4.integrable (by norm_num))
        (htWeightedInner P₀), hw_mean (k + r), map_zero]
    have hc2_zero : ∫ ω, htWeightedInner P₀ (X ω) (Y ω) * posDefVecNorm P₀ (Y ω) ^ 2 ∂μ = 0 := by
      rw [hc2_eq, hind_cX.integral_bilin (hX_mem4.integrable (by norm_num)) hY_cub
        (htWeightedInner P₀), hX_mean, map_zero, zero_apply]
    have hind_sq := hind_fn (fun x : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P₀ x ^ 2)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P₀ y ^ 2)
      (hmeas_P.pow_const 2) (hmeas_P.pow_const 2)
    have hX2_int := integrable_posDefVecNorm_sq P₀ (hX_mem4.mono_exponent (by norm_num))
    have hY2_int := integrable_posDefVecNorm_sq P₀ (hY_mem4.mono_exponent (by norm_num))
    have hX2Y2_int := hind_sq.integrable_mul hX2_int hY2_int
    have hX4_int := integrable_posDefVecNorm_pow_four P₀ hX_mem4
    have hY4_int := integrable_posDefVecNorm_pow_four P₀ hY_mem4
    have hnext_int :=
      integrable_posDefVecNorm_pow_four P₀ (memLp_blockNoise A B K₀ hw_mem4 k (r + 1))
    have hpt : ∀ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) ^ 4 ≤
        posDefVecNorm P₀ (X ω) ^ 4 +
          4 * (posDefVecNorm P₀ (X ω) ^ 2 * htWeightedInner P₀ (X ω) (Y ω)) +
          6 * (posDefVecNorm P₀ (X ω) ^ 2 * posDefVecNorm P₀ (Y ω) ^ 2) +
          4 * (htWeightedInner P₀ (X ω) (Y ω) * posDefVecNorm P₀ (Y ω) ^ 2) +
          posDefVecNorm P₀ (Y ω) ^ 4 := fun ω ↦ by
      have hsq : posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) ^ 2 =
          posDefVecNorm P₀ (X ω) ^ 2 + 2 * htWeightedInner P₀ (X ω) (Y ω) +
            posDefVecNorm P₀ (Y ω) ^ 2 := by
        rw [blockNoise_succ, htPosDefVecNorm_add_sq_eq]
      have h4 : posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) ^ 4 =
          (posDefVecNorm P₀ (X ω) ^ 2 + 2 * htWeightedInner P₀ (X ω) (Y ω) +
            posDefVecNorm P₀ (Y ω) ^ 2) ^ 2 := by rw [← hsq]; ring
      rw [h4]; linarith [htWeightedInner_sq_le P₀ (X ω) (Y ω)]
    have hmono := integral_mono hnext_int
      ((((hX4_int.add (hc1_int.const_mul 4)).add (hX2Y2_int.const_mul 6)).add
        (hc2_int.const_mul 4)).add hY4_int) hpt
    have hrhs_eq : (∫ ω, (posDefVecNorm P₀ (X ω) ^ 4 +
          4 * (posDefVecNorm P₀ (X ω) ^ 2 * htWeightedInner P₀ (X ω) (Y ω)) +
          6 * (posDefVecNorm P₀ (X ω) ^ 2 * posDefVecNorm P₀ (Y ω) ^ 2) +
          4 * (htWeightedInner P₀ (X ω) (Y ω) * posDefVecNorm P₀ (Y ω) ^ 2) +
          posDefVecNorm P₀ (Y ω) ^ 4) ∂μ) =
        (∫ ω, posDefVecNorm P₀ (X ω) ^ 4 ∂μ) +
          6 * (∫ ω, posDefVecNorm P₀ (X ω) ^ 2 * posDefVecNorm P₀ (Y ω) ^ 2 ∂μ) +
          ∫ ω, posDefVecNorm P₀ (Y ω) ^ 4 ∂μ := by
      have h1 := integral_add (((hX4_int.add (hc1_int.const_mul 4)).add (hX2Y2_int.const_mul 6)).add
        (hc2_int.const_mul 4)) hY4_int
      have h2 := integral_add ((hX4_int.add (hc1_int.const_mul 4)).add (hX2Y2_int.const_mul 6))
        (hc2_int.const_mul 4)
      have h3 := integral_add (hX4_int.add (hc1_int.const_mul 4)) (hX2Y2_int.const_mul 6)
      have h4 := integral_add hX4_int (hc1_int.const_mul 4)
      simp only [Pi.add_apply, Pi.mul_apply, integral_const_mul] at h1 h2 h3 h4
      rw [h1, h2, h3, h4, hc1_zero, hc2_zero]
      ring
    have hX4_le : ∫ ω, posDefVecNorm P₀ (X ω) ^ 4 ∂μ ≤ ρ₀ ^ 2 * M_sharp := by
      calc ∫ ω, posDefVecNorm P₀ (X ω) ^ 4 ∂μ
          ≤ ∫ ω, ρ₀ ^ 2 * posDefVecNorm P₀ (B_r ω) ^ 4 ∂μ :=
            integral_mono hX4_int ((integrable_posDefVecNorm_pow_four P₀ hB_mem4).const_mul _)
              fun ω ↦ by
                have h2 := posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub
                  hP₀.posSemidef hdec₀ (B_r ω)
                calc posDefVecNorm P₀ (X ω) ^ 4 = (posDefVecNorm P₀ (X ω) ^ 2) ^ 2 := by ring
                  _ ≤ (ρ₀ * posDefVecNorm P₀ (B_r ω) ^ 2) ^ 2 :=
                      pow_le_pow_left₀ (sq_nonneg _) h2 2
                  _ = ρ₀ ^ 2 * posDefVecNorm P₀ (B_r ω) ^ 4 := by ring
        _ = ρ₀ ^ 2 * ∫ ω, posDefVecNorm P₀ (B_r ω) ^ 4 ∂μ := integral_const_mul _ _
        _ ≤ ρ₀ ^ 2 * M_sharp := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    have hXY2_le : ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 * posDefVecNorm P₀ (Y ω) ^ 2 ∂μ ≤
        ρ₀ * ((W * P₀).trace / (1 - ρ₀)) * (W * P₀).trace := by
      rw [hind_sq.integral_fun_mul_eq_mul_integral hX2_int.aestronglyMeasurable
        hY2_int.aestronglyMeasurable]
      have hY2_eq : ∫ ω, posDefVecNorm P₀ (Y ω) ^ 2 ∂μ = (W * P₀).trace := by
        simpa [Y, blockNoise_one, blockNoiseCov_def] using
          integral_posDefVecNorm_blockNoise_sq A B K₀ hP₀.posSemidef hw_indep
            (fun m ↦ (hw_mem4 m).mono_exponent (by norm_num)) hw_mean hw_cov (k + r) 1
      have hX2_le : ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 ∂μ ≤ ρ₀ * ((W * P₀).trace / (1 - ρ₀)) := by
        calc ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 ∂μ
            ≤ ∫ ω, ρ₀ * posDefVecNorm P₀ (B_r ω) ^ 2 ∂μ :=
              integral_mono hX2_int ((integrable_posDefVecNorm_sq P₀
                (hB_mem4.mono_exponent (by norm_num))).const_mul _) fun ω ↦
                posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP₀.posSemidef hdec₀ (B_r ω)
          _ = ρ₀ * ∫ ω, posDefVecNorm P₀ (B_r ω) ^ 2 ∂μ := integral_const_mul _ _
          _ ≤ ρ₀ * ((W * P₀).trace / (1 - ρ₀)) := mul_le_mul_of_nonneg_left
              (blockNoise_posDefVecNorm_sq_le A B K₀ hP₀ hρ₀ hdec₀ hw_meas hw_indep hw_mem4 hw_mean
                hw_cov k r) hρ₀.1.le
      rw [hY2_eq]
      exact mul_le_mul_of_nonneg_right hX2_le htr_nn
    have hY4_le : ∫ ω, posDefVecNorm P₀ (Y ω) ^ 4 ∂μ ≤ ‖P₀‖ ^ 2 * μ₄ := by
      have hw4_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) μ := by
        simpa [ENNReal.toReal_ofNat] using hY_mem4.integrable_norm_rpow (by norm_num) (by norm_num)
      calc ∫ ω, posDefVecNorm P₀ (Y ω) ^ 4 ∂μ
          ≤ ∫ ω, ‖P₀‖ ^ 2 * ‖Y ω‖ ^ 4 ∂μ :=
            integral_mono hY4_int (hw4_int.const_mul _) fun ω ↦ by
              calc posDefVecNorm P₀ (Y ω) ^ 4 = (posDefVecNorm P₀ (Y ω) ^ 2) ^ 2 := by ring
                _ ≤ (‖P₀‖ * ‖Y ω‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _)
                    (posDefVecNorm_sq_le_opNorm_mul_sq hP₀.posSemidef (Y ω)) 2
                _ = ‖P₀‖ ^ 2 * ‖Y ω‖ ^ 4 := by ring
        _ = ‖P₀‖ ^ 2 * ∫ ω, ‖Y ω‖ ^ 4 ∂μ := integral_const_mul _ _
        _ ≤ ‖P₀‖ ^ 2 * μ₄ := mul_le_mul_of_nonneg_left (hw_four (k + r)) (sq_nonneg _)
    have halg : ρ₀ ^ 2 * M_sharp + 6 * (ρ₀ * ((W * P₀).trace / (1 - ρ₀)) * (W * P₀).trace) +
        ‖P₀‖ ^ 2 * μ₄ = M_sharp := by
      dsimp [M_sharp]; field_simp [h1m.ne', h1m2.ne']; ring
    have hstep1 : ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) ^ 4 ∂μ ≤
        (∫ ω, posDefVecNorm P₀ (X ω) ^ 4 ∂μ) +
          6 * (∫ ω, posDefVecNorm P₀ (X ω) ^ 2 * posDefVecNorm P₀ (Y ω) ^ 2 ∂μ) +
          ∫ ω, posDefVecNorm P₀ (Y ω) ^ 4 ∂μ := by
      calc ∫ ω, posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k (r + 1)) ^ 4 ∂μ
          ≤ ∫ ω, (posDefVecNorm P₀ (X ω) ^ 4 +
              4 * (posDefVecNorm P₀ (X ω) ^ 2 * htWeightedInner P₀ (X ω) (Y ω)) +
              6 * (posDefVecNorm P₀ (X ω) ^ 2 * posDefVecNorm P₀ (Y ω) ^ 2) +
              4 * (htWeightedInner P₀ (X ω) (Y ω) * posDefVecNorm P₀ (Y ω) ^ 2) +
              posDefVecNorm P₀ (Y ω) ^ 4) ∂μ := hmono
        _ = _ := hrhs_eq
    linarith [hstep1, hX4_le, hXY2_le, hY4_le, halg]

/-- Uniform fourth-moment bound on the transformed disturbance $\tilde{w}_j$ under `P₀`
(`proof_opt.tex`, `\label{lemma:fourth_order_moment_of_response}`), proved without symmetry. -/
theorem transformedNoise_fourth_moment_le_repaired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P₀ W : Matrix (Fin n) (Fin n) ℝ)
    (M ρ₀ μ₄ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hw_meas : ∀ s, Measurable (w s)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ s, MemLp (w s) 4 μ) (hw_mean : ∀ s, ∫ ω, w s ω ∂μ = 0)
    (hw_cov : ∀ s, TauCeti.covMatrix (μ.map (w s)) = W)
    (hw_four : ∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ ≤ μ₄) (j : ℕ) :
    ∫ ω, posDefVecNorm P₀ (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ∂μ ≤
      ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
        6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀)) := by
  classical
  set M_sharp : ℝ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
    6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let N : ℕ := j * (t + 1) + 1
  let A₀ : ℕ → Set Ω := fun k ↦
    (fun ω s ↦ w s ω) ⁻¹' {u | renewalNoFallbackPred A B K₁ K₀ M t j k u}
  let A₁ : ℕ → Set Ω := fun k ↦
    (fun ω s ↦ w s ω) ⁻¹' {u | renewalFallbackPred A B K₁ K₀ M t j k u}
  have hA₀_meas : ∀ k, MeasurableSet (A₀ k) := fun k ↦
    (measurableSet_renewalNoFallbackPred A B K₁ K₀ M t j k).preimage hw_path
  have hA₁_meas : ∀ k, MeasurableSet (A₁ k) := fun k ↦
    (measurableSet_renewalFallbackPred A B K₁ K₀ M t j k).preimage hw_path
  let X₀ : ℕ → Ω → ℝ := fun k ω ↦ posDefVecNorm P₀ (w k ω) ^ 4
  let X₁ : ℕ → Ω → ℝ := fun k ω ↦ posDefVecNorm P₀ (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 4
  have hnorm_p : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P₀ v) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P₀)).continuous.norm.measurable
  have hX₀_int : ∀ k, Integrable (X₀ k) μ := fun k ↦
    integrable_posDefVecNorm_pow_four P₀ (hw_mem4 k)
  have hX₁_int : ∀ k, Integrable (X₁ k) μ := fun k ↦
    integrable_posDefVecNorm_pow_four P₀ (memLp_blockNoise A B K₀ hw_mem4 k t)
  have hind₀ : ∀ k, IndepFun ((A₀ k).indicator 1) (X₀ k) μ := fun k ↦ by
    have h := indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep j k (k + 1) false
      (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ _ ↦ rfl)
      (g := fun u ↦ posDefVecNorm P₀ (u k) ^ 4)
      ((hnorm_p.comp (measurable_pi_apply k)).pow_const 4)
      (fun u₁ u₂ hu ↦ by simp [hu k (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩)]) 0
    have hind_eq : (fun ω ↦ if renewalNoFallbackPred A B K₁ K₀ M t j k (fun u ↦ w u ω)
        then (1 : ℝ) else 0) = (A₀ k).indicator 1 := by
      ext ω; simp [A₀, Set.indicator_apply]
    simpa only [Bool.false_eq_true, ↓reduceIte, hind_eq] using h
  have hind₁ : ∀ k, IndepFun ((A₁ k).indicator 1) (X₁ k) μ := fun k ↦ by
    have h := indepFun_renewalBranch A B K₁ K₀ M ht hw_meas hw_indep j k (k + t) true
      (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ _ ↦ rfl)
      (g := fun u ↦ posDefVecNorm P₀ (blockNoise A B K₀ u k t) ^ 4)
      ((hnorm_p.comp (measurable_blockNoise A B K₀ k t)).pow_const 4)
      (fun _ _ hu ↦ by rw [blockNoise_congr_of_mem_Ico A B K₀ hu]) 0
    have hind_eq : (fun ω ↦ if renewalFallbackPred A B K₁ K₀ M t j k (fun u ↦ w u ω)
        then (1 : ℝ) else 0) = (A₁ k).indicator 1 := by
      ext ω; simp [A₁, Set.indicator_apply]
    simpa only [↓reduceIte, hind_eq] using h
  have hpart_one : (fun _ : Ω ↦ (1 : ℝ)) = fun ω ↦ ∑ k ∈ Finset.range N,
      ((A₀ k).indicator (fun _ ↦ (1 : ℝ)) + (A₁ k).indicator (fun _ ↦ (1 : ℝ))) ω := by
    ext ω
    simp only [Pi.add_apply]
    let k₀ := renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j
    have hk₀_mem : k₀ ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ j))
    symm
    rw [Finset.sum_eq_single k₀]
    · by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j)‖ < M
      · have h0 : ω ∈ A₀ k₀ := ⟨rfl, hlt⟩
        have h1 : ω ∉ A₁ k₀ := fun h ↦ h.2 hlt
        simp [h0, h1]
      · have h0 : ω ∉ A₀ k₀ := fun h ↦ hlt h.2
        have h1 : ω ∈ A₁ k₀ := ⟨rfl, hlt⟩
        simp [h0, h1]
    · intro k _ hne
      have h0 : ω ∉ A₀ k := fun h ↦ hne h.1.symm
      have h1 : ω ∉ A₁ k := fun h ↦ hne h.1.symm
      simp [h0, h1]
    · intro hnot; exact (hnot hk₀_mem).elim
  have hpart_fn : (fun ω ↦ posDefVecNorm P₀
      (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4) =
      fun ω ↦ ∑ k ∈ Finset.range N,
        ((A₀ k).indicator 1 ω * X₀ k ω + (A₁ k).indicator 1 ω * X₁ k ω) := by
    ext ω
    let k₀ := renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j
    have hk₀_mem : k₀ ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (renewalIndex_le_mul_succ A B K₁ K₀ M t _ j))
    symm
    rw [Finset.sum_eq_single k₀]
    · by_cases hlt : ‖Matrix.toEuclideanLin (K₁ - K₀)
          (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j)‖ < M
      · have h0 : ω ∈ A₀ k₀ := ⟨rfl, hlt⟩
        have h1 : ω ∉ A₁ k₀ := fun h ↦ h.2 hlt
        rw [transformedNoise_def, ite_eq_left hlt]
        simp [h0, h1, X₀, k₀]
      · have h0 : ω ∉ A₀ k₀ := fun h ↦ hlt h.2
        have h1 : ω ∈ A₁ k₀ := ⟨rfl, hlt⟩
        rw [transformedNoise_def, ite_eq_right hlt]
        simp [h0, h1, X₁, k₀]
    · intro k _ hne
      have h0 : ω ∉ A₀ k := fun h ↦ hne h.1.symm
      have h1 : ω ∉ A₁ k := fun h ↦ hne h.1.symm
      simp [h0, h1]
    · intro hnot; exact (hnot hk₀_mem).elim
  have hint_one : ∀ k ∈ Finset.range N,
      Integrable ((A₀ k).indicator (fun _ ↦ (1 : ℝ)) +
        (A₁ k).indicator (fun _ ↦ (1 : ℝ))) μ := fun k _ ↦
    ((integrable_const (1 : ℝ)).indicator (hA₀_meas k)).add
      ((integrable_const (1 : ℝ)).indicator (hA₁_meas k))
  have hsum_meas : ∑ k ∈ Finset.range N, (μ.real (A₀ k) + μ.real (A₁ k)) = 1 := by
    have h1 := congrArg (fun f ↦ ∫ ω, f ω ∂μ) hpart_one
    rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ hint_one] at h1
    have hterm : ∀ k ∈ Finset.range N,
        ∫ ω, ((A₀ k).indicator (fun _ ↦ (1 : ℝ)) +
          (A₁ k).indicator (fun _ ↦ (1 : ℝ))) ω ∂μ = μ.real (A₀ k) + μ.real (A₁ k) :=
      fun k _ ↦ by
        simp only [Pi.add_apply]
        rw [integral_add ((integrable_const (1 : ℝ)).indicator (hA₀_meas k))
            ((integrable_const (1 : ℝ)).indicator (hA₁_meas k)),
          integral_indicator_const (1 : ℝ) (hA₀_meas k),
          integral_indicator_const (1 : ℝ) (hA₁_meas k),
          smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [Finset.sum_congr rfl hterm] at h1
    exact h1.symm
  have hint_term : ∀ k ∈ Finset.range N, Integrable (fun ω ↦
      (A₀ k).indicator 1 ω * X₀ k ω + (A₁ k).indicator 1 ω * X₁ k ω) μ := fun k _ ↦
    ((hind₀ k).integrable_mul ((integrable_const 1).indicator (hA₀_meas k)) (hX₀_int k)).add
      ((hind₁ k).integrable_mul ((integrable_const 1).indicator (hA₁_meas k)) (hX₁_int k))
  have hX₀_le : ∀ k, ∫ ω, X₀ k ω ∂μ ≤ M_sharp := fun k ↦ by
    simpa [X₀, blockNoise_one] using blockNoise_fourth_moment_le_repaired A B K₀ P₀ W ρ₀ μ₄ w
      hP₀ hρ₀ hdec₀ hw_meas hw_indep hw_mem4 hw_mean hw_cov hw_four k 1
  have hX₁_le : ∀ k, ∫ ω, X₁ k ω ∂μ ≤ M_sharp := fun k ↦
    blockNoise_fourth_moment_le_repaired A B K₀ P₀ W ρ₀ μ₄ w hP₀ hρ₀ hdec₀ hw_meas hw_indep
      hw_mem4 hw_mean hw_cov hw_four k t
  rw [hpart_fn, integral_finsetSum _ hint_term]
  calc ∑ k ∈ Finset.range N, ∫ ω, ((A₀ k).indicator 1 ω * X₀ k ω +
          (A₁ k).indicator 1 ω * X₁ k ω) ∂μ
      = ∑ k ∈ Finset.range N, (μ.real (A₀ k) * ∫ ω, X₀ k ω ∂μ +
          μ.real (A₁ k) * ∫ ω, X₁ k ω ∂μ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hadd := integral_add
            ((hind₀ k).integrable_mul ((integrable_const 1).indicator (hA₀_meas k)) (hX₀_int k))
            ((hind₁ k).integrable_mul ((integrable_const 1).indicator (hA₁_meas k)) (hX₁_int k))
          simp only [Pi.mul_apply] at hadd
          rw [hadd,
            (hind₀ k).integral_fun_mul_eq_mul_integral
              ((integrable_const 1).indicator (hA₀_meas k)).aestronglyMeasurable
              (hX₀_int k).aestronglyMeasurable,
            (hind₁ k).integral_fun_mul_eq_mul_integral
              ((integrable_const 1).indicator (hA₁_meas k)).aestronglyMeasurable
              (hX₁_int k).aestronglyMeasurable,
            integral_indicator_one (hA₀_meas k), integral_indicator_one (hA₁_meas k)]
    _ ≤ ∑ k ∈ Finset.range N, (μ.real (A₀ k) * M_sharp + μ.real (A₁ k) * M_sharp) :=
          Finset.sum_le_sum fun k _ ↦ add_le_add
            (mul_le_mul_of_nonneg_left (hX₀_le k) ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left (hX₁_le k) ENNReal.toReal_nonneg)
    _ = (∑ k ∈ Finset.range N, (μ.real (A₀ k) + μ.real (A₁ k))) * M_sharp := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = M_sharp := by rw [hsum_meas, one_mul]

/-- **Repaired Lemma 6 (Symmetry-Free)** (`proof_opt.tex`, `\label{lemma:EV2_heavytail}`):
uniform fourth-moment bound on the transformed state $\tilde{x}_j$ without any distributional
symmetry hypothesis, proved via Jensen's inequality on `transformedState_norm_le_sum`. -/
theorem lemma_ev2_heavytail_repaired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P₀ P W : Matrix (Fin n) (Fin n) ℝ)
    (M ρ₀ ρ μ₄ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ s, Measurable (w s)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ s, MemLp (w s) 4 μ) (hw_mean : ∀ s, ∫ ω, w s ω ∂μ = 0)
    (hw_cov : ∀ s, TauCeti.covMatrix (μ.map (w s)) = W)
    (hw_four : ∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ ≤ μ₄) (j : ℕ) :
    let μtilde₄ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
      6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
    ∫ ω, posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ∂μ ≤
      posDefMatNorm P₀ P ^ 2 * μtilde₄ / (1 - ρ ^ (1 / 2 : ℝ)) ^ 4 := by
  intro μtilde₄
  have htr_nn := trace_cov_nonneg A B hP₀ hw_indep hw_mem4 hw_mean hw_cov
  have hμ₄_nn : 0 ≤ μ₄ :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (w 0 ω)) 4).trans (hw_four 0)
  have hμtilde₄_nn : 0 ≤ μtilde₄ := muTilde4_nonneg hρ₀ hμ₄_nn
  set σ : ℝ := ρ ^ (1 / 2 : ℝ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hρ.1 _
  have hσ_lt : σ < 1 := Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num)
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ_lt
  rcases eq_or_ne j 0 with rfl | hj_ne
  · simp [div_nonneg (mul_nonneg (sq_nonneg _) hμtilde₄_nn) (pow_nonneg h1mσ.le 4)]
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne
  set S : ℝ := ∑ s ∈ Finset.range j, σ ^ (j - 1 - s)
  have hS_pos : 0 < S := Finset.sum_pos' (fun _ _ ↦ pow_nonneg hσ_pos.le _)
    ⟨j - 1, Finset.mem_range.mpr (Nat.sub_lt hj_pos Nat.one_pos), by simp⟩
  have hS_le : S ≤ (1 - σ)⁻¹ := by
    have hrefl : S = ∑ m ∈ Finset.range j, σ ^ m := by
      simpa [S] using Finset.sum_range_reflect (fun m ↦ σ ^ m) j
    rw [hrefl, geom_sum_eq hσ_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hσ_pos.le j]) h1mσ.le
  have hpt : ∀ ω, posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ≤
      S ^ 3 * ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) *
        posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4 := fun ω ↦ by
    have h4 := pow_le_pow_left₀ (posDefVecNorm_nonneg P _)
      (transformedState_norm_le_sum A B K₁ K₀ hP.posSemidef hρ.1 hdec_K₁ hdec_K₀t M
        (fun s ↦ w s ω) j) 4
    have hj := ConvexOn.map_sum_le (convexOn_pow 4)
      (fun _ _ ↦ div_nonneg (pow_nonneg hσ_pos.le _) hS_pos.le)
      (by rw [← Finset.sum_div, div_self hS_pos.ne'])
      (fun s _ ↦ posDefVecNorm_nonneg P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s))
    simp only [smul_eq_mul] at hj
    have hfac : ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) =
        S * ∑ s ∈ Finset.range j, (σ ^ (j - 1 - s) / S) *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; field_simp [hS_pos.ne']
    rw [hfac, mul_pow] at h4
    calc posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4
        ≤ S ^ 4 * (∑ s ∈ Finset.range j, (σ ^ (j - 1 - s) / S) *
            posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s)) ^ 4 := h4
      _ ≤ S ^ 4 * ∑ s ∈ Finset.range j, (σ ^ (j - 1 - s) / S) *
            posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4 :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ = S ^ 3 * ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) *
            posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_; field_simp [hS_pos.ne']
  have hint_wtilde4 : ∀ s, Integrable (fun ω ↦
      posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4) μ := fun s ↦
    integrable_posDefVecNorm_pow_four P
      (memLp_transformedNoise_four A B K₁ K₀ M t hw_meas hw_mem4 s)
  have hwtilde_P_le : ∀ s, ∫ ω, posDefVecNorm P
      (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4 ∂μ ≤
      posDefMatNorm P₀ P ^ 2 * μtilde₄ := fun s ↦
    posDefVecNorm_pow_four_integral_le hP₀ hP
      (memLp_transformedNoise_four A B K₁ K₀ M t hw_meas hw_mem4 s)
      (transformedNoise_fourth_moment_le_repaired A B K₁ K₀ P₀ W M ρ₀ μ₄ ht w hP₀ hρ₀ hdec₀
        hw_meas hw_indep hw_mem4 hw_mean hw_cov hw_four s)
  calc ∫ ω, posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ∂μ
      ≤ ∫ ω, S ^ 3 * ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4 ∂μ :=
        integral_mono
          (integrable_posDefVecNorm_pow_four P
            (memLp_transformedState_four A B K₁ K₀ M t hw_meas hw_mem4 j))
          ((integrable_finsetSum _ fun s _ ↦ (hint_wtilde4 s).const_mul _).const_mul _) hpt
    _ = S ^ 3 * ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) *
          ∫ ω, posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ (hint_wtilde4 s).const_mul _]
        simp_rw [integral_const_mul]
    _ ≤ S ^ 3 * ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) * (posDefMatNorm P₀ P ^ 2 * μtilde₄) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hwtilde_P_le s) (pow_nonneg hσ_pos.le _)) (by positivity)
    _ = S ^ 4 * (posDefMatNorm P₀ P ^ 2 * μtilde₄) := by rw [← Finset.sum_mul]; dsimp [S]; ring
    _ ≤ ((1 - σ)⁻¹) ^ 4 * (posDefMatNorm P₀ P ^ 2 * μtilde₄) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS_pos.le hS_le 4)
          (mul_nonneg (sq_nonneg _) hμtilde₄_nn)
    _ = posDefMatNorm P₀ P ^ 2 * μtilde₄ / (1 - σ) ^ 4 := by field_simp [h1mσ.ne']

/-- **Repaired Lemma 6 (Symmetric Variant)** (`proof_opt.tex`, `\label{lemma:EV2_heavytail}`):
under the additional distributional symmetry hypothesis $w_k \stackrel{d}{=} -w_k$, invokes
`transformedState_fourth_moment_bound` to obtain the paper's $\tilde{\mathcal{Q}}$ bound with
$\tilde{\mu}_{4,\mathrm{sharp}}$. -/
theorem lemma_ev2_heavytail_repaired_of_symm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P₀ P W : Matrix (Fin n) (Fin n) ℝ)
    (M ρ₀ ρ μ₄ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ s, Measurable (w s)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ s, MemLp (w s) 4 μ) (hw_mean : ∀ s, ∫ ω, w s ω ∂μ = 0)
    (hw_cov : ∀ s, TauCeti.covMatrix (μ.map (w s)) = W)
    (hw_four : ∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ ≤ μ₄)
    (hw_symm : ∀ s, μ.map (-w s) = μ.map (w s)) (j : ℕ) :
    let μtilde₄ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
      6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
    let c₂ := (steadyStateNoiseCov A B K₀ W * P).trace
    let c₄ := posDefMatNorm P₀ P ^ 2 * μtilde₄
    ∫ ω, posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j) ^ 4 ∂μ ≤
      (6 * ρ * c₂ ^ 2 + (1 - ρ) * c₄) / ((1 - ρ) * (1 - ρ ^ 2)) := by
  intro μtilde₄ c₂ c₄
  have htr_nn := trace_cov_nonneg A B hP₀ hw_indep hw_mem4 hw_mean hw_cov
  have hμ₄_nn : 0 ≤ μ₄ :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (w 0 ω)) 4).trans (hw_four 0)
  have hc₄_nn : 0 ≤ c₄ := mul_nonneg (sq_nonneg _) (muTilde4_nonneg hρ₀ hμ₄_nn)
  have hmem2 : ∀ s, MemLp (w s) 2 μ := fun s ↦ (hw_mem4 s).mono_exponent (by norm_num)
  have hW_psd : W.PosSemidef := by
    have heq : ProbabilityTheory.secondMomentMatrix μ (w 0) = W := by
      rw [ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer (hmem2 0), hw_cov 0,
        hw_mean 0]
      ext i j; simp
    exact heq ▸ ProbabilityTheory.posSemidef_secondMomentMatrix (hmem2 0)
  have hstab : (A + B * K₀).IsSchurStable := by
    have hQ_pd : (Matrix.steinLinearMap (A + B * K₀) P₀).PosDef := by
      have heq : Matrix.steinLinearMap (A + B * K₀) P₀ =
          (1 - ρ₀) • P₀ + (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)) := by
        rw [Matrix.steinLinearMap_apply, sub_smul, one_smul]; abel
      exact heq ▸ (hP₀.smul (sub_pos.mpr hρ₀.2)).add hdec₀
    exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨P₀, _, hP₀, hQ_pd, rfl⟩
  have hbn_sq_le : ∀ r k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 2 ∂μ ≤ c₂ := fun r k ↦
    integral_posDefVecNorm_blockNoise_sq_le A B K₀ hP.posSemidef hW_psd hstab hw_indep hmem2
      hw_mean hw_cov k r
  have hw_sq_le : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 2 ∂μ ≤ c₂ := fun k ↦ by
    simpa [blockNoise_one] using hbn_sq_le 1 k
  have hc₂_nn : 0 ≤ c₂ :=
    (integral_nonneg fun ω ↦ sq_nonneg (posDefVecNorm P (w 0 ω))).trans (hw_sq_le 0)
  have hbn_four_le : ∀ r k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k r) ^ 4 ∂μ ≤ c₄ := fun r k ↦
    posDefVecNorm_pow_four_integral_le hP₀ hP (memLp_blockNoise A B K₀ hw_mem4 k r)
      (blockNoise_fourth_moment_le_repaired A B K₀ P₀ W ρ₀ μ₄ w hP₀ hρ₀ hdec₀ hw_meas hw_indep
        hw_mem4 hw_mean hw_cov hw_four k r)
  have hw_four_le : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤ c₄ := fun k ↦ by
    simpa [blockNoise_one] using hbn_four_le 1 k
  exact transformedState_fourth_moment_bound A B K₁ K₀ P M ρ c₂ c₄ t w hP hρ ht hdec_K₁
    hdec_K₀t hw_meas hw_indep hw_mem4 hw_mean hw_symm hc₂_nn hc₄_nn hw_sq_le (hbn_sq_le t)
    hw_four_le (hbn_four_le t) j

/-- **Repaired Lemma 7** (`proof_opt.tex`, `\label{lemma:escape_prob_heavytail}`):
polynomial escape-probability bound $\mathbb{P}(\|\tilde{x}_j\| \ge a) \le
\frac{\|P^{-1}\|^2 \|P\|_{P_0}^2 \tilde{\mu}_{4,\mathrm{sharp}}}
{(1 - \rho^{1/4})^4 (1 - \rho) a^4}$, including the missing $\|P^{-1}\|^2$ factor and valid
without distributional symmetry. -/
theorem lemma_escape_prob_heavytail_repaired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P₀ P W : Matrix (Fin n) (Fin n) ℝ)
    (M ρ₀ ρ μ₄ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hP : P.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1) (hρ : 0 < ρ ∧ ρ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (hw_meas : ∀ s, Measurable (w s)) (hw_indep : iIndepFun w μ)
    (hw_mem4 : ∀ s, MemLp (w s) 4 μ) (hw_mean : ∀ s, ∫ ω, w s ω ∂μ = 0)
    (hw_cov : ∀ s, TauCeti.covMatrix (μ.map (w s)) = W)
    (hw_four : ∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂μ ≤ μ₄) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    let μtilde₄ := ‖P₀‖ ^ 2 * μ₄ / (1 - ρ₀ ^ 2) +
      6 * ρ₀ * (W * P₀).trace ^ 2 / ((1 - ρ₀ ^ 2) * (1 - ρ₀))
    μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} ≤
      ‖P⁻¹‖ ^ 2 * posDefMatNorm P₀ P ^ 2 * μtilde₄ /
        ((1 - ρ ^ (1 / 4 : ℝ)) ^ 4 * (1 - ρ) * a ^ 4) := by
  intro μtilde₄
  have htr_nn := trace_cov_nonneg A B hP₀ hw_indep hw_mem4 hw_mean hw_cov
  have hμ₄_nn : 0 ≤ μ₄ :=
    (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg (w 0 ω)) 4).trans (hw_four 0)
  have hμtilde₄_nn : 0 ≤ μtilde₄ := muTilde4_nonneg hρ₀ hμ₄_nn
  set σ : ℝ := ρ ^ (1 / 4 : ℝ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hρ.1 _
  have hσ_lt : σ < 1 := Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num)
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ_lt
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hrhs_nn : 0 ≤ ‖P⁻¹‖ ^ 2 * posDefMatNorm P₀ P ^ 2 * μtilde₄ /
      ((1 - σ) ^ 4 * (1 - ρ) * a ^ 4) := by positivity
  by_cases hPinv : ‖P⁻¹‖ = 0
  · have hempty : {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} = ∅ := by
      ext ω
      have hle := norm_le_sqrt_inv_opNorm_mul_posDefVecNorm hP
        (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j)
      simp only [hPinv, Real.sqrt_zero, zero_mul] at hle
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith
    rw [hempty, measureReal_empty]
    exact hrhs_nn
  have hPinv_pos : 0 < ‖P⁻¹‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPinv)
  set b : ℝ := a / Real.sqrt ‖P⁻¹‖
  have hb_pos : 0 < b := div_pos ha (Real.sqrt_pos.mpr hPinv_pos)
  have hsub_b : {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖} ⊆
      {ω | b ≤ posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j)} :=
    fun ω hω ↦ (div_le_iff₀' (Real.sqrt_pos.mpr hPinv_pos)).mpr
      (hω.trans (norm_le_sqrt_inv_opNorm_mul_posDefVecNorm hP _))
  rcases eq_or_ne j 0 with rfl | hj_ne
  · have hempty : {ω | b ≤ posDefVecNorm P
        (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 0)} = ∅ := by
      ext ω; simp [not_le.mpr hb_pos]
    calc μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 0‖}
        ≤ μ.real {ω | b ≤ posDefVecNorm P
            (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) 0)} :=
          measureReal_mono hsub_b (measure_ne_top μ _)
      _ = 0 := by rw [hempty, measureReal_empty]
      _ ≤ _ := hrhs_nn
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne
  have hσ_sq : σ ^ 2 = ρ ^ (1 / 2 : ℝ) := by
    dsimp [σ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.1.le]; norm_num
  have hσ_pow4 : σ ^ 4 = ρ := by
    dsimp [σ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.1.le]; norm_num
  have hsum_w : ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) * ((1 - σ) * b) < b := by
    have hrefl : ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) = ∑ m ∈ Finset.range j, σ ^ m := by
      simpa using Finset.sum_range_reflect (fun m ↦ σ ^ m) j
    have hgeom : (∑ s ∈ Finset.range j, σ ^ (j - 1 - s)) * (1 - σ) = 1 - σ ^ j := by
      rw [hrefl, geom_sum_eq hσ_lt.ne]
      have hne : σ - 1 ≠ 0 := by linarith
      field_simp; ring
    calc ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) * ((1 - σ) * b)
        = ((∑ s ∈ Finset.range j, σ ^ (j - 1 - s)) * (1 - σ)) * b := by rw [← Finset.sum_mul]; ring
      _ = (1 - σ ^ j) * b := by rw [hgeom]
      _ < 1 * b := mul_lt_mul_of_pos_right (by linarith [pow_pos hσ_pos j]) hb_pos
      _ = b := one_mul b
  have hsub_u : {ω | b ≤ posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j)} ⊆
      ⋃ s ∈ Finset.range j, {ω | (1 - σ) * b / σ ^ (j - 1 - s) ≤
        posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra hall
    push Not at hall
    have hsum_x := transformedState_norm_le_sum A B K₁ K₀ hP.posSemidef hρ.1 hdec_K₁ hdec_K₀t M
      (fun s ↦ w s ω) j
    have hlt_sum : ∑ s ∈ Finset.range j, (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) *
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) <
        ∑ s ∈ Finset.range j, σ ^ (j - 1 - s) * ((1 - σ) * b) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hj_pos⟩ fun s hs ↦ ?_
      have hpow_pos : (0 : ℝ) < (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) :=
        pow_pos (Real.rpow_pos_of_pos hρ.1 (1 / 2 : ℝ)) (j - 1 - s)
      have hmul := mul_lt_mul_of_pos_left (hall s hs) hpow_pos
      have heq_w : (ρ ^ (1 / 2 : ℝ)) ^ (j - 1 - s) * ((1 - σ) * b / σ ^ (j - 1 - s)) =
          σ ^ (j - 1 - s) * ((1 - σ) * b) := by
        rw [← hσ_sq, pow_right_comm, sq]
        field_simp [(pow_pos hσ_pos (j - 1 - s)).ne']
      rwa [heq_w] at hmul
    linarith
  have hterm_le : ∀ s ∈ Finset.range j,
      μ.real {ω | (1 - σ) * b / σ ^ (j - 1 - s) ≤
        posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s)} ≤
      ρ ^ (j - 1 - s) * (posDefMatNorm P₀ P ^ 2 * μtilde₄ / ((1 - σ) ^ 4 * b ^ 4)) := by
    intro s _
    set c_s : ℝ := (1 - σ) * b / σ ^ (j - 1 - s)
    have hc_pos : 0 < c_s := div_pos (mul_pos h1mσ hb_pos) (pow_pos hσ_pos _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (posDefVecNorm_nonneg P _) 4)
      (integrable_posDefVecNorm_pow_four P
        (memLp_transformedNoise_four A B K₁ K₀ M t hw_meas hw_mem4 s)) (c_s ^ 4)
    have hset_eq : {ω | c_s ≤ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s)} =
        {ω | c_s ^ 4 ≤ posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s) ^ 4} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ pow_le_pow_left₀ hc_pos.le h 4, fun h ↦
        (pow_le_pow_iff_left₀ hc_pos.le (posDefVecNorm_nonneg P _) (by norm_num)).mp h⟩
    have hmoment := posDefVecNorm_pow_four_integral_le hP₀ hP
      (memLp_transformedNoise_four A B K₁ K₀ M t hw_meas hw_mem4 s)
      (transformedNoise_fourth_moment_le_repaired A B K₁ K₀ P₀ W M ρ₀ μ₄ ht w hP₀ hρ₀ hdec₀
        hw_meas hw_indep hw_mem4 hw_mean hw_cov hw_four s)
    rw [hset_eq]
    refine ((le_div_iff₀' (pow_pos hc_pos 4)).mpr (hmarkov.trans hmoment)).trans_eq ?_
    have hσ4 : (σ ^ (j - 1 - s)) ^ 4 = ρ ^ (j - 1 - s) := by
      rw [← pow_mul, mul_comm (j - 1 - s) 4, pow_mul, hσ_pow4]
    dsimp [c_s]; rw [div_pow, mul_pow, hσ4]
    have hne : (σ ^ (j - 1 - s)) ^ 4 ≠ 0 := (pow_pos (pow_pos hσ_pos _) 4).ne'
    have hne' : ρ ^ (j - 1 - s) ≠ 0 := (pow_pos hρ.1 _).ne'
    rw [← hσ4]
    dsimp [μtilde₄]
    have h1m0 : 1 - ρ₀ ≠ 0 := (sub_pos.mpr hρ₀.2).ne'
    have h1m02 : 1 - ρ₀ ^ 2 ≠ 0 := by nlinarith [hρ₀.1, hρ₀.2]
    field_simp [(pow_pos hσ_pos _).ne', h1mσ.ne', hb_pos.ne', h1m0, h1m02]
  have hgeom_ρ : ∑ s ∈ Finset.range j, ρ ^ (j - 1 - s) ≤ (1 - ρ)⁻¹ := by
    have hrefl : ∑ s ∈ Finset.range j, ρ ^ (j - 1 - s) = ∑ m ∈ Finset.range j, ρ ^ m := by
      simpa using Finset.sum_range_reflect (fun m ↦ ρ ^ m) j
    rw [hrefl, geom_sum_eq hρ.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ.1.le j]) h1mρ.le
  have hb4_eq : b ^ 4 = a ^ 4 / ‖P⁻¹‖ ^ 2 := by
    dsimp [b]; rw [div_pow]
    have hs4 : Real.sqrt ‖P⁻¹‖ ^ 4 = ‖P⁻¹‖ ^ 2 := by
      calc Real.sqrt ‖P⁻¹‖ ^ 4 = (Real.sqrt ‖P⁻¹‖ ^ 2) ^ 2 := by ring
        _ = ‖P⁻¹‖ ^ 2 := by rw [Real.sq_sqrt (norm_nonneg _)]
    rw [hs4]
  calc μ.real {ω | a ≤ ‖transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j‖}
      ≤ μ.real {ω | b ≤ posDefVecNorm P (transformedState A B K₁ K₀ M t (fun s ↦ w s ω) j)} :=
        measureReal_mono hsub_b (measure_ne_top μ _)
    _ ≤ μ.real (⋃ s ∈ Finset.range j, {ω | (1 - σ) * b / σ ^ (j - 1 - s) ≤
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s)}) :=
        measureReal_mono hsub_u (measure_ne_top μ _)
    _ ≤ ∑ s ∈ Finset.range j, μ.real {ω | (1 - σ) * b / σ ^ (j - 1 - s) ≤
          posDefVecNorm P (transformedNoise A B K₁ K₀ M t (fun s ↦ w s ω) s)} :=
        measureReal_biUnion_finset_le (Finset.range j) _
    _ ≤ ∑ s ∈ Finset.range j,
          ρ ^ (j - 1 - s) * (posDefMatNorm P₀ P ^ 2 * μtilde₄ / ((1 - σ) ^ 4 * b ^ 4)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ s ∈ Finset.range j, ρ ^ (j - 1 - s)) *
          (posDefMatNorm P₀ P ^ 2 * μtilde₄ / ((1 - σ) ^ 4 * b ^ 4)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - ρ)⁻¹ * (posDefMatNorm P₀ P ^ 2 * μtilde₄ / ((1 - σ) ^ 4 * b ^ 4)) :=
        mul_le_mul_of_nonneg_right hgeom_ρ
          (div_nonneg (mul_nonneg (sq_nonneg _) hμtilde₄_nn) (by positivity))
    _ = ‖P⁻¹‖ ^ 2 * posDefMatNorm P₀ P ^ 2 * μtilde₄ / ((1 - σ) ^ 4 * (1 - ρ) * a ^ 4) := by
        rw [hb4_eq]; field_simp [hPinv_pos.ne', h1mσ.ne', h1mρ.ne', ha.ne']

end RepairedMomentsAndEscapes


end Papers.arxiv_2210_14595
