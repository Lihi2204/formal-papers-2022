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
public import Papers.arxiv_2210_14595.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Loop Safety and Bounded LQ Cost Guarantee

This module proves the uniform second-moment Lyapunov bound and the infinite-horizon expected
average linear-quadratic (LQ) cost upper bound for the dwell-time switched controller (Algorithm 1),
holding even when the primary feedback gain $K_1$ is destabilizing.

## Main declarations

- `Papers.«arxiv-2210.14595».posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub`: quadratic
  contraction $\|M v\|_P^2 \le \rho \|v\|_P^2$ from the strict Loewner inequality
  $M^\top P M \prec \rho P$.
- `Papers.«arxiv-2210.14595».lemma_ev`: uniform upper bound on $\mathbb{E}[x_k^\top P_0 x_k]$
  along the switched closed-loop trajectory (Lemma 1).
- `Papers.«arxiv-2210.14595».thm_bounded_cost`: uniform upper bound on the infinite-horizon
  average LQ cost $J$ independent of $K_1$ and $t$ (Theorem 1).
- `Papers.«arxiv-2210.14595».thm_bounded_cost_gaussian`: specialization of Theorem 1 to i.i.d.
  zero-mean Gaussian process noise $w_k \sim \mathcal{N}(0, W)$.
- `Papers.«arxiv-2210.14595».exists_intended_domain_safety_witness`: concrete 2D unstable-plant
  witness verifying joint satisfiability of the hypotheses of Theorem 1 with destabilizing $K_1$.

## Source correspondence

- `theory.tex` (`\label{eq:P0}`, `\label{eq:rho0}`,
  `\label{lemma:EV}`, `\label{thm:bounded_cost}`): `lemma_ev`, `thm_bounded_cost`,
  `thm_bounded_cost_gaussian`.
- `proof_safe.tex` (Section `Proof of Lemma 1`): `lemma_ev`.
- `extension.tex` (line 14): second-moment generality of
  `lemma_ev` and `thm_bounded_cost`.

## Formalization notes

None in the statements of Lemma 1 and Theorem 1 (`proof_safe.tex` line 18 prints $M\|B\|^2\|P_0\|$
in an intermediate display, while `theory.tex` line 25 states the intended $M^2\|B\|^2\|P_0\|$).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2210_14595

section ContractionHelpers

variable {n : ℕ}

/-- Strict Loewner contraction `(ρ • P - Mᵀ * P * M).PosDef` implies the weighted quadratic
bound `‖M v‖_P^2 ≤ ρ * ‖v‖_P^2` for positive semidefinite `P`. -/
theorem posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub
    {P M : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hP : P.PosSemidef) (hdec : (ρ • P - Mᵀ * P * M).PosDef)
    (v : EuclideanSpace ℝ (Fin n)) :
    posDefVecNorm P (Matrix.toEuclideanLin M v) ^ 2 ≤ ρ * posDefVecNorm P v ^ 2 := by
  rw [posDefVecNorm_sq_eq_dotProduct hP, posDefVecNorm_sq_eq_dotProduct hP]
  have hnonneg : 0 ≤ v.ofLp ⬝ᵥ ((ρ • P - Mᵀ * P * M) *ᵥ v.ofLp) := by
    simpa using hdec.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have hquad_M : v.ofLp ⬝ᵥ ((Mᵀ * P * M) *ᵥ v.ofLp) =
      (M *ᵥ v.ofLp) ⬝ᵥ (P *ᵥ (M *ᵥ v.ofLp)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, hquad_M] at hnonneg
  change (M *ᵥ v.ofLp) ⬝ᵥ (P *ᵥ (M *ᵥ v.ofLp)) ≤ ρ * (v.ofLp ⬝ᵥ (P *ᵥ v.ofLp))
  linarith

end ContractionHelpers

section SafetyBounds

variable {n m : ℕ}

private lemma sq_add_le_one_add_mul {σ a b : ℝ} (hσ : 0 < σ) :
    (a + b) ^ 2 ≤ (1 + σ) * a ^ 2 + (1 + σ⁻¹) * b ^ 2 := by
  have hsq : 0 ≤ (σ * a - b) ^ 2 := sq_nonneg _
  have hinv : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
  have hmul : σ * ((a + b) ^ 2) ≤ σ * ((1 + σ) * a ^ 2 + (1 + σ⁻¹) * b ^ 2) := by
    calc σ * ((a + b) ^ 2)
        ≤ σ * ((a + b) ^ 2) + (σ * a - b) ^ 2 := le_add_of_nonneg_right hsq
      _ = σ * (1 + σ) * a ^ 2 + (σ + 1) * b ^ 2 := by ring
      _ = σ * (1 + σ) * a ^ 2 + (σ + σ * σ⁻¹) * b ^ 2 := by rw [hinv]
      _ = σ * ((1 + σ) * a ^ 2 + (1 + σ⁻¹) * b ^ 2) := by ring
  exact le_of_mul_le_mul_left hmul hσ

private lemma trace_posDefVecNorm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P₀ W : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 μ)
    (hmean : ∫ ω, X ω ∂μ = 0) (hcov : TauCeti.covMatrix (μ.map X) = W) :
    ∫ ω, posDefVecNorm P₀ (X ω) ^ 2 ∂μ = (W * P₀).trace := by
  have hpt : (fun ω ↦ posDefVecNorm P₀ (X ω) ^ 2) =
      fun ω ↦ ‖(CFC.sqrt P₀).toEuclideanLin (X ω)‖ ^ 2 :=
    funext fun ω ↦ by rw [posDefVecNorm_def, Matrix.toEuclideanCLM_apply]
  have hsqrt_symm : (CFC.sqrt P₀)ᵀ = CFC.sqrt P₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P₀)).isHermitian.eq]
  have hsqrt_sq : (CFC.sqrt P₀)ᵀ * CFC.sqrt P₀ = P₀ := by
    rw [hsqrt_symm, CFC.sqrt_mul_sqrt_self P₀ hP₀.posSemidef.nonneg]
  have hsec : ProbabilityTheory.secondMomentMatrix μ X = W := by
    rw [ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hX, hcov, hmean]
    ext i j
    simp
  rw [hpt, ProbabilityTheory.integral_norm_mulVec_sq hX (CFC.sqrt P₀), hsqrt_sq, hsec,
    Matrix.trace_mul_comm]

private lemma memLp_posDefVecNorm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Matrix (Fin n) (Fin n) ℝ) {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ posDefVecNorm P (X ω) ^ 2) μ := by
  have hclm : MemLp (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P) (X ω)) 2 μ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp' hX
  simpa only [posDefVecNorm_def] using hclm.norm.integrable_sq

private lemma memLp_switchedState_and_input {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hw_meas : ∀ k, Measurable (w k)) (hw_mem : ∀ k, MemLp (w k) 2 μ) (k : ℕ) :
    MemLp (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) 2 μ ∧
      MemLp (fun ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) 2 μ := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  have hx_meas : ∀ j, Measurable (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j) :=
    fun j ↦ (measurable_switchedState A B K₁ K₀ M t j).comp hw_path
  have hu_meas : ∀ j, Measurable (fun ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) j) :=
    fun j ↦ (measurable_switchedInput A B K₁ K₀ M t j).comp hw_path
  have hdiff_mem : ∀ j, MemLp (fun ω ↦
      switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) j -
        Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j)) 2 μ := by
    intro j
    refine MemLp.of_bound
      ((hu_meas j).sub ((measurable_toEuclideanLin K₀).comp (hx_meas j))).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact switchStep_diff_norm_le K₁ K₀ hM t _ _
  have hx_mem : ∀ j, MemLp (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j) 2 μ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : MemLp (fun ω ↦ Matrix.toEuclideanLin (A + B * K₀)
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j)) 2 μ :=
        (A + B * K₀).toEuclideanLin.toContinuousLinearMap.comp_memLp' ih
      have h2 : MemLp (fun ω ↦ Matrix.toEuclideanLin B
          (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) j -
            Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j))) 2 μ :=
        B.toEuclideanLin.toContinuousLinearMap.comp_memLp' (hdiff_mem j)
      have heq : (fun ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (j + 1)) =
          fun ω ↦ Matrix.toEuclideanLin (A + B * K₀)
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j) +
            Matrix.toEuclideanLin B
              (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) j -
                Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) j)) +
            w j ω :=
        funext fun ω ↦ switchedState_succ_eq_K₀_add A B K₁ K₀ M t (fun s ↦ w s ω) j
      rw [heq]
      exact (h1.add h2).add (hw_mem j)
  refine ⟨hx_mem k, ?_⟩
  have hK₀ : MemLp (fun ω ↦ Matrix.toEuclideanLin K₀
      (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) 2 μ :=
    K₀.toEuclideanLin.toContinuousLinearMap.comp_memLp' (hx_mem k)
  have hsum := hK₀.add (hdiff_mem k)
  have heq : (fun ω ↦ Matrix.toEuclideanLin K₀
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) +
      (fun ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k -
        Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) =
      fun ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k :=
    funext fun ω ↦ add_sub_cancel _ _
  rwa [heq] at hsum

/-- **Lemma 1** (`\label{lemma:EV}`): Uniform second-moment Lyapunov bound along the switched
closed-loop trajectory. Under $P_0 \succ 0$ and $(A + B K_0)^\top P_0 (A + B K_0) \prec \rho_0 P_0$
with $0 < \rho_0 < 1$, for all $k \in \mathbb{N}$,
$$\mathbb{E}[x_k^\top P_0 x_k] \le
  \frac{4(1+\rho_0)(M^2 \|B\|^2 \|P_0\| + \mathrm{tr}(W P_0))}{(1-\rho_0)^2}.$$ -/
theorem lemma_ev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (P₀ W : Matrix (Fin n) (Fin n) ℝ) (M ρ₀ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hP₀ : P₀.PosDef) (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hM : 0 ≤ M)
    (hw_meas : ∀ k, Measurable (w k))
    (hw_mem : ∀ k, MemLp (w k) 2 μ)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W)
    (k : ℕ) :
    ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 ∂μ ≤
      4 * (1 + ρ₀) * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace) / (1 - ρ₀) ^ 2 := by
  have htr_nonneg : 0 ≤ (W * P₀).trace := by
    rw [← trace_posDefVecNorm_sq_eq hP₀ (hw_mem 0) (hw_mean 0) (hw_cov 0)]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  set C : ℝ := 4 * (1 + ρ₀) * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace) / (1 - ρ₀) ^ 2
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀.2
    have h2 : 0 ≤ M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace :=
      add_nonneg (by positivity) htr_nonneg
    have h3 : 0 < 1 + ρ₀ := by linarith [hρ₀.1]
    positivity
  induction k with
  | zero =>
    simpa using hC_nonneg
  | succ k ih =>
    obtain ⟨hρ₀_pos, hρ₀_lt⟩ := hρ₀
    have h1m : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀_lt
    set σ : ℝ := (ρ₀⁻¹ - 1) / 2
    have hσ_pos : 0 < σ := by
      dsimp [σ]
      have hinv : 1 < ρ₀⁻¹ := (one_lt_inv₀ hρ₀_pos).mpr hρ₀_lt
      linarith
    have hx_mem := (memLp_switchedState_and_input A B K₁ K₀ hM t hw_meas hw_mem k).1
    let d : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
      Matrix.toEuclideanLin B
        (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k -
          Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k))
    have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
    have hd_meas : AEStronglyMeasurable d μ :=
      ((measurable_toEuclideanLin B).comp
        (((measurable_switchedInput A B K₁ K₀ M t k).comp hw_path).sub
          ((measurable_toEuclideanLin K₀).comp
            ((measurable_switchedState A B K₁ K₀ M t k).comp hw_path)))).aestronglyMeasurable
    have hd_mem : MemLp d 2 μ :=
      MemLp.of_bound hd_meas (‖B‖ * M) (Filter.Eventually.of_forall fun ω ↦
        (B.l2_opNorm_mulVec (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k -
          Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k))).trans
          (mul_le_mul_of_nonneg_left (switchStep_diff_norm_le K₁ K₀ hM t _ _) (norm_nonneg B)))
    have hdw_mem : MemLp (fun ω ↦ d ω + w k ω) 2 μ := hd_mem.add (hw_mem k)
    have hpt : ∀ ω, posDefVecNorm P₀
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1)) ^ 2 ≤
        (1 + σ) * ρ₀ * posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 +
          (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2)) := by
      intro ω
      have hstep : switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1) =
          Matrix.toEuclideanLin (A + B * K₀)
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) + (d ω + w k ω) := by
        rw [switchedState_succ_eq_K₀_add, add_assoc]
      have htri : posDefVecNorm P₀
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1)) ≤
          posDefVecNorm P₀ (Matrix.toEuclideanLin (A + B * K₀)
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) +
            posDefVecNorm P₀ (d ω + w k ω) := by
        rw [hstep]
        exact posDefVecNorm_add_le P₀ _ _
      have hsq1 : posDefVecNorm P₀
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1)) ^ 2 ≤
          (1 + σ) * posDefVecNorm P₀ (Matrix.toEuclideanLin (A + B * K₀)
            (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) ^ 2 +
            (1 + σ⁻¹) * posDefVecNorm P₀ (d ω + w k ω) ^ 2 := by
        calc posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1)) ^ 2
            ≤ (posDefVecNorm P₀ (Matrix.toEuclideanLin (A + B * K₀)
                (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)) +
                posDefVecNorm P₀ (d ω + w k ω)) ^ 2 :=
              pow_le_pow_left₀ (posDefVecNorm_nonneg P₀ _) htri 2
          _ ≤ _ := sq_add_le_one_add_mul hσ_pos
      have hdec_pt := posDefVecNorm_toEuclideanLin_sq_le_of_posDef_sub hP₀.posSemidef hdec₀
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
      have hdw_pt : posDefVecNorm P₀ (d ω + w k ω) ^ 2 ≤
          2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2) := by
        have hd_norm : ‖d ω‖ ≤ ‖B‖ * M :=
          (B.l2_opNorm_mulVec (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k -
            Matrix.toEuclideanLin K₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k))).trans
            (mul_le_mul_of_nonneg_left (switchStep_diff_norm_le K₁ K₀ hM t _ _) (norm_nonneg B))
        have hd_P₀ : posDefVecNorm P₀ (d ω) ^ 2 ≤ M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ := by
          calc posDefVecNorm P₀ (d ω) ^ 2
              ≤ ‖P₀‖ * ‖d ω‖ ^ 2 := posDefVecNorm_sq_le_opNorm_mul_sq hP₀.posSemidef (d ω)
            _ ≤ ‖P₀‖ * (‖B‖ * M) ^ 2 := by
                gcongr
            _ = M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ := by ring
        have htri2 := posDefVecNorm_add_le P₀ (d ω) (w k ω)
        have h2sq : (posDefVecNorm P₀ (d ω) + posDefVecNorm P₀ (w k ω)) ^ 2 ≤
            2 * (posDefVecNorm P₀ (d ω) ^ 2 + posDefVecNorm P₀ (w k ω) ^ 2) := by
          nlinarith [sq_nonneg (posDefVecNorm P₀ (d ω) - posDefVecNorm P₀ (w k ω))]
        calc posDefVecNorm P₀ (d ω + w k ω) ^ 2
            ≤ (posDefVecNorm P₀ (d ω) + posDefVecNorm P₀ (w k ω)) ^ 2 :=
              pow_le_pow_left₀ (posDefVecNorm_nonneg P₀ _) htri2 2
          _ ≤ 2 * (posDefVecNorm P₀ (d ω) ^ 2 + posDefVecNorm P₀ (w k ω) ^ 2) := h2sq
          _ ≤ 2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2) := by linarith
      have h1σ : 0 ≤ 1 + σ := by positivity
      have h1σi : 0 ≤ 1 + σ⁻¹ := by positivity
      nlinarith
    have hint_lhs : Integrable (fun ω ↦
        posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1)) ^ 2) μ :=
      memLp_posDefVecNorm_sq P₀
        (memLp_switchedState_and_input A B K₁ K₀ hM t hw_meas hw_mem (k + 1)).1
    have hint_x : Integrable (fun ω ↦
        posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2) μ :=
      memLp_posDefVecNorm_sq P₀ hx_mem
    have hint_w : Integrable (fun ω ↦ posDefVecNorm P₀ (w k ω) ^ 2) μ :=
      memLp_posDefVecNorm_sq P₀ (hw_mem k)
    have hint_rhs1 : Integrable (fun ω ↦
        (1 + σ) * ρ₀ * posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2) μ :=
      hint_x.const_mul _
    have hint_rhs2 : Integrable (fun ω ↦
        (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2))) μ :=
      ((integrable_const _).add hint_w).const_mul 2 |>.const_mul (1 + σ⁻¹)
    have hint_rhs : Integrable (fun ω ↦
        (1 + σ) * ρ₀ * posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 +
          (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2))) μ :=
      hint_rhs1.add hint_rhs2
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    have hw_tr : ∫ ω, posDefVecNorm P₀ (w k ω) ^ 2 ∂μ = (W * P₀).trace :=
      trace_posDefVecNorm_sq_eq hP₀ (hw_mem k) (hw_mean k) (hw_cov k)
    have h_int1 : (∫ ω, (1 + σ) * ρ₀ *
        posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 ∂μ) =
        (1 + σ) * ρ₀ * ∫ ω, posDefVecNorm P₀
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 ∂μ :=
      integral_const_mul _ _
    have h_int2 : (∫ ω, (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2) ∂μ) =
        M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace := by
      rw [integral_add (integrable_const _) hint_w, integral_const, probReal_univ, one_smul, hw_tr]
    have h_int3 : (∫ ω, (1 + σ⁻¹) *
        (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2)) ∂μ) =
        (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace)) := by
      rw [integral_const_mul, integral_const_mul, h_int2]
    have hrhs_eq : (∫ ω,
        (1 + σ) * ρ₀ * posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 +
          (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + posDefVecNorm P₀ (w k ω) ^ 2)) ∂μ) =
        (1 + σ) * ρ₀ *
          (∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 ∂μ) +
          (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace)) := by
      rw [integral_add hint_rhs1 hint_rhs2, h_int1, h_int3]
    have hcoeff1 : (1 + σ) * ρ₀ = (1 + ρ₀) / 2 := by
      dsimp [σ]
      field_simp
      ring
    have hcoeff2 : 1 + σ⁻¹ = (1 + ρ₀) / (1 - ρ₀) := by
      dsimp [σ]
      have hne : 1 - ρ₀ ≠ 0 := h1m.ne'
      field_simp
      ring
    have h1σρ_nonneg : 0 ≤ (1 + σ) * ρ₀ := by positivity
    have halg : (1 + ρ₀) / 2 * C + (1 + ρ₀) / (1 - ρ₀) *
        (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace)) = C := by
      dsimp [C]
      have hne : 1 - ρ₀ ≠ 0 := h1m.ne'
      field_simp
      ring
    calc ∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k + 1)) ^ 2 ∂μ
        ≤ (1 + σ) * ρ₀ *
            (∫ ω, posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 ∂μ) +
            (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace)) := by
          linarith [hint_le, hrhs_eq]
      _ ≤ (1 + σ) * ρ₀ * C +
            (1 + σ⁻¹) * (2 * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace)) := by
          gcongr
      _ = C := by rw [hcoeff1, hcoeff2, halg]

/-- **Theorem 1** (`\label{thm:bounded_cost}`): Uniform upper bound on the infinite-horizon
expected average LQ cost of the switched controller, valid for any primary gain $K_1$ (including
destabilizing gains) and any dwell time $t \in \mathbb{N}$:
$$J \le \left(\frac{8(1+\rho_0)\|B\|^2\|P_0\|}{(1-\rho_0)^2} + 2\|R\|\right)M^2
  + \frac{8(1+\rho_0)\mathrm{tr}(W P_0)}{(1-\rho_0)^2}.$$ -/
theorem thm_bounded_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ₀ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1)
    (hlyap₀ : (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hM : 0 ≤ M)
    (hw_meas : ∀ k, Measurable (w k))
    (hw_mem : ∀ k, MemLp (w k) 2 μ)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W) :
    lqCost μ Q R
      (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
      (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) ≤
      (8 * (1 + ρ₀) * ‖B‖ ^ 2 * ‖P₀‖ / (1 - ρ₀) ^ 2 + 2 * ‖R‖) * M ^ 2 +
        8 * (1 + ρ₀) * (W * P₀).trace / (1 - ρ₀) ^ 2 := by
  have htr_nonneg : 0 ≤ (W * P₀).trace := by
    rw [← trace_posDefVecNorm_sq_eq hP₀ (hw_mem 0) (hw_mean 0) (hw_cov 0)]
    exact integral_nonneg fun ω ↦ sq_nonneg _
  set J_ub : ℝ :=
    (8 * (1 + ρ₀) * ‖B‖ ^ 2 * ‖P₀‖ / (1 - ρ₀) ^ 2 + 2 * ‖R‖) * M ^ 2 +
      8 * (1 + ρ₀) * (W * P₀).trace / (1 - ρ₀) ^ 2
  have hJ_nonneg : 0 ≤ J_ub := by
    dsimp [J_ub]
    have h1 : 0 < 1 - ρ₀ := sub_pos.mpr hρ₀.2
    have h2 : 0 < 1 + ρ₀ := by linarith [hρ₀.1]
    positivity
  have hR_sqrt_sq : ‖CFC.sqrt R‖ ^ 2 = ‖R‖ := by
    have hh : (CFC.sqrt R).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hh.eq,
      CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg]
  have hstage_pt : ∀ (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)),
      ‖u - Matrix.toEuclideanLin K₀ x‖ ≤ M →
      stageCost Q R x u ≤ 2 * (posDefVecNorm P₀ x ^ 2 + M ^ 2 * ‖R‖) := by
    intro x u hdiff
    have hlyap_quad : posDefVecNorm Q x ^ 2 + posDefVecNorm R (Matrix.toEuclideanLin K₀ x) ^ 2 =
        posDefVecNorm P₀ x ^ 2 -
          posDefVecNorm P₀ (Matrix.toEuclideanLin (A + B * K₀) x) ^ 2 := by
      rw [posDefVecNorm_sq_eq_dotProduct hQ.posSemidef,
        posDefVecNorm_sq_eq_dotProduct hR.posSemidef,
        posDefVecNorm_sq_eq_dotProduct hP₀.posSemidef,
        posDefVecNorm_sq_eq_dotProduct hP₀.posSemidef]
      have hmat : Q + K₀ᵀ * R * K₀ = P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀) := by
        calc Q + K₀ᵀ * R * K₀
            = ((A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀) +
                (P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)) := by abel
          _ = P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀) := by rw [hlyap₀, zero_add]
      have hquad : x.ofLp ⬝ᵥ ((Q + K₀ᵀ * R * K₀) *ᵥ x.ofLp) =
          x.ofLp ⬝ᵥ ((P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)) *ᵥ x.ofLp) := by
        rw [hmat]
      have hKx : (Matrix.toEuclideanLin K₀ x).ofLp = K₀ *ᵥ x.ofLp := rfl
      have hAx : (Matrix.toEuclideanLin (A + B * K₀) x).ofLp = (A + B * K₀) *ᵥ x.ofLp := rfl
      rw [hKx, hAx]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.sub_mulVec, dotProduct_sub] at hquad
      have h1 : x.ofLp ⬝ᵥ ((K₀ᵀ * R * K₀) *ᵥ x.ofLp) = (K₀ *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ (K₀ *ᵥ x.ofLp)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      have h2 : x.ofLp ⬝ᵥ (((A + B * K₀)ᵀ * P₀ * (A + B * K₀)) *ᵥ x.ofLp) =
          ((A + B * K₀) *ᵥ x.ofLp) ⬝ᵥ (P₀ *ᵥ ((A + B * K₀) *ᵥ x.ofLp)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      linarith
    have hK₀_le : posDefVecNorm R (Matrix.toEuclideanLin K₀ x) ≤ posDefVecNorm P₀ x := by
      have hsq : posDefVecNorm R (Matrix.toEuclideanLin K₀ x) ^ 2 ≤ posDefVecNorm P₀ x ^ 2 := by
        nlinarith [sq_nonneg (posDefVecNorm Q x),
          sq_nonneg (posDefVecNorm P₀ (Matrix.toEuclideanLin (A + B * K₀) x))]
      exact le_of_sq_le_sq hsq (posDefVecNorm_nonneg P₀ x)
    have hΔu_R : posDefVecNorm R (u - Matrix.toEuclideanLin K₀ x) ≤ M * ‖CFC.sqrt R‖ := by
      calc posDefVecNorm R (u - Matrix.toEuclideanLin K₀ x)
          ≤ ‖CFC.sqrt R‖ * ‖u - Matrix.toEuclideanLin K₀ x‖ :=
            posDefVecNorm_le_sqrt_opNorm_mul R _
        _ ≤ ‖CFC.sqrt R‖ * M := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
        _ = M * ‖CFC.sqrt R‖ := mul_comm _ _
    have hu_tri : posDefVecNorm R u ≤
        posDefVecNorm R (Matrix.toEuclideanLin K₀ x) + M * ‖CFC.sqrt R‖ := by
      have heq : u = Matrix.toEuclideanLin K₀ x + (u - Matrix.toEuclideanLin K₀ x) := by abel
      calc posDefVecNorm R u
          = posDefVecNorm R (Matrix.toEuclideanLin K₀ x + (u - Matrix.toEuclideanLin K₀ x)) := by
            rw [← heq]
        _ ≤ posDefVecNorm R (Matrix.toEuclideanLin K₀ x) +
              posDefVecNorm R (u - Matrix.toEuclideanLin K₀ x) := posDefVecNorm_add_le R _ _
        _ ≤ posDefVecNorm R (Matrix.toEuclideanLin K₀ x) + M * ‖CFC.sqrt R‖ := by linarith
    have hu_sq : posDefVecNorm R u ^ 2 - posDefVecNorm R (Matrix.toEuclideanLin K₀ x) ^ 2 ≤
        2 * posDefVecNorm P₀ x * (M * ‖CFC.sqrt R‖) + (M * ‖CFC.sqrt R‖) ^ 2 := by
      have hsq : posDefVecNorm R u ^ 2 ≤
          (posDefVecNorm R (Matrix.toEuclideanLin K₀ x) + M * ‖CFC.sqrt R‖) ^ 2 :=
        pow_le_pow_left₀ (posDefVecNorm_nonneg R u) hu_tri 2
      have hnonneg_M : 0 ≤ M * ‖CFC.sqrt R‖ := mul_nonneg hM (norm_nonneg _)
      nlinarith
    have hcomp_sq : (posDefVecNorm P₀ x + M * ‖CFC.sqrt R‖) ^ 2 ≤
        2 * (posDefVecNorm P₀ x ^ 2 + M ^ 2 * ‖R‖) := by
      have h2 : (posDefVecNorm P₀ x + M * ‖CFC.sqrt R‖) ^ 2 ≤
          2 * (posDefVecNorm P₀ x ^ 2 + (M * ‖CFC.sqrt R‖) ^ 2) := by
        nlinarith [sq_nonneg (posDefVecNorm P₀ x - M * ‖CFC.sqrt R‖)]
      have hmr : (M * ‖CFC.sqrt R‖) ^ 2 = M ^ 2 * ‖R‖ := by
        rw [mul_pow, hR_sqrt_sq]
      linarith
    rw [stageCost_def]
    nlinarith
  refine lqCost_le_of_forall_integral_le μ Q R _ _ hJ_nonneg ?_ ?_
  · intro k
    obtain ⟨hx_mem, hu_mem⟩ := memLp_switchedState_and_input A B K₁ K₀ hM t hw_meas hw_mem k
    exact (memLp_posDefVecNorm_sq Q hx_mem).add (memLp_posDefVecNorm_sq R hu_mem)
  · intro k
    have hx_mem := (memLp_switchedState_and_input A B K₁ K₀ hM t hw_meas hw_mem k).1
    have hint_x := memLp_posDefVecNorm_sq P₀ hx_mem
    have hint_stage : Integrable (fun ω ↦
        stageCost Q R (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
          (switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k)) μ := by
      obtain ⟨hx_m, hu_m⟩ := memLp_switchedState_and_input A B K₁ K₀ hM t hw_meas hw_mem k
      exact (memLp_posDefVecNorm_sq Q hx_m).add (memLp_posDefVecNorm_sq R hu_m)
    have hint_ub : Integrable (fun ω ↦
        2 * (posDefVecNorm P₀ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 +
          M ^ 2 * ‖R‖)) μ :=
      (hint_x.add (integrable_const _)).const_mul 2
    have hmono := integral_mono hint_stage hint_ub fun ω ↦
      hstage_pt _ _ (switchStep_diff_norm_le K₁ K₀ hM t _ _)
    have hev := lemma_ev A B K₁ K₀ P₀ W M ρ₀ t w hP₀ hρ₀ hdec₀ hM hw_meas hw_mem hw_mean hw_cov k
    have hub_eq : (∫ ω, 2 * (posDefVecNorm P₀
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 + M ^ 2 * ‖R‖) ∂μ) =
        2 * ((∫ ω, posDefVecNorm P₀
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k) ^ 2 ∂μ) + M ^ 2 * ‖R‖) := by
      rw [integral_const_mul, integral_add hint_x (integrable_const _), integral_const,
        probReal_univ, one_smul]
    have halg : 2 * (4 * (1 + ρ₀) * (M ^ 2 * ‖B‖ ^ 2 * ‖P₀‖ + (W * P₀).trace) / (1 - ρ₀) ^ 2 +
        M ^ 2 * ‖R‖) = J_ub := by
      dsimp [J_ub]
      ring
    linarith

/-- Specialization of `thm_bounded_cost` to i.i.d. zero-mean Gaussian process noise
$w_k \sim \mathcal{N}(0, W)$ (`theory.tex` Section 3). -/
theorem thm_bounded_cost_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ)
    (Q P₀ W : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M ρ₀ : ℝ) (t : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (hQ : Q.PosDef) (hR : R.PosDef) (hP₀ : P₀.PosDef) (hW : W.PosDef)
    (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1)
    (hlyap₀ : (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0)
    (hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef)
    (hM : 0 ≤ M)
    (hw_meas : ∀ k, Measurable (w k))
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 W) μ) :
    lqCost μ Q R
      (fun k ω ↦ switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)
      (fun k ω ↦ switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k) ≤
      (8 * (1 + ρ₀) * ‖B‖ ^ 2 * ‖P₀‖ / (1 - ρ₀) ^ 2 + 2 * ‖R‖) * M ^ 2 +
        8 * (1 + ρ₀) * (W * P₀).trace / (1 - ρ₀) ^ 2 := by
  have hw_mem : ∀ k, MemLp (w k) 2 μ := fun k ↦ by
    have hmap : MemLp id 2 (μ.map (w k)) := by
      rw [(hw_law k).map_eq]
      exact ProbabilityTheory.IsGaussian.memLp_two_id
    exact hmap.comp_of_map (hw_law k).aemeasurable
  have hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0 := fun k ↦ by
    have hid : ∫ x : EuclideanSpace ℝ (Fin n), x ∂(μ.map (w k)) = ∫ ω, w k ω ∂μ :=
      integral_map (hw_law k).aemeasurable aestronglyMeasurable_id
    rw [← hid, (hw_law k).map_eq, integral_id_multivariateGaussian]
  have hw_cov : ∀ k, TauCeti.covMatrix (μ.map (w k)) = W := fun k ↦ by
    rw [(hw_law k).map_eq]
    ext i j
    rw [TauCeti.covMatrix_apply]
    exact covariance_eval_multivariateGaussian hW.posSemidef i j
  exact thm_bounded_cost A B K₁ K₀ Q P₀ W R M ρ₀ t w hQ hR hP₀ hρ₀ hlyap₀ hdec₀ hM
    hw_meas hw_mem hw_mean hw_cov

/-- Intended-domain 2D non-vacuity witness for Theorem 1: an unstable 2-state plant
$A = \begin{pmatrix} 0 & 1 \\ 2 & 2 \end{pmatrix}$ with destabilizing primary gain $K_1 = 0$,
stabilizing fallback gain $K_0 = (-2, -2)$ (nilpotent $A + B K_0$ with $(A + B K_0)^2 = 0$),
positive-definite $Q, R, W, P_0$, and $\rho_0 \in (0, 1)$ satisfying both (11) and (12). -/
theorem exists_intended_domain_safety_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (K₁ K₀ : Matrix (Fin 1) (Fin 2) ℝ)
      (Q P₀ W : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ) (ρ₀ : ℝ),
      ¬ A.IsSchurStable ∧
      ¬ (A + B * K₁).IsSchurStable ∧
      (A + B * K₀).IsSchurStable ∧
      Q.PosDef ∧ R.PosDef ∧ P₀.PosDef ∧ W.PosDef ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧
      (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 ∧
      (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 2
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦
    match i with
    | 0 => 0 | 1 => 1
  let K₁ : Matrix (Fin 1) (Fin 2) ℝ := 0
  let K₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦
    match j with
    | 0 => -2 | 1 => -2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 5 | 0, 1 => 4 | 1, 0 => 4 | 1, 1 => 10
  let ρ₀ : ℝ := 4 / 5
  have hA0 : A + B * K₀ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, K₀, Matrix.mul_apply]
  have hA0_sq : (A + B * K₀) ^ 2 = 0 := by
    rw [sq, hA0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hnil : IsNilpotent (A + B * K₀) := ⟨2, hA0_sq⟩
  have hA0_stab : (A + B * K₀).IsSchurStable := hnil.isSchurStable
  have hA_unstab : ¬ A.IsSchurStable := by
    intro hstab
    have hlim := Matrix.isSchurStable_iff.mp hstab
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    have hnonneg : ∀ k : ℕ, ∀ i j : Fin 2, 0 ≤ (A ^ k) i j := by
      intro k
      induction k with
      | zero =>
        intro i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        have hA_nn : ∀ a b : Fin 2, 0 ≤ A a b := by
          intro a b; fin_cases a <;> fin_cases b <;> simp [A]
        exact add_nonneg (mul_nonneg (ih i 0) (hA_nn 0 j)) (mul_nonneg (ih i 1) (hA_nn 1 j))
    have hvec : ∀ k : ℕ, ∀ i : Fin 2, (2 : ℝ) ^ k * v i ≤ ((A ^ k) *ᵥ v) i := by
      intro k
      induction k with
      | zero =>
        intro i; simp [v]
      | succ k ih =>
        intro i
        have hstep : ∀ j : Fin 2, ((A ^ (k + 1)) *ᵥ v) j =
            A j 0 * ((A ^ k) *ᵥ v) 0 + A j 1 * ((A ^ k) *ᵥ v) 1 := by
          intro j
          rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have h0 := ih 0
        have h1 := ih 1
        have hcase0 : (2 : ℝ) ^ (k + 1) * v 0 ≤ ((A ^ (k + 1)) *ᵥ v) 0 := by
          rw [hstep 0]
          have hv0 : v 0 = 1 := rfl
          have hA00 : A 0 0 = 0 := rfl
          have hA01 : A 0 1 = 1 := rfl
          rw [hv0, hA00, hA01, pow_succ]
          have h1' : (2 : ℝ) ^ k * 2 ≤ ((A ^ k) *ᵥ v) 1 := h1
          linarith
        have hcase1 : (2 : ℝ) ^ (k + 1) * v 1 ≤ ((A ^ (k + 1)) *ᵥ v) 1 := by
          rw [hstep 1]
          have hv1 : v 1 = 2 := rfl
          have hA10 : A 1 0 = 2 := rfl
          have hA11 : A 1 1 = 2 := rfl
          rw [hv1, hA10, hA11, pow_succ]
          have h0' : (2 : ℝ) ^ k ≤ ((A ^ k) *ᵥ v) 0 := by
            have hv0 : v 0 = 1 := rfl
            simpa [hv0] using h0
          have h1' : (2 : ℝ) ^ k * 2 ≤ ((A ^ k) *ᵥ v) 1 := h1
          calc (2 : ℝ) ^ k * 2 * 2
              ≤ 2 * (2 ^ k) + 2 * (2 ^ k * 2) := by
                linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
            _ ≤ 2 * ((A ^ k) *ᵥ v) 0 + 2 * ((A ^ k) *ᵥ v) 1 :=
                add_le_add (mul_le_mul_of_nonneg_left h0' zero_le_two)
                  (mul_le_mul_of_nonneg_left h1' zero_le_two)
        fin_cases i
        · exact hcase0
        · exact hcase1
    have h00 := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) 0)) 0
    have h01 := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) 0)) 1
    have hsum_lim : Tendsto (fun k : ℕ ↦ ((A ^ k) *ᵥ v) 0) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ ((A ^ k) *ᵥ v) 0) =
          fun k : ℕ ↦ (A ^ k) 0 0 * 1 + (A ^ k) 0 1 * 2 := by
        ext k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v]
      rw [heq]
      simpa using (h00.mul_const 1).add (h01.mul_const 2)
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ ((A ^ k) *ᵥ v) 0 := by
      intro k
      have hk := hvec k 0
      simp only [Fin.isValue, v, ↓reduceIte, mul_one] at hk
      exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hk
    linarith [ge_of_tendsto' hsum_lim hge1]
  have hP₀_symm : P₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀]
  have hP₀_tr : P₀ᵀ = P₀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP₀_symm.eq
  have hP₀ : P₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hP₀_symm fun x hx ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, P₀, Matrix.of_apply]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      refine hx (funext fun i ↦ ?_)
      fin_cases i
      · exact h.1
      · exact h.2
    have hsum : x 0 * (5 * x 0 + 4 * x 1) + x 1 * (4 * x 0 + 10 * x 1) =
        (x 0) ^ 2 + 4 * (x 0 + x 1) ^ 2 + 6 * (x 1) ^ 2 := by ring
    rw [hsum]
    rcases hne with h0 | h1
    · positivity
    · positivity
  have hlyap₀ : (A + B * K₀)ᵀ * P₀ * (A + B * K₀) - P₀ + Q + K₀ᵀ * R * K₀ = 0 := by
    rw [hA0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀, Q, R, K₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdec₀ : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).PosDef := by
    have hsymm : (ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, hP₀_tr, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP₀_tr, Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      refine hx (funext fun i ↦ ?_)
      fin_cases i
      · exact h.1
      · exact h.2
    have hmat : ρ₀ • P₀ - (A + B * K₀)ᵀ * P₀ * (A + B * K₀) = Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 4 | 0, 1 => 16 / 5 | 1, 0 => 16 / 5 | 1, 1 => 3 := by
      rw [hA0]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ρ₀, P₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hmat]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
    have hsum : x 0 * (4 * x 0 + 16 / 5 * x 1) + x 1 * (16 / 5 * x 0 + 3 * x 1) =
        4 * (x 0 + 4 / 5 * x 1) ^ 2 + 11 / 25 * (x 1) ^ 2 := by ring
    rw [hsum]
    rcases hne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · rw [hx1]
        simp only [mul_zero, add_zero]
        positivity
      · have hpos2 : 0 < 11 / 25 * (x 1) ^ 2 := by positivity
        linarith [sq_nonneg (x 0 + 4 / 5 * x 1)]
    · have hpos2 : 0 < 11 / 25 * (x 1) ^ 2 := by positivity
      linarith [sq_nonneg (x 0 + 4 / 5 * x 1)]
  have hA1_unstab : ¬ (A + B * K₁).IsSchurStable := by
    simpa [K₁] using hA_unstab
  refine ⟨A, B, K₁, K₀, Q, P₀, W, R, ρ₀, hA_unstab, hA1_unstab, hA0_stab, Matrix.PosDef.one,
    Matrix.PosDef.one, hP₀, Matrix.PosDef.one, by norm_num, by norm_num, hlyap₀, hdec₀⟩

end SafetyBounds

end Papers.arxiv_2210_14595
