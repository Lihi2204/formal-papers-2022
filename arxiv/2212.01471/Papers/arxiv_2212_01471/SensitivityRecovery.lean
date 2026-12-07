module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Santiago
   Grijalva, Jorge Fernandez, Daniel K. Molzahn, "Conditions for Estimation of Sensitivities of
   Voltage Magnitudes to Complex Power Injections", arXiv:2212.01471 (v2),
   https://arxiv.org/abs/2212.01471, DOI: https://doi.org/10.1109/TPWRS.2023.3237505. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2212_01471.SensitivityModel
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sensitivity Matrix Estimation, Low-Rank Truncation, and Convex Completion

Measurement-driven estimation, low-rank singular-value truncation, nuclear-norm matrix completion,
and exponentially smoothed online recovery of the wide `n × 2n` voltage-magnitude sensitivity
operator `S̃ = [S^v_p  S^v_q]` from time-series voltage-magnitude and complex power perturbations.

## Main declarations

- `finiteDiffMatrix`, `powerPerturbationMatrix`, `tikhonovSensitivityEst`,
  `tikhonovSensitivityObj`, `tikhonovSensitivityObj_sub_tikhonovSensitivityEst`,
  `existsUnique_min_tikhonovSensitivityObj`, `olsSensitivityEst`,
  `card_mul_two_le_of_ker_mulVecLin_eq_bot`, `existsUnique_min_olsSensitivityEst`,
  `olsSensitivityEst_exact_recovery`: finite-difference matrices, Tikhonov least-squares estimator,
  quadratic trace excess identity, and full-column-rank (`m' ≥ 2n`) ordinary least-squares recovery.
- `truncatedSVD_eq_sum_vecMulVec`, `frobenius_sub_truncatedSVD_sq_le_of_rank_le`,
  `rank_truncatedSVD_eq_of_le_rank`, `isLeast_frobenius_sub_sq_of_rank_eq`, `rankPenalizedObj`,
  `rankPenalizedObj_truncatedSVD_le`, `exists_truncatedSVD_min_rankPenalizedObj`: truncated SVD
  expansion, Mirsky–Eckart–Young rank-constrained optimality, and hard-thresholding Lagrangian.
- `missingEntrySet`, `observedSeed`, `observedSeed_missingEntrySet`, `completionFeasibleBall`,
  `convex_completionFeasibleBall`, `isCompact_completionFeasibleBall`, `nuclearCompletionObj`,
  `strictConvexOn_nuclearCompletionObj`, `existsUnique_min_nuclearCompletionObj`,
  `partialInfoNuclearObj`, `convexOn_partialInfoNuclearObj`, `exists_min_partialInfoNuclearObj`,
  `onlineSmoothedNuclearObj`, `strictConvexOn_onlineSmoothedNuclearObj`,
  `existsUnique_min_onlineSmoothedNuclearObj`: missing-entry masks, Frobenius feasible balls, and
  well-posedness of nuclear-norm completion and online exponentially smoothed updates.

## Source correspondence

Corresponds to `main_final.tex` (`arXiv:2212.01471v2`), Sections
II.A and V.A–V.C.

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2212_01471

open scoped Matrix InnerProductSpace

section Helpers
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_combo_sq_eq {m k : Type*} [Fintype m] [Fintype k] (U V : Matrix m k ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    ‖a • U + b • V‖ ^ 2 = a * ‖U‖ ^ 2 + b * ‖V‖ ^ 2 - a * b * ‖U - V‖ ^ 2 := by
  have hsq (A : Matrix m k ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : k, A i j ^ 2 := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]; simp only [sq]
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma strictConvexOn_frobenius_sub_sq {m k : Type*} [Fintype m] [Fintype k]
    (S₀ : Matrix m k ℝ) :
    StrictConvexOn ℝ Set.univ (open scoped Matrix.Norms.Frobenius in fun S ↦ ‖S₀ - S‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨convex_univ, fun X _ Y _ hXY a b ha hb hab ↦ ?_⟩
  have hlin : S₀ - (a • X + b • Y) = a • (S₀ - X) + b • (S₀ - Y) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination S₀ i j * hab.symm
  have hne : (S₀ - X) - (S₀ - Y) ≠ 0 := by
    rw [sub_sub_sub_cancel_left]; exact sub_ne_zero.mpr hXY.symm
  have hpos : 0 < a * b * ‖(S₀ - X) - (S₀ - Y)‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  dsimp only; rw [hlin, frobenius_combo_sq_eq _ _ hab]; simp only [smul_eq_mul]; linarith

private lemma convexOn_onlineDataTerm {m k : Type*} [Fintype m] [Fintype k] (Δv_t : m → ℝ)
    (Δx_t : k → ℝ) :
    ConvexOn ℝ Set.univ fun S : Matrix m k ℝ ↦ ‖WithLp.toLp 2 (Δv_t - S *ᵥ Δx_t)‖ ^ 2 := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hnorm (S : Matrix m k ℝ) :
      ‖WithLp.toLp 2 (Δv_t - S *ᵥ Δx_t)‖ ^ 2 = ∑ i : m, (Δv_t i - (S *ᵥ Δx_t) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  dsimp only; rw [hnorm (a • X + (1 - a) • Y), hnorm X, hnorm Y]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((X *ᵥ Δx_t) i - (Y *ᵥ Δx_t) i)),
      show (Δv_t i - (a * (X *ᵥ Δx_t) i + (1 - a) * (Y *ᵥ Δx_t) i)) ^ 2 =
        a * (Δv_t i - (X *ᵥ Δx_t) i) ^ 2 + (1 - a) * (Δv_t i - (Y *ᵥ Δx_t) i) ^ 2 -
          a * (1 - a) * ((X *ᵥ Δx_t) i - (Y *ᵥ Δx_t) i) ^ 2 by ring]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma convexOn_sum_finset {E ι : Type*} [AddCommMonoid E] [Module ℝ E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert i t hit ih =>
    refine ((hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun x _ ↦ ?_
    simp [Finset.sum_insert hit]

private lemma strictConvexOn_mul_pos {E : Type*} [AddCommMonoid E] [Module ℝ E] {c : ℝ}
    (hc : 0 < c) {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f) :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ c * f x) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hlt := hf.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul] at hlt ⊢; linarith [mul_lt_mul_of_pos_left hlt hc]

private lemma existsUnique_min_of_strictConvexOn {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ℝ} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) (hf_cont : Continuous f)
    (hf_strict : StrictConvexOn ℝ Set.univ f) : ∃! x : E, x ∈ K ∧ IsMinOn f K x := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn
  exact ⟨x₀, ⟨hx₀_mem, hx₀_min⟩, fun x ⟨hx_mem, hx_min⟩ ↦
    (hf_strict.subset (Set.subset_univ K) hK_conv).eq_of_isMinOn hx_min hx₀_min hx_mem hx₀_mem⟩

open scoped Matrix.Norms.Frobenius in
private lemma trace_gram_quad_eq {T m k : Type*} [Fintype T] [Fintype m] [Fintype k]
    [DecidableEq k] (ΔX : Matrix T k ℝ) (lam : ℝ) (D : Matrix m k ℝ) :
    (((D * (ΔXᵀ * ΔX + lam • 1)) * Dᵀ).trace) = ‖ΔX * Dᵀ‖ ^ 2 + lam * ‖D‖ ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq (ΔX * Dᵀ),
    Matrix.frobeniusBilin_eq_trace_transpose_mul, ← Matrix.frobeniusBilin_self_eq_norm_sq D,
    Matrix.frobeniusBilin_eq_trace_mul_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc, smul_eq_mul]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_quad_excess_of_normal_eq {T m k : Type*} [Fintype T] [Fintype m]
    [Fintype k] [DecidableEq k] (ΔX : Matrix T k ℝ) (ΔV : Matrix T m ℝ) (lam : ℝ)
    {S₀ : Matrix m k ℝ} (hstat : (ΔXᵀ * ΔX + lam • 1) * S₀ᵀ = ΔXᵀ * ΔV) (S : Matrix m k ℝ) :
    (‖ΔV - ΔX * Sᵀ‖ ^ 2 + lam * ‖S‖ ^ 2) - (‖ΔV - ΔX * S₀ᵀ‖ ^ 2 + lam * ‖S₀‖ ^ 2) =
      (((S - S₀) * (ΔXᵀ * ΔX + lam • 1)) * (S - S₀)ᵀ).trace := by
  set D : Matrix m k ℝ := S - S₀; set R₀ : Matrix T m ℝ := ΔV - ΔX * S₀ᵀ
  have hS : S = S₀ + D := (add_sub_cancel S₀ S).symm
  have hres : ΔV - ΔX * Sᵀ = R₀ - ΔX * Dᵀ := by
    dsimp only [R₀]; rw [hS, Matrix.transpose_add, Matrix.mul_add]; abel
  have htr1 (A : Matrix T m ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
  have htr2 (B : Matrix m k ℝ) : ‖B‖ ^ 2 = (B * Bᵀ).trace := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_mul_transpose]
  have hres_normal : ΔXᵀ * R₀ = lam • S₀ᵀ := by
    have hexp : (ΔXᵀ * ΔX) * S₀ᵀ + lam • S₀ᵀ = ΔXᵀ * ΔV := by
      simpa [Matrix.add_mul, Matrix.smul_mul] using hstat
    ext i j; have hij := congr_fun (congr_fun hexp i) j
    have hmul : (ΔXᵀ * R₀) i j = (ΔXᵀ * ΔV) i j - ((ΔXᵀ * ΔX) * S₀ᵀ) i j := by
      simp [R₀, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_assoc]
    rw [hmul]; simp only [Matrix.add_apply, Matrix.smul_apply] at hij ⊢; linarith
  have hc1 : ((ΔX * Dᵀ)ᵀ * R₀).trace = lam * (D * S₀ᵀ).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hres_normal,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hc2 : (R₀ᵀ * (ΔX * Dᵀ)).trace = lam * (D * S₀ᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hc1]
  have hc3 : (S₀ * Dᵀ).trace = (D * S₀ᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [trace_gram_quad_eq, hres, htr1 (R₀ - ΔX * Dᵀ), htr1 R₀, htr1 (ΔX * Dᵀ), htr2 S, htr2 S₀,
    htr2 D]; conv_lhs => enter [1, 2, 2, 1]; rw [hS]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, hc1, hc2, hc3]; ring
end Helpers

/-! ### 1. Finite-Difference Perturbation Matrices and Tikhonov / OLS Estimation -/

section FiniteDiff
/-- Finite-difference matrix `ΔX ∈ ℝ^{m × |ι|}` of an `(m + 1)`-sample time series `X`. -/
def finiteDiffMatrix {m : ℕ} {ι : Type*} (X : Fin (m + 1) → ι → ℝ) : Matrix (Fin m) ι ℝ :=
  Matrix.of fun t i ↦ X t.succ i - X t.castSucc i
theorem finiteDiffMatrix_def {m : ℕ} {ι : Type*} (X : Fin (m + 1) → ι → ℝ) :
    finiteDiffMatrix X = Matrix.of fun t i ↦ X t.succ i - X t.castSucc i := rfl
@[simp] theorem finiteDiffMatrix_apply {m : ℕ} {ι : Type*} (X : Fin (m + 1) → ι → ℝ) (t : Fin m)
    (i : ι) : finiteDiffMatrix X t i = X t.succ i - X t.castSucc i := rfl

/-- Rectangular complex-power perturbation matrix `ΔX = [ΔP  ΔQ] : Matrix T (N ⊕ N) ℝ`. -/
def powerPerturbationMatrix {T N : Type*} (ΔP ΔQ : Matrix T N ℝ) : Matrix T (N ⊕ N) ℝ :=
  Matrix.fromCols ΔP ΔQ
theorem powerPerturbationMatrix_def {T N : Type*} (ΔP ΔQ : Matrix T N ℝ) :
    powerPerturbationMatrix ΔP ΔQ = Matrix.fromCols ΔP ΔQ := rfl
@[simp] theorem powerPerturbationMatrix_apply_inl {T N : Type*} (ΔP ΔQ : Matrix T N ℝ) (t : T)
    (i : N) : powerPerturbationMatrix ΔP ΔQ t (Sum.inl i) = ΔP t i := rfl
@[simp] theorem powerPerturbationMatrix_apply_inr {T N : Type*} (ΔP ΔQ : Matrix T N ℝ) (t : T)
    (i : N) : powerPerturbationMatrix ΔP ΔQ t (Sum.inr i) = ΔQ t i := rfl

/-- Right-multiplication of `powerPerturbationMatrix ΔP ΔQ` by `(wideSensitivity S_vp S_vq)ᵀ`. -/
theorem powerPerturbationMatrix_mul_wideSensitivity_transpose {T N : Type*} [Fintype N]
    (ΔP ΔQ : Matrix T N ℝ) (S_vp S_vq : Matrix N N ℝ) :
    powerPerturbationMatrix ΔP ΔQ * (wideSensitivity S_vp S_vq)ᵀ = ΔP * S_vpᵀ + ΔQ * S_vqᵀ := by
  rw [powerPerturbationMatrix_def, wideSensitivity_def, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows]

/-- Step-wise linearized sensitivity equations `Δv_t = S̃ [Δp_t; Δq_t]` assemble into `ΔV = ΔX S̃ᵀ`.
-/
theorem finiteDiffMatrix_eq_mul_wideSensitivity_transpose {m : ℕ} {N : Type*} [Fintype N]
    (V P Q : Fin (m + 1) → N → ℝ) (S_vp S_vq : Matrix N N ℝ)
    (hstep : ∀ t : Fin m, (fun i ↦ V t.succ i - V t.castSucc i) = wideSensitivity S_vp S_vq *ᵥ
      Sum.elim (fun i ↦ P t.succ i - P t.castSucc i) (fun i ↦ Q t.succ i - Q t.castSucc i)) :
    finiteDiffMatrix V =
      powerPerturbationMatrix (finiteDiffMatrix P) (finiteDiffMatrix Q) *
        (wideSensitivity S_vp S_vq)ᵀ := by
  ext t i; have ht := congr_fun (hstep t) i; rw [wideSensitivity_mulVec_sumElim] at ht
  rw [finiteDiffMatrix_apply, powerPerturbationMatrix_mul_wideSensitivity_transpose]
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    finiteDiffMatrix_apply, Matrix.mulVec, dotProduct] at ht ⊢
  rw [ht]; exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
end FiniteDiff

section TikhonovAndOLS
/-- For `0 < lam`, the Tikhonov-damped Gram matrix `ΔXᵀ * ΔX + lam • 1` is positive definite. -/
theorem posDef_transpose_mul_self_add_smul_one {T N : Type*} [Fintype T] [Finite N]
    [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ΔXᵀ * ΔX + lam • 1).PosDef := by
  let _ : Fintype N := Fintype.ofFinite N
  have hsymm : (ΔXᵀ * ΔX + lam • 1).IsHermitian := by
    ext a b; simp [Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hsymm, fun x hx ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun t _ ↦ mul_self_nonneg (ΔX *ᵥ x <| t))
    (mul_pos hlam hx_pos)

variable {T N : Type*} [Fintype T] [Fintype N]

/-- For `0 < lam`, the Tikhonov-damped Gram matrix `ΔXᵀ * ΔX + lam • 1` is nonsingular. -/
theorem isUnit_transpose_mul_self_add_smul_one [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : IsUnit (ΔXᵀ * ΔX + lam • 1) :=
  (posDef_transpose_mul_self_add_smul_one ΔX hlam).isUnit

/-- Tikhonov-regularized wide voltage-sensitivity estimator `((ΔXᵀ * ΔX + lam • 1)⁻¹ * ΔXᵀ * ΔV)ᵀ`.
-/
def tikhonovSensitivityEst [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ)
    (lam : ℝ) : Matrix N (N ⊕ N) ℝ := ((ΔXᵀ * ΔX + lam • 1)⁻¹ * ΔXᵀ * ΔV)ᵀ
theorem tikhonovSensitivityEst_def [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ)
    (lam : ℝ) : tikhonovSensitivityEst ΔX ΔV lam = ((ΔXᵀ * ΔX + lam • 1)⁻¹ * ΔXᵀ * ΔV)ᵀ := rfl
@[simp] theorem tikhonovSensitivityEst_transpose [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ)
    (ΔV : Matrix T N ℝ) (lam : ℝ) :
    (tikhonovSensitivityEst ΔX ΔV lam)ᵀ = (ΔXᵀ * ΔX + lam • 1)⁻¹ * ΔXᵀ * ΔV := by
  rw [tikhonovSensitivityEst_def, Matrix.transpose_transpose]

/-- Exact bridge `tikhonovSensitivityEst ΔX ΔV lam = (ΔX.tikhonovMatrix lam * ΔV)ᵀ`. -/
theorem tikhonovSensitivityEst_eq_tikhonovMatrix [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ)
    (ΔV : Matrix T N ℝ) (lam : ℝ) :
    tikhonovSensitivityEst ΔX ΔV lam = (ΔX.tikhonovMatrix lam * ΔV)ᵀ := by
  rw [tikhonovSensitivityEst_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial]; simp

open scoped Matrix.Norms.Frobenius in
/-- Frobenius Tikhonov sensitivity objective `‖ΔV - ΔX * Sᵀ‖_F ^ 2 + lam * ‖S‖_F ^ 2`. -/
def tikhonovSensitivityObj (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ) (lam : ℝ)
    (S : Matrix N (N ⊕ N) ℝ) : ℝ := ‖ΔV - ΔX * Sᵀ‖ ^ 2 + lam * ‖S‖ ^ 2
open scoped Matrix.Norms.Frobenius in
theorem tikhonovSensitivityObj_def (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ) (lam : ℝ)
    (S : Matrix N (N ⊕ N) ℝ) :
    tikhonovSensitivityObj ΔX ΔV lam S = ‖ΔV - ΔX * Sᵀ‖ ^ 2 + lam * ‖S‖ ^ 2 := rfl
open scoped Matrix.Norms.Frobenius in
@[simp] theorem tikhonovSensitivityObj_zero_lam (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ)
    (S : Matrix N (N ⊕ N) ℝ) :
    tikhonovSensitivityObj ΔX ΔV 0 S = ‖ΔV - ΔX * Sᵀ‖ ^ 2 := by simp [tikhonovSensitivityObj]

/-- **Exact quadratic excess identity** for Tikhonov wide sensitivity estimation (`0 < lam`). -/
theorem tikhonovSensitivityObj_sub_tikhonovSensitivityEst [DecidableEq N]
    (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ) {lam : ℝ} (hlam : 0 < lam)
    (S : Matrix N (N ⊕ N) ℝ) :
    let S_hat := tikhonovSensitivityEst ΔX ΔV lam
    let excess := (((S - S_hat) * (ΔXᵀ * ΔX + lam • 1)) * (S - S_hat)ᵀ).trace
    tikhonovSensitivityObj ΔX ΔV lam S - tikhonovSensitivityObj ΔX ΔV lam S_hat = excess ∧
      0 ≤ excess ∧ (excess = 0 ↔ S = S_hat) := by
  open scoped Matrix.Norms.Frobenius in
  intro S_hat excess
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_add_smul_one ΔX hlam)
  have hstat : (ΔXᵀ * ΔX + lam • 1) * S_hatᵀ = ΔXᵀ * ΔV := by
    dsimp [S_hat]; rw [tikhonovSensitivityEst_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (ΔXᵀ * ΔV), Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hex : tikhonovSensitivityObj ΔX ΔV lam S - tikhonovSensitivityObj ΔX ΔV lam S_hat =
      excess := frobenius_quad_excess_of_normal_eq ΔX ΔV lam hstat S
  have htr : excess = ‖ΔX * (S - S_hat)ᵀ‖ ^ 2 + lam * ‖S - S_hat‖ ^ 2 :=
    trace_gram_quad_eq ΔX lam (S - S_hat)
  refine ⟨hex, by rw [htr]; positivity, ?_⟩
  rw [htr]; exact ⟨fun h0 ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg ‖ΔX * (S - S_hat)ᵀ‖, sq_nonneg ‖S - S_hat‖]))), fun hS ↦ by simp [hS]⟩

/-- For `0 < lam`, `tikhonovSensitivityEst ΔX ΔV lam` uniquely minimizes `tikhonovSensitivityObj`.
-/
theorem existsUnique_min_tikhonovSensitivityObj [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ)
    (ΔV : Matrix T N ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ S : Matrix N (N ⊕ N) ℝ,
        tikhonovSensitivityObj ΔX ΔV lam (tikhonovSensitivityEst ΔX ΔV lam) ≤
          tikhonovSensitivityObj ΔX ΔV lam S) ∧
      ∃! S_hat : Matrix N (N ⊕ N) ℝ, ∀ S : Matrix N (N ⊕ N) ℝ,
        tikhonovSensitivityObj ΔX ΔV lam S_hat ≤ tikhonovSensitivityObj ΔX ΔV lam S := by
  have hmin (S : Matrix N (N ⊕ N) ℝ) :
      tikhonovSensitivityObj ΔX ΔV lam (tikhonovSensitivityEst ΔX ΔV lam) ≤
        tikhonovSensitivityObj ΔX ΔV lam S := by
    obtain ⟨hex, hnn, _⟩ := tikhonovSensitivityObj_sub_tikhonovSensitivityEst ΔX ΔV hlam S; linarith
  refine ⟨hmin, tikhonovSensitivityEst ΔX ΔV lam, hmin, fun S₁ hS₁ ↦ ?_⟩
  obtain ⟨hex, _, hiff⟩ := tikhonovSensitivityObj_sub_tikhonovSensitivityEst ΔX ΔV hlam S₁
  exact hiff.mp (by linarith [hS₁ (tikhonovSensitivityEst ΔX ΔV lam)])

/-- Ordinary least-squares wide sensitivity estimator `((ΔXᵀ * ΔX)⁻¹ * ΔXᵀ * ΔV)ᵀ` (`lam = 0`). -/
def olsSensitivityEst [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ) :
    Matrix N (N ⊕ N) ℝ := ((ΔXᵀ * ΔX)⁻¹ * ΔXᵀ * ΔV)ᵀ
theorem olsSensitivityEst_def [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ) (ΔV : Matrix T N ℝ) :
    olsSensitivityEst ΔX ΔV = ((ΔXᵀ * ΔX)⁻¹ * ΔXᵀ * ΔV)ᵀ := rfl
@[simp] theorem tikhonovSensitivityEst_zero_lam [DecidableEq N] (ΔX : Matrix T (N ⊕ N) ℝ)
    (ΔV : Matrix T N ℝ) : tikhonovSensitivityEst ΔX ΔV 0 = olsSensitivityEst ΔX ΔV := by
  simp [tikhonovSensitivityEst_def, olsSensitivityEst_def]

/-- Full column rank `ker(ΔX) = ⊥` implies the sample-horizon condition `2 |N| ≤ |T|` (`m' ≥ 2n`).
-/
theorem card_mul_two_le_of_ker_mulVecLin_eq_bot {ΔX : Matrix T (N ⊕ N) ℝ}
    (hker : LinearMap.ker (Matrix.mulVecLin ΔX) = ⊥) : 2 * Fintype.card N ≤ Fintype.card T := by
  simpa only [Module.finrank_pi, Fintype.card_sum, two_mul] using
    LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)

/-- Under full column rank `ker(ΔX) = ⊥`, the Gram matrix `ΔXᵀ * ΔX` is positive definite. -/
theorem posDef_transpose_mul_self_of_ker_eq_bot {ΔX : Matrix T (N ⊕ N) ℝ}
    (hker : LinearMap.ker (Matrix.mulVecLin ΔX) = ⊥) : (ΔXᵀ * ΔX).PosDef := by
  have hsymm : (ΔXᵀ * ΔX).IsHermitian := by ext a b; simp [Matrix.mul_apply, mul_comm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hsymm, fun x hx ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hne : ΔX *ᵥ x ≠ 0 := fun h0 ↦ hx ((Submodule.mem_bot ℝ).mp (hker ▸ LinearMap.mem_ker.mpr h0))
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun s _ ↦ mul_self_nonneg (ΔX *ᵥ x <| s))
    ⟨t, Finset.mem_univ t, mul_self_pos.mpr ht⟩

/-- Under full column rank `ker(ΔX) = ⊥`, the Gram matrix `ΔXᵀ * ΔX` is nonsingular. -/
theorem isUnit_transpose_mul_self_of_ker_eq_bot [DecidableEq N] {ΔX : Matrix T (N ⊕ N) ℝ}
    (hker : LinearMap.ker (Matrix.mulVecLin ΔX) = ⊥) : IsUnit (ΔXᵀ * ΔX) :=
  (posDef_transpose_mul_self_of_ker_eq_bot hker).isUnit

open scoped Matrix.Norms.Frobenius in
/-- Under full column rank `ker(ΔX) = ⊥`, `olsSensitivityEst ΔX ΔV` uniquely minimizes
`S ↦ ‖ΔV - ΔX * Sᵀ‖_F ^ 2`. -/
theorem existsUnique_min_olsSensitivityEst [DecidableEq N] {ΔX : Matrix T (N ⊕ N) ℝ}
    (hker : LinearMap.ker (Matrix.mulVecLin ΔX) = ⊥) (ΔV : Matrix T N ℝ) :
    (∀ S : Matrix N (N ⊕ N) ℝ,
        ‖ΔV - ΔX * (olsSensitivityEst ΔX ΔV)ᵀ‖ ^ 2 ≤ ‖ΔV - ΔX * Sᵀ‖ ^ 2) ∧
      ∃! S_hat : Matrix N (N ⊕ N) ℝ,
        ∀ S : Matrix N (N ⊕ N) ℝ, ‖ΔV - ΔX * S_hatᵀ‖ ^ 2 ≤ ‖ΔV - ΔX * Sᵀ‖ ^ 2 := by
  set S_ols := olsSensitivityEst ΔX ΔV
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_ker_eq_bot hker)
  have hstat : (ΔXᵀ * ΔX + (0 : ℝ) • 1) * S_olsᵀ = ΔXᵀ * ΔV := by
    simp only [zero_smul, add_zero, S_ols, olsSensitivityEst_def, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (ΔXᵀ * ΔX) (ΔXᵀ * ΔX)⁻¹,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hex (S : Matrix N (N ⊕ N) ℝ) :
      ‖ΔV - ΔX * Sᵀ‖ ^ 2 - ‖ΔV - ΔX * S_olsᵀ‖ ^ 2 = ‖ΔX * (S - S_ols)ᵀ‖ ^ 2 := by
    have h := frobenius_quad_excess_of_normal_eq ΔX ΔV 0 hstat S
    have htr := trace_gram_quad_eq ΔX 0 (S - S_ols)
    simp only [zero_mul, add_zero] at h htr; exact h.trans htr
  have hmin (S : Matrix N (N ⊕ N) ℝ) : ‖ΔV - ΔX * S_olsᵀ‖ ^ 2 ≤ ‖ΔV - ΔX * Sᵀ‖ ^ 2 := by
    linarith [hex S, sq_nonneg ‖ΔX * (S - S_ols)ᵀ‖]
  refine ⟨hmin, S_ols, hmin, fun S₁ hS₁ ↦ ?_⟩
  have hmul0 : ΔX * (S₁ - S_ols)ᵀ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (by linarith [hex S₁, hS₁ S_ols]) (sq_nonneg _)
  have hdt : (S₁ - S_ols)ᵀ = 0 := by
    calc (S₁ - S_ols)ᵀ = ((ΔXᵀ * ΔX)⁻¹ * (ΔXᵀ * ΔX)) * (S₁ - S_ols)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (ΔXᵀ * ΔX)⁻¹ * (ΔXᵀ * (ΔX * (S₁ - S_ols)ᵀ)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmul0, Matrix.mul_zero, Matrix.mul_zero]
  exact sub_eq_zero.mp (by simpa using congr_arg Matrix.transpose hdt)

/-- Exact noiseless recovery: when `ker(ΔX) = ⊥` and `ΔV = ΔX * Sᵀ`, `olsSensitivityEst ΔX ΔV = S`.
-/
theorem olsSensitivityEst_exact_recovery [DecidableEq N] {ΔX : Matrix T (N ⊕ N) ℝ}
    (hker : LinearMap.ker (Matrix.mulVecLin ΔX) = ⊥) (S : Matrix N (N ⊕ N) ℝ) :
    olsSensitivityEst ΔX (ΔX * Sᵀ) = S := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_ker_eq_bot hker)
  rw [olsSensitivityEst_def, Matrix.mul_assoc, ← Matrix.mul_assoc ΔXᵀ ΔX Sᵀ,
    ← Matrix.mul_assoc (ΔXᵀ * ΔX)⁻¹ (ΔXᵀ * ΔX) Sᵀ, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mul, Matrix.transpose_transpose]
end TikhonovAndOLS

/-! ### 2. Truncated SVD and Rank-Constrained Sensitivity Recovery -/

section RankPenalizedDefs
variable {m k : Type*} [Fintype m] [Fintype k]
open scoped Matrix.Norms.Frobenius
/-- Non-convex rank-penalized Frobenius Lagrangian `‖S₀ - S‖_F ^ 2 + lam * rank(S)`. -/
def rankPenalizedObj (S₀ : Matrix m k ℝ) (lam : ℝ) (S : Matrix m k ℝ) : ℝ :=
  ‖S₀ - S‖ ^ 2 + lam * (S.rank : ℝ)
theorem rankPenalizedObj_def (S₀ : Matrix m k ℝ) (lam : ℝ) (S : Matrix m k ℝ) :
    rankPenalizedObj S₀ lam S = ‖S₀ - S‖ ^ 2 + lam * (S.rank : ℝ) := rfl
@[simp] theorem rankPenalizedObj_zero_lam (S₀ S : Matrix m k ℝ) :
    rankPenalizedObj S₀ 0 S = ‖S₀ - S‖ ^ 2 := by simp [rankPenalizedObj]
end RankPenalizedDefs

section TruncatedSVDRecovery
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- Explicit rank-one singular-vector outer-product expansion
`S₀.truncatedSVD R = ∑_{i < R} σ_i(S₀) u_i v_iᵀ`. -/
theorem truncatedSVD_eq_sum_vecMulVec (S₀ : Matrix m k ℝ) (R : ℕ) :
    S₀.truncatedSVD R =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ k)) ↦ (i : ℕ) < R),
        (S₀.toEuclideanLin.singularValues i) •
          Matrix.vecMulVec (S₀.toEuclideanLin.leftSingularVector i).ofLp
            (S₀.toEuclideanLin.rightSingularBasis i).ofLp := by
  let L := S₀.toEuclideanLin; let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < R}
  refine Matrix.toEuclideanLin.injective ?_
  ext x a
  rw [Matrix.truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply, LinearMap.comp_apply]
  have hproj : V.starProjection x =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ k)) ↦ (i : ℕ) < R),
        ⟪v i, x⟫_ℝ • v i := by
    conv_lhs => rw [← v.sum_repr' x]
    rw [map_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; split_ifs with hi
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi)]
    · rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr
        (v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi), smul_zero]
  change (L (V.starProjection x)).ofLp a = _
  rw [hproj, map_sum, map_sum, LinearMap.sum_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, L.apply_rightSingularBasis i, map_smul, LinearMap.smul_apply]; dsimp only [L, v]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq, mul_assoc, ← Finset.mul_sum]
  rw [show ∑ b : k, x.ofLp b * (((Matrix.toLpLin 2 2) S₀).rightSingularBasis i).ofLp b =
      ∑ b : k, (((Matrix.toLpLin 2 2) S₀).rightSingularBasis i).ofLp b * x.ofLp b from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Mirsky–Eckart–Young rank-`R` optimality** for `S₀.truncatedSVD R`. -/
theorem frobenius_sub_truncatedSVD_sq_le_of_rank_le (S₀ : Matrix m k ℝ) {S : Matrix m k ℝ}
    {R : ℕ} (hS : S.rank ≤ R) :
    (S₀.truncatedSVD R).rank ≤ R ∧ ‖S₀ - S₀.truncatedSVD R‖ ^ 2 ≤ ‖S₀ - S‖ ^ 2 :=
  ⟨S₀.rank_truncatedSVD_le R, (S₀.frobenius_norm_sub_truncatedSVD_sq R).trans_le
    (S₀.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hS)⟩

/-- When `R ≤ S₀.rank`, `S₀.truncatedSVD R` has exact rank `R`. -/
theorem rank_truncatedSVD_eq_of_le_rank (S₀ : Matrix m k ℝ) {R : ℕ} (hR : R ≤ S₀.rank) :
    (S₀.truncatedSVD R).rank = R := by
  refine le_antisymm (S₀.rank_truncatedSVD_le R) ?_
  let L := S₀.toEuclideanLin; let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < R}
  have hrk : S₀.rank = Module.finrank ℝ (LinearMap.range L) :=
    Matrix.rank_eq_finrank_range_toEuclideanLin S₀
  have hle_dim : R ≤ Module.finrank ℝ (EuclideanSpace ℝ k) := hR.trans (hrk ▸ L.finrank_range_le)
  have htr : (S₀.truncatedSVD R).toEuclideanLin = L ∘ₗ V.starProjection.toLinearMap := by
    rw [Matrix.truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply]
  have hσ_ne (j : Fin R) : L.singularValues (Fin.castLE hle_dim j) ≠ 0 := fun h0 ↦ by
    have hge := L.singularValues_eq_zero_iff_le_finrank_range.mp h0
    have hj : (Fin.castLE hle_dim j : ℕ) < R := j.isLt; omega
  let u : Fin R → LinearMap.range (S₀.truncatedSVD R).toEuclideanLin := fun j ↦
    let idx := Fin.castLE hle_dim j
    ⟨L.leftSingularVector idx, (L.singularValues idx)⁻¹ • v idx, by
      rw [htr, LinearMap.comp_apply, map_smul, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem j.isLt),
        map_smul, L.apply_rightSingularBasis idx]; dsimp only [idx]
      simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul, inv_mul_cancel₀ (hσ_ne j), one_smul]⟩
  have hu_li : LinearIndependent ℝ u :=
    LinearIndependent.of_comp (Submodule.subtype _)
      (L.orthonormal_leftSingularVector.comp (fun j : Fin R ↦ ⟨Fin.castLE hle_dim j, hσ_ne j⟩)
        (fun _ _ h ↦ Fin.castLE_injective hle_dim (Subtype.ext_iff.mp h))).linearIndependent
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  simpa [Fintype.card_fin] using hu_li.fintype_card_le_finrank

open scoped Matrix.Norms.Frobenius in
/-- Equality-constrained rank-`R` Frobenius attainment when `R ≤ S₀.rank`. -/
theorem isLeast_frobenius_sub_sq_of_rank_eq (S₀ : Matrix m k ℝ) {R : ℕ} (hR : R ≤ S₀.rank) :
    IsLeast ((fun S : Matrix m k ℝ ↦ ‖S₀ - S‖ ^ 2) '' {S | S.rank = R})
      (‖S₀ - S₀.truncatedSVD R‖ ^ 2) :=
  ⟨⟨S₀.truncatedSVD R, rank_truncatedSVD_eq_of_le_rank S₀ hR, rfl⟩,
    fun _ ⟨_, hS, hEq⟩ ↦ hEq ▸ (frobenius_sub_truncatedSVD_sq_le_of_rank_le S₀ hS.le).2⟩

/-- For `0 ≤ lam`, `S₀.truncatedSVD S.rank` dominates `S` under `rankPenalizedObj S₀ lam`. -/
theorem rankPenalizedObj_truncatedSVD_le (S₀ : Matrix m k ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Matrix m k ℝ) :
    rankPenalizedObj S₀ lam (S₀.truncatedSVD S.rank) ≤ rankPenalizedObj S₀ lam S := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hrk, hnorm⟩ := frobenius_sub_truncatedSVD_sq_le_of_rank_le S₀ (le_refl S.rank)
  rw [rankPenalizedObj_def, rankPenalizedObj_def]
  exact add_le_add hnorm (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrk) hlam)

/-- Finite hard-thresholding global attainment for `rankPenalizedObj` (`0 ≤ lam`). -/
theorem exists_truncatedSVD_min_rankPenalizedObj (S₀ : Matrix m k ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ R ≤ Fintype.card m, ∀ S : Matrix m k ℝ,
      rankPenalizedObj S₀ lam (S₀.truncatedSVD R) ≤ rankPenalizedObj S₀ lam S := by
  let cands : Finset ℕ := Finset.range (Fintype.card m + 1)
  obtain ⟨R, hR_mem, hR_min⟩ := cands.exists_min_image
    (fun r ↦ rankPenalizedObj S₀ lam (S₀.truncatedSVD r))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨R, Nat.lt_succ_iff.mp (Finset.mem_range.mp hR_mem), fun S ↦ ?_⟩
  exact (hR_min S.rank (Finset.mem_range.mpr (Nat.lt_succ_of_le (Matrix.rank_le_card_height S))))
    |>.trans (rankPenalizedObj_truncatedSVD_le S₀ hlam S)
end TruncatedSVDRecovery

/-! ### 3. Nuclear-Norm Matrix Completion and Online Smoothed Estimation -/

section MaskAndFeasibleBall
/-- Missing-entry index set `Ω = {(i, j) | (S₀)_{i,j} = 0}` of an incomplete sensitivity matrix. -/
def missingEntrySet {m k : Type*} (S₀ : Matrix m k ℝ) : Set (m × k) := {p | S₀ p.1 p.2 = 0}
theorem missingEntrySet_def {m k : Type*} (S₀ : Matrix m k ℝ) :
    missingEntrySet S₀ = {p | S₀ p.1 p.2 = 0} := rfl
@[simp] theorem mem_missingEntrySet_iff {m k : Type*} {S₀ : Matrix m k ℝ} {p : m × k} :
    p ∈ missingEntrySet S₀ ↔ S₀ p.1 p.2 = 0 := Iff.rfl

/-- Observed sensitivity seed matrix `S_Ω` (`0` on `Ω` and `(S₀)_{i,j}` off `Ω`). -/
def observedSeed {m k : Type*} (Ω : Set (m × k)) (S₀ : Matrix m k ℝ) : Matrix m k ℝ :=
  Matrix.of fun i j ↦ Ωᶜ.indicator (fun p : m × k ↦ S₀ p.1 p.2) (i, j)
theorem observedSeed_def {m k : Type*} (Ω : Set (m × k)) (S₀ : Matrix m k ℝ) :
    observedSeed Ω S₀ = Matrix.of fun i j ↦ Ωᶜ.indicator (fun p : m × k ↦ S₀ p.1 p.2) (i, j) := rfl
theorem observedSeed_apply_of_mem {m k : Type*} {Ω : Set (m × k)} (S₀ : Matrix m k ℝ)
    {i : m} {j : k} (h : (i, j) ∈ Ω) : observedSeed Ω S₀ i j = 0 := by
  rw [observedSeed_def, Matrix.of_apply]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h) _
theorem observedSeed_apply_of_notMem {m k : Type*} {Ω : Set (m × k)} (S₀ : Matrix m k ℝ)
    {i : m} {j : k} (h : (i, j) ∉ Ω) : observedSeed Ω S₀ i j = S₀ i j := by
  rw [observedSeed_def, Matrix.of_apply]; exact Set.indicator_of_mem (Set.mem_compl h) _

/-- When `Ω = missingEntrySet S₀`, `observedSeed Ω S₀` equals `S₀`. -/
@[simp] theorem observedSeed_missingEntrySet {m k : Type*} (S₀ : Matrix m k ℝ) :
    observedSeed (missingEntrySet S₀) S₀ = S₀ := by
  ext i j; by_cases h : (i, j) ∈ missingEntrySet S₀
  · rw [observedSeed_apply_of_mem S₀ h]; exact (mem_missingEntrySet_iff.mp h).symm
  · exact observedSeed_apply_of_notMem S₀ h

variable {m k : Type*} [Fintype m] [Fintype k]

open scoped Matrix.Norms.Frobenius in
/-- Closed Frobenius ball `{S | ‖S - S_Ω‖_F ≤ δ}` constraining fidelity to precomputed entries. -/
def completionFeasibleBall (S_Ω : Matrix m k ℝ) (δ : ℝ) : Set (Matrix m k ℝ) := {S | ‖S - S_Ω‖ ≤ δ}
open scoped Matrix.Norms.Frobenius in
theorem completionFeasibleBall_def (S_Ω : Matrix m k ℝ) (δ : ℝ) :
    completionFeasibleBall S_Ω δ = {S | ‖S - S_Ω‖ ≤ δ} := rfl
open scoped Matrix.Norms.Frobenius in
@[simp] theorem mem_completionFeasibleBall_iff {S_Ω S : Matrix m k ℝ} {δ : ℝ} :
    S ∈ completionFeasibleBall S_Ω δ ↔ ‖S - S_Ω‖ ≤ δ := Iff.rfl
open scoped Matrix.Norms.Frobenius in
private lemma completionFeasibleBall_eq_closedBall (S_Ω : Matrix m k ℝ) (δ : ℝ) :
    completionFeasibleBall S_Ω δ = Metric.closedBall S_Ω δ := by
  ext S; simp [completionFeasibleBall, Metric.mem_closedBall, dist_eq_norm]

/-- For `0 ≤ δ`, the center `S_Ω` belongs to `completionFeasibleBall S_Ω δ`. -/
theorem self_mem_completionFeasibleBall (S_Ω : Matrix m k ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    S_Ω ∈ completionFeasibleBall S_Ω δ := by
  open scoped Matrix.Norms.Frobenius in simpa [mem_completionFeasibleBall_iff] using hδ

/-- `completionFeasibleBall S_Ω δ` is convex in `Matrix m k ℝ`. -/
theorem convex_completionFeasibleBall (S_Ω : Matrix m k ℝ) (δ : ℝ) :
    Convex ℝ (completionFeasibleBall S_Ω δ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [completionFeasibleBall_eq_closedBall]; exact convex_closedBall S_Ω δ

/-- `completionFeasibleBall S_Ω δ` is compact in `Matrix m k ℝ`. -/
theorem isCompact_completionFeasibleBall (S_Ω : Matrix m k ℝ) (δ : ℝ) :
    IsCompact (completionFeasibleBall S_Ω δ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [completionFeasibleBall_eq_closedBall]; exact isCompact_closedBall S_Ω δ
end MaskAndFeasibleBall

section NuclearObjectives
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

open scoped Matrix.Norms.Frobenius in
/-- Convex nuclear-norm sensitivity completion objective `‖S₀ - S‖_F ^ 2 + lam * ‖S‖_*`. -/
def nuclearCompletionObj (S₀ : Matrix m k ℝ) (lam : ℝ) (S : Matrix m k ℝ) : ℝ :=
  ‖S₀ - S‖ ^ 2 + lam * S.nuclearNorm
open scoped Matrix.Norms.Frobenius in
theorem nuclearCompletionObj_def (S₀ : Matrix m k ℝ) (lam : ℝ) (S : Matrix m k ℝ) :
    nuclearCompletionObj S₀ lam S = ‖S₀ - S‖ ^ 2 + lam * S.nuclearNorm := rfl

/-- For `0 ≤ lam`, `nuclearCompletionObj S₀ lam` is strictly convex on `Matrix m k ℝ`. -/
theorem strictConvexOn_nuclearCompletionObj (S₀ : Matrix m k ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    StrictConvexOn ℝ Set.univ (nuclearCompletionObj S₀ lam) :=
  (strictConvexOn_frobenius_sub_sq S₀).add_convexOn (Matrix.convexOn_nuclearNorm.smul hlam)

/-- For `0 ≤ lam`, `nuclearCompletionObj S₀ lam` is convex on `Matrix m k ℝ`. -/
theorem convexOn_nuclearCompletionObj (S₀ : Matrix m k ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (nuclearCompletionObj S₀ lam) :=
  (strictConvexOn_nuclearCompletionObj S₀ hlam).convexOn

/-- `nuclearCompletionObj S₀ lam` is continuous on `Matrix m k ℝ`. -/
theorem continuous_nuclearCompletionObj (S₀ : Matrix m k ℝ) (lam : ℝ) :
    Continuous (nuclearCompletionObj S₀ lam) := by
  open scoped Matrix.Norms.Frobenius in
  exact ((continuous_const.sub continuous_id).norm.pow 2).add
    (continuous_const.mul Matrix.continuous_nuclearNorm)

/-- **Existence and uniqueness** of the constrained minimizer of `nuclearCompletionObj S₀ lam`. -/
theorem existsUnique_min_nuclearCompletionObj (S₀ S_Ω : Matrix m k ℝ) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) :
    ∃! S_sharp : Matrix m k ℝ, S_sharp ∈ completionFeasibleBall S_Ω δ ∧
      IsMinOn (nuclearCompletionObj S₀ lam) (completionFeasibleBall S_Ω δ) S_sharp :=
  existsUnique_min_of_strictConvexOn (isCompact_completionFeasibleBall S_Ω δ)
    (convex_completionFeasibleBall S_Ω δ) ⟨S_Ω, self_mem_completionFeasibleBall S_Ω hδ⟩
    (continuous_nuclearCompletionObj S₀ lam) (strictConvexOn_nuclearCompletionObj S₀ hlam)

open scoped Matrix.Norms.Frobenius in
/-- Partial-information nuclear-regularized least-squares objective `‖S ΔXᵀ - ΔVᵀ‖_F^2 + lam ‖S‖_*`.
-/
def partialInfoNuclearObj {T : Type*} [Fintype T] (ΔX : Matrix T k ℝ) (ΔV : Matrix T m ℝ)
    (lam : ℝ) (S : Matrix m k ℝ) : ℝ := ‖S * ΔXᵀ - ΔVᵀ‖ ^ 2 + lam * S.nuclearNorm
open scoped Matrix.Norms.Frobenius in
theorem partialInfoNuclearObj_def {T : Type*} [Fintype T] (ΔX : Matrix T k ℝ) (ΔV : Matrix T m ℝ)
    (lam : ℝ) (S : Matrix m k ℝ) :
    partialInfoNuclearObj ΔX ΔV lam S = ‖S * ΔXᵀ - ΔVᵀ‖ ^ 2 + lam * S.nuclearNorm := rfl

/-- For `0 ≤ lam`, `partialInfoNuclearObj ΔX ΔV lam` is convex on `Matrix m k ℝ`. -/
theorem convexOn_partialInfoNuclearObj {T : Type*} [Fintype T] (ΔX : Matrix T k ℝ)
    (ΔV : Matrix T m ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (partialInfoNuclearObj ΔX ΔV lam) := by
  have hdata : ConvexOn ℝ Set.univ
      (open scoped Matrix.Norms.Frobenius in fun S : Matrix m k ℝ ↦ ‖S * ΔXᵀ - ΔVᵀ‖ ^ 2) := by
    open scoped Matrix.Norms.Frobenius in
    refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • X + b • Y) * ΔXᵀ - ΔVᵀ = a • (X * ΔXᵀ - ΔVᵀ) + b • (Y * ΔXᵀ - ΔVᵀ) := by
      ext i t; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_mul,
        Matrix.smul_mul, smul_eq_mul]; linear_combination -(ΔVᵀ i t * hab.symm)
    dsimp only; rw [hlin, frobenius_combo_sq_eq _ _ hab]; simp only [smul_eq_mul]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖(X * ΔXᵀ - ΔVᵀ) - (Y * ΔXᵀ - ΔVᵀ)‖)]
  exact hdata.add (Matrix.convexOn_nuclearNorm.smul hlam)

/-- `partialInfoNuclearObj ΔX ΔV lam` is continuous on `Matrix m k ℝ`. -/
theorem continuous_partialInfoNuclearObj {T : Type*} [Fintype T] (ΔX : Matrix T k ℝ)
    (ΔV : Matrix T m ℝ) (lam : ℝ) : Continuous (partialInfoNuclearObj ΔX ΔV lam) := by
  open scoped Matrix.Norms.Frobenius in
  exact (((continuous_id.matrix_mul continuous_const).sub continuous_const).norm.pow 2).add
    (continuous_const.mul Matrix.continuous_nuclearNorm)

/-- **Attainment** of `partialInfoNuclearObj ΔX ΔV lam` on `completionFeasibleBall S_Ω δ`. -/
theorem exists_min_partialInfoNuclearObj {T : Type*} [Fintype T] (ΔX : Matrix T k ℝ)
    (ΔV : Matrix T m ℝ) (S_Ω : Matrix m k ℝ) {lam δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ S_sharp ∈ completionFeasibleBall S_Ω δ,
      IsMinOn (partialInfoNuclearObj ΔX ΔV lam) (completionFeasibleBall S_Ω δ) S_sharp :=
  (isCompact_completionFeasibleBall S_Ω δ).exists_isMinOn
    ⟨S_Ω, self_mem_completionFeasibleBall S_Ω hδ⟩
    (continuous_partialInfoNuclearObj ΔX ΔV lam).continuousOn

open scoped Matrix.Norms.Frobenius in
/-- Online exponentially smoothed nuclear-norm sensitivity objective
`‖Δv_t - S *ᵥ Δx_t‖₂ ^ 2 + lam * ‖S‖_* + c * ∑_{s : Fin t} γ^{s + 1} * ‖S_hist s - S‖_F ^ 2`. -/
def onlineSmoothedNuclearObj {t : ℕ} (Δv_t : m → ℝ) (Δx_t : k → ℝ)
    (S_hist : Fin t → Matrix m k ℝ) (lam c γ : ℝ) (S : Matrix m k ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Δv_t - S *ᵥ Δx_t)‖ ^ 2 + lam * S.nuclearNorm +
    c * ∑ s : Fin t, γ ^ (s.1 + 1) * ‖S_hist s - S‖ ^ 2
open scoped Matrix.Norms.Frobenius in
theorem onlineSmoothedNuclearObj_def {t : ℕ} (Δv_t : m → ℝ) (Δx_t : k → ℝ)
    (S_hist : Fin t → Matrix m k ℝ) (lam c γ : ℝ) (S : Matrix m k ℝ) :
    onlineSmoothedNuclearObj Δv_t Δx_t S_hist lam c γ S =
      ‖WithLp.toLp 2 (Δv_t - S *ᵥ Δx_t)‖ ^ 2 + lam * S.nuclearNorm +
        c * ∑ s : Fin t, γ ^ (s.1 + 1) * ‖S_hist s - S‖ ^ 2 := rfl

/-- `onlineSmoothedNuclearObj Δv_t Δx_t S_hist lam c γ` is continuous on `Matrix m k ℝ`. -/
theorem continuous_onlineSmoothedNuclearObj {t : ℕ} (Δv_t : m → ℝ) (Δx_t : k → ℝ)
    (S_hist : Fin t → Matrix m k ℝ) (lam c γ : ℝ) :
    Continuous (onlineSmoothedNuclearObj Δv_t Δx_t S_hist lam c γ) := by
  have h1 : Continuous (fun S : Matrix m k ℝ ↦ ‖WithLp.toLp 2 (Δv_t - S *ᵥ Δx_t)‖ ^ 2) := by
    have heq : (fun S : Matrix m k ℝ ↦ ‖WithLp.toLp 2 (Δv_t - S *ᵥ Δx_t)‖ ^ 2) =
        fun S : Matrix m k ℝ ↦ ∑ i : m, (Δv_t i - ∑ j : k, S i j * Δx_t j) ^ 2 := by
      ext S; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    rw [heq]; refine continuous_sum_finset Finset.univ fun i _ ↦ (continuous_const.sub ?_).pow 2
    refine continuous_sum_finset Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp
      (continuous_apply i : Continuous fun S : Matrix m k ℝ ↦ S i)).mul continuous_const
  open scoped Matrix.Norms.Frobenius in
  have h3 : Continuous (fun S : Matrix m k ℝ ↦
      c * ∑ s : Fin t, γ ^ (s.1 + 1) * ‖S_hist s - S‖ ^ 2) :=
    continuous_const.mul <| continuous_sum_finset Finset.univ fun _ _ ↦
      continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2)
  exact (h1.add (continuous_const.mul Matrix.continuous_nuclearNorm)).add h3

/-- For `0 < t`, `0 ≤ lam`, `0 < c`, and `0 < γ` (including `γ ∈ Set.Ioo 0 1`),
`onlineSmoothedNuclearObj` is **strictly convex** on `Matrix m k ℝ`. -/
theorem strictConvexOn_onlineSmoothedNuclearObj {t : ℕ} (ht : 0 < t) (Δv_t : m → ℝ)
    (Δx_t : k → ℝ) (S_hist : Fin t → Matrix m k ℝ) {lam c γ : ℝ} (hlam : 0 ≤ lam) (hc : 0 < c)
    (hγ : 0 < γ) :
    StrictConvexOn ℝ Set.univ (onlineSmoothedNuclearObj Δv_t Δx_t S_hist lam c γ) := by
  let s₀ : Fin t := ⟨0, ht⟩
  have hrest : ConvexOn ℝ Set.univ (open scoped Matrix.Norms.Frobenius in
      fun S : Matrix m k ℝ ↦ ∑ s ∈ Finset.univ.erase s₀, γ ^ (s.1 + 1) * ‖S_hist s - S‖ ^ 2) :=
    convexOn_sum_finset (Finset.univ.erase s₀) fun s _ ↦
      (strictConvexOn_frobenius_sub_sq (S_hist s)).convexOn.smul (pow_nonneg hγ.le _)
  have hs₀ : StrictConvexOn ℝ Set.univ (open scoped Matrix.Norms.Frobenius in
      fun S : Matrix m k ℝ ↦ γ ^ (s₀.1 + 1) * ‖S_hist s₀ - S‖ ^ 2) :=
    strictConvexOn_mul_pos (pow_pos hγ _) (strictConvexOn_frobenius_sub_sq (S_hist s₀))
  have hsum_strict : StrictConvexOn ℝ Set.univ (open scoped Matrix.Norms.Frobenius in
      fun S : Matrix m k ℝ ↦ ∑ s : Fin t, γ ^ (s.1 + 1) * ‖S_hist s - S‖ ^ 2) :=
    (hs₀.add_convexOn hrest).congr fun S _ ↦ by
      open scoped Matrix.Norms.Frobenius in
      simpa only [Pi.add_apply] using Finset.add_sum_erase Finset.univ
        (fun s : Fin t ↦ γ ^ (s.1 + 1) * ‖S_hist s - S‖ ^ 2) (Finset.mem_univ s₀)
  exact ((convexOn_onlineDataTerm Δv_t Δx_t).add (Matrix.convexOn_nuclearNorm.smul hlam))
    |>.add_strictConvexOn (strictConvexOn_mul_pos hc hsum_strict)

/-- **Existence and uniqueness** for online exponentially smoothed sensitivity recovery. -/
theorem existsUnique_min_onlineSmoothedNuclearObj {t : ℕ} (ht : 0 < t) (Δv_t : m → ℝ)
    (Δx_t : k → ℝ) (S_hist : Fin t → Matrix m k ℝ) (S_Ω : Matrix m k ℝ) {lam c γ δ : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 < c) (hγ : 0 < γ) (hδ : 0 ≤ δ) :
    ∃! S_sharp : Matrix m k ℝ, S_sharp ∈ completionFeasibleBall S_Ω δ ∧
      IsMinOn (onlineSmoothedNuclearObj Δv_t Δx_t S_hist lam c γ)
        (completionFeasibleBall S_Ω δ) S_sharp :=
  existsUnique_min_of_strictConvexOn (isCompact_completionFeasibleBall S_Ω δ)
    (convex_completionFeasibleBall S_Ω δ) ⟨S_Ω, self_mem_completionFeasibleBall S_Ω hδ⟩
    (continuous_onlineSmoothedNuclearObj Δv_t Δx_t S_hist lam c γ)
    (strictConvexOn_onlineSmoothedNuclearObj ht Δv_t Δx_t S_hist hlam hc hγ)
end NuclearObjectives

end Papers.arxiv_2212_01471
