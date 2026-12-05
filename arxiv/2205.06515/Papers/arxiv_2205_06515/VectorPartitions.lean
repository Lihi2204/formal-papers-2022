module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Rearrangement
public import Papers.arxiv_2205_06515.VectorMLE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Refutation of Corollary 7 and the $m$-th Partition Algorithm

This module formalizes the ERM-realizable Case-2 refutation of Corollary 7 (`\label{col:1}`),
Definition 8 ($m$-th partition, with Case-1 indexed repair), and Algorithm 2 (`\label{alg:2}`)
discrete global optimality from Section IV (`\label{sec:4}`) of Xinyi Tong, Jian Xu, and Shao-Lun
Huang, *"An Information-theoretic Method for Collaborative Distributed Learning with Limited
Communication"* (`arXiv:2205.06515v1`) under standard Lean axioms.

## Main declarations

- Standing-hypothesis non-vacuity and Case-2 refutation of Corollary 7 (`\label{col:1}`):
  `exists_corollary7_standing_hypotheses_witness`, `exists_corollary7_strict_counterexample`,
  `refute_corollary7_vector_eigenvector_optimality`.
- Definition 8 ($m$-th partition, Case-1 repair via `IsIndexedMthPartition`) and Algorithm 2
  (`\label{alg:2}`) full global optimality over injective eigenvector allocations:
  `not_exists_isMthPartition_two_fin_one`, `exists_isIndexedMthPartition_two_fin_one`,
  `IsIndexedMthPartition.sum_card_eq`, `IsIndexedMthPartition.sum_weight_eq`,
  `isIndexedMthPartition_of_injective_allocation`,
  `exists_injective_allocation_of_isIndexedMthPartition`,
  `exists_antitone_isIndexedMthPartition_le_discreteVectorEPR`, `algorithm2_global_optimality`.
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2205_06515

/-! ### Standing-hypothesis non-vacuity and Case-2 refutation of Corollary 7 -/

section Corollary7Refutation

private def ce4P : Fin 4 → ℝ := fun _ ↦ 1 / 4

private def ce4V : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)],
    ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)],
    ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2],
    ![1 / 2, 1 / 2, 1 / 2, 1 / 2]]

private def ce4Phi (a t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) + a * Real.sin t

private def ce4Coeff (x : Fin 4) : Fin 3 → ℝ :=
  ![20 * ce4V 0 x, 2 * Real.sqrt 3 * ce4V 1 x, 2 * ce4V 2 x]

private def ce4Loss (x : Fin 4) (θ : Fin 3 → ℝ) : ℝ :=
  ∑ r : Fin 3, ce4Phi (ce4Coeff x r) (θ r)

private def ce4Lam : Fin 4 → ℝ := ![100, 3, 1, 0]

private def ce4Mu : Fin 2 → Fin 2 → Fin 4 → ℝ :=
  ![![ce4V 0, (1 / Real.sqrt 2) • ce4V 1 + (1 / Real.sqrt 2) • ce4V 2],
    ![ce4V 0, (2 / Real.sqrt 5) • ce4V 1 - (1 / Real.sqrt 5) • ce4V 2]]

private theorem ce4P_isPos : IsPosDistribution ce4P := by
  rw [isPosDistribution_iff]
  refine ⟨fun _ ↦ by norm_num [ce4P], ?_⟩
  rw [Fin.sum_univ_four]
  norm_num [ce4P]

private theorem ce4V_ortho (j₁ j₂ : Fin 4) :
    ce4V j₁ ⬝ᵥ ce4V j₂ = if j₁ = j₂ then 1 else 0 := by
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp [ce4V, dotProduct, Fin.sum_univ_four] <;> norm_num

private theorem ce4V_sum_outerProd : ∑ j : Fin 4, outerProd (ce4V j) = 1 := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  fin_cases x₁ <;> fin_cases x₂ <;>
    simp [Matrix.sum_apply, outerProd_apply, ce4V, Fin.sum_univ_four] <;> norm_num

private theorem ce4V_sum_zero (r : Fin 3) : ∑ x : Fin 4, ce4V r.castSucc x = 0 := by
  fin_cases r <;> simp [ce4V, Fin.sum_univ_four]

private theorem ce4Lam_strictAnti : StrictAnti ce4Lam := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | norm_num [ce4Lam]

private theorem ce4Phi_contDiff (a : ℝ) : ContDiff ℝ 2 (ce4Phi a) := by
  unfold ce4Phi
  have hbase : ContDiff ℝ 2 (fun t : ℝ ↦ 1 + t ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hsqrt : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) :=
    hbase.sqrt fun t ↦ by positivity
  exact hsqrt.add (contDiff_const.mul Real.contDiff_sin)

private theorem ce4Phi_hasDerivAt (a t : ℝ) :
    HasDerivAt (ce4Phi a) (t / Real.sqrt (1 + t ^ 2) + a * Real.cos t) t := by
  unfold ce4Phi
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
    have h0 := hsq.sqrt (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
    have heq : 2 * t / (2 * Real.sqrt (1 + t ^ 2)) = t / Real.sqrt (1 + t ^ 2) := by
      have hpos : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    rwa [heq] at h0
  have hsin : HasDerivAt (fun s : ℝ ↦ a * Real.sin s) (a * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul a
  exact hsqrt.fun_add hsin

private theorem ce4Phi_lipschitz (a : ℝ) : ∃ K : NNReal, LipschitzWith K (ce4Phi a) := by
  let K : NNReal := ⟨1 + |a|, by positivity⟩
  refine ⟨K, ?_⟩
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (ce4Phi_hasDerivAt a t).differentiableAt) fun t ↦ ?_
  rw [(ce4Phi_hasDerivAt a t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have h1 : |t / Real.sqrt (1 + t ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)),
      div_le_one (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2))]
    calc
      |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h2 : |a * Real.cos t| ≤ |a| := by
    rw [abs_mul]
    calc
      |a| * |Real.cos t| ≤ |a| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg a)
      _ = |a| := mul_one _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem ce4Loss_contDiff (x : Fin 4) : ContDiff ℝ 2 (ce4Loss x) := by
  unfold ce4Loss
  refine ContDiff.sum fun r _ ↦ ?_
  exact (ce4Phi_contDiff (ce4Coeff x r)).comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) r)

private theorem ce4Loss_lipschitz (x : Fin 4) : ∃ K : NNReal, LipschitzWith K (ce4Loss x) := by
  obtain ⟨K₀, hK₀⟩ := ce4Phi_lipschitz (ce4Coeff x 0)
  obtain ⟨K₁, hK₁⟩ := ce4Phi_lipschitz (ce4Coeff x 1)
  obtain ⟨K₂, hK₂⟩ := ce4Phi_lipschitz (ce4Coeff x 2)
  refine ⟨K₀ + K₁ + K₂, ?_⟩
  have hfn : ce4Loss x =
      fun θ : Fin 3 → ℝ ↦
        ce4Phi (ce4Coeff x 0) (θ 0) + ce4Phi (ce4Coeff x 1) (θ 1) +
          ce4Phi (ce4Coeff x 2) (θ 2) := by
    ext θ
    simp [ce4Loss, Fin.sum_univ_three, add_assoc]
  rw [hfn]
  have h0 : LipschitzWith K₀ (fun θ : Fin 3 → ℝ ↦ ce4Phi (ce4Coeff x 0) (θ 0)) := by
    simpa [Function.comp_def] using hK₀.comp (LipschitzWith.eval (α := fun _ : Fin 3 ↦ ℝ) 0)
  have h1 : LipschitzWith K₁ (fun θ : Fin 3 → ℝ ↦ ce4Phi (ce4Coeff x 1) (θ 1)) := by
    simpa [Function.comp_def] using hK₁.comp (LipschitzWith.eval (α := fun _ : Fin 3 ↦ ℝ) 1)
  have h2 : LipschitzWith K₂ (fun θ : Fin 3 → ℝ ↦ ce4Phi (ce4Coeff x 2) (θ 2)) := by
    simpa [Function.comp_def] using hK₂.comp (LipschitzWith.eval (α := fun _ : Fin 3 ↦ ℝ) 2)
  exact (h0.add h1).add h2

private theorem ce4PopRisk_eq (θ : Fin 3 → ℝ) :
    popRisk ce4P ce4Loss θ = ∑ r : Fin 3, Real.sqrt (1 + (θ r) ^ 2) := by
  rw [popRisk_def]
  have hcoeff_sum : ∀ r : Fin 3, ∑ x : Fin 4, ce4Coeff x r = 0 := by
    intro r
    fin_cases r
    · change ∑ x : Fin 4, 20 * ce4V 0 x = 0
      rw [← Finset.mul_sum, show (∑ x : Fin 4, ce4V 0 x) = 0 from ce4V_sum_zero 0, mul_zero]
    · change ∑ x : Fin 4, 2 * Real.sqrt 3 * ce4V 1 x = 0
      rw [← Finset.mul_sum, show (∑ x : Fin 4, ce4V 1 x) = 0 from ce4V_sum_zero 1, mul_zero]
    · change ∑ x : Fin 4, 2 * ce4V 2 x = 0
      rw [← Finset.mul_sum, show (∑ x : Fin 4, ce4V 2 x) = 0 from ce4V_sum_zero 2, mul_zero]
  calc
    ∑ x : Fin 4, ce4P x * ce4Loss x θ
        = ∑ r : Fin 3, ∑ x : Fin 4, (1 / 4 : ℝ) * ce4Phi (ce4Coeff x r) (θ r) := by
          simp_rw [ce4P, ce4Loss, Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ r : Fin 3, Real.sqrt (1 + (θ r) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hexp :
              ∑ x : Fin 4, (1 / 4 : ℝ) * ce4Phi (ce4Coeff x r) (θ r) =
                Real.sqrt (1 + (θ r) ^ 2) +
                  (1 / 4 : ℝ) * (∑ x : Fin 4, ce4Coeff x r) * Real.sin (θ r) := by
            simp only [ce4Phi, Fin.sum_univ_four]
            ring
          rw [hexp, hcoeff_sum r]
          ring

private theorem ce4PopRisk_strict_min (θ : Fin 3 → ℝ) (hθ : θ ≠ 0) :
    popRisk ce4P ce4Loss 0 < popRisk ce4P ce4Loss θ := by
  rw [ce4PopRisk_eq, ce4PopRisk_eq]
  have hne : ∃ r : Fin 3, θ r ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hθ
    ext r
    exact hall r
  obtain ⟨r₀, hr₀⟩ := hne
  refine Finset.sum_lt_sum ?_ ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · intro r _
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (θ r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + (θ r₀) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_pos_of_ne_zero hr₀])

private theorem ce4LossGrad_eq (x : Fin 4) (θ : Fin 3 → ℝ) (d : Fin 3) :
    lossGrad ce4Loss x θ d =
      θ d / Real.sqrt (1 + (θ d) ^ 2) + ce4Coeff x d * Real.cos (θ d) := by
  rw [lossGrad_apply]
  have hterm : ∀ r : Fin 3,
      HasFDerivAt (fun θ' : Fin 3 → ℝ ↦ ce4Phi (ce4Coeff x r) (θ' r))
        ((θ r / Real.sqrt (1 + (θ r) ^ 2) + ce4Coeff x r * Real.cos (θ r)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r) θ := by
    intro r
    simpa [Function.comp_def] using
      (ce4Phi_hasDerivAt (ce4Coeff x r) (θ r)).comp_hasFDerivAt θ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r).hasFDerivAt
  have hf :
      HasFDerivAt (ce4Loss x)
        (∑ r : Fin 3, (θ r / Real.sqrt (1 + (θ r) ^ 2) + ce4Coeff x r * Real.cos (θ r)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r) θ := by
    have hloss : ce4Loss x = fun θ' : Fin 3 → ℝ ↦ ∑ r : Fin 3, ce4Phi (ce4Coeff x r) (θ' r) := rfl
    rw [hloss]
    exact HasFDerivAt.fun_sum fun r _ ↦ hterm r
  rw [hf.fderiv, FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single d]
  · simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · intro hd
    exact absurd (Finset.mem_univ d) hd

private theorem ce4LossGrad_zero (x : Fin 4) :
    lossGrad ce4Loss x 0 = ce4Coeff x := by
  ext d
  rw [ce4LossGrad_eq]
  simp

private theorem ce4PhiDeriv_hasDerivAt_zero (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2) + a * Real.cos t) 1 0 := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) 0 0 := by
    simpa using hsq.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2) ≠ 0)
  have hq : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) 1 0 := by
    simpa using hnum.fun_div hden (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0)
  have hc : HasDerivAt (fun t : ℝ ↦ a * Real.cos t) 0 0 := by
    simpa using (Real.hasDerivAt_cos (0 : ℝ)).const_mul a
  simpa using hq.fun_add hc

private theorem ce4LossHess_zero (x : Fin 4) :
    lossHess ce4Loss x 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine Matrix.ext fun d₁ d₂ ↦ ?_
  rw [lossHess_apply]
  have hfn :
      (fun θ' : Fin 3 → ℝ ↦ lossGrad ce4Loss x θ' d₁) =
        fun θ' ↦ θ' d₁ / Real.sqrt (1 + (θ' d₁) ^ 2) + ce4Coeff x d₁ * Real.cos (θ' d₁) := by
    ext θ'
    exact ce4LossGrad_eq x θ' d₁
  rw [hfn]
  have hf : HasFDerivAt
      (fun θ' : Fin 3 → ℝ ↦
        θ' d₁ / Real.sqrt (1 + (θ' d₁) ^ 2) + ce4Coeff x d₁ * Real.cos (θ' d₁))
      ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) d₁) 0 := by
    simpa [Function.comp_def] using
      (ce4PhiDeriv_hasDerivAt_zero (ce4Coeff x d₁)).comp_hasFDerivAt (0 : Fin 3 → ℝ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) d₁).hasFDerivAt
  rw [hf.fderiv, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    one_smul, Matrix.one_apply]
  by_cases h : d₁ = d₂
  · subst h; simp
  · simp [h]

private theorem ce4ExpectedHessian_eq_one :
    expectedHessian ce4P (fun x ↦ lossHess ce4Loss x 0) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [expectedHessian_def]
  simp only [ce4LossHess_zero, ce4P, Fin.sum_univ_four]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem ce4EPRNormMatrix_eigenbasis :
    IsOrthonormalEigenbasis (lossEPRNormMatrix ce4P ce4Loss 0) ce4Lam ce4V := by
  refine ⟨ce4V_ortho, ce4V_sum_outerProd, ?_⟩
  rw [lossEPRNormMatrix_def, ce4ExpectedHessian_eq_one]
  have hinv1 : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  rw [eprNormMatrix_apply, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one,
    hinv1, Matrix.one_mulVec, ce4LossGrad_zero, ce4LossGrad_zero, Matrix.sum_apply]
  simp only [ce4P, ce4Lam, ce4Coeff, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.smul_apply, smul_eq_mul, outerProd_apply]
  have hsq4 : Real.sqrt (1 / 4 * (1 / 4)) = 1 / 4 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  have hr3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hsq4]
  calc
    1 / 4 * (20 * ce4V 0 x₁ * (20 * ce4V 0 x₂) +
        2 * Real.sqrt 3 * ce4V 1 x₁ * (2 * Real.sqrt 3 * ce4V 1 x₂) +
        2 * ce4V 2 x₁ * (2 * ce4V 2 x₂))
        = 1 / 4 * (400 * (ce4V 0 x₁ * ce4V 0 x₂) +
            4 * (Real.sqrt 3 * Real.sqrt 3) * (ce4V 1 x₁ * ce4V 1 x₂) +
            4 * (ce4V 2 x₁ * ce4V 2 x₂)) := by ring
    _ = 100 * (ce4V 0 x₁ * ce4V 0 x₂) + 3 * (ce4V 1 x₁ * ce4V 1 x₂) +
          1 * (ce4V 2 x₁ * ce4V 2 x₂) + 0 * (ce4V 3 x₁ * ce4V 3 x₂) := by rw [hr3]; ring

private theorem ce4Mu_ortho (i j₁ j₂ : Fin 2) :
    ce4Mu i j₁ ⬝ᵥ ce4Mu i j₂ = if j₁ = j₂ then 1 else 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂
  · simp [ce4Mu, ce4V_ortho]
  · simp [ce4Mu, dotProduct_add, dotProduct_smul, smul_eq_mul, ce4V_ortho, h01, h02]
  · simp [ce4Mu, add_dotProduct, smul_dotProduct, smul_eq_mul, ce4V_ortho, h10, h20]
  · change ce4Mu 0 1 ⬝ᵥ ce4Mu 0 1 = if (1 : Fin 2) = 1 then 1 else 0
    simp only [ce4Mu, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ce4V_ortho, h12, h21, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    field_simp [h2ne]
    linarith [h2]
  · simp [ce4Mu, ce4V_ortho]
  · simp [ce4Mu, dotProduct_sub, dotProduct_smul, smul_eq_mul, ce4V_ortho, h01, h02]
  · simp [ce4Mu, sub_dotProduct, smul_dotProduct, smul_eq_mul, ce4V_ortho, h10, h20]
  · change ce4Mu 1 1 ⬝ᵥ ce4Mu 1 1 = if (1 : Fin 2) = 1 then 1 else 0
    simp only [ce4Mu, Matrix.cons_val_one, Matrix.cons_val_zero, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, ce4V_ortho, h12, h21, ↓reduceIte,
      mul_zero, sub_zero, zero_sub, mul_one]
    field_simp [h5ne]
    linarith [h5]

private theorem ce4Precision_eq_diag :
    orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] ce4Mu =
      ∑ j : Fin 4, (![12, 9, 6, 3] : Fin 4 → ℝ) j • outerProd (ce4V j) := by
  rw [orthonormalVectorPrecisionMatrix_def, ← ce4V_sum_outerProd, Finset.smul_sum,
    Fin.sum_univ_two]
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerProd_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, ce4Mu,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2ne, h5ne]
  rw [h2, h5]
  ring

private theorem ce4NonEigenvector_trace :
    (lossEPRNormMatrix ce4P ce4Loss 0 *
        (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] ce4Mu)⁻¹).trace = 53 / 6 := by
  rw [ce4Precision_eq_diag, ce4EPRNormMatrix_eigenbasis.sum_smul_outerProd_inv
    (by intro j; fin_cases j <;> norm_num), ce4EPRNormMatrix_eigenbasis.spectral,
    ce4EPRNormMatrix_eigenbasis.sum_smul_outerProd_mul,
    ce4EPRNormMatrix_eigenbasis.trace_sum_smul_outerProd]
  simp [ce4Lam, Fin.sum_univ_four]
  norm_num

private theorem ce4Discrete_ge (c : Fin 2 → Fin 2 → Fin 4) (hc : ∀ i, Function.Injective (c i)) :
    (1487 / 168 : ℝ) ≤ discreteVectorEPR ce4Lam (3 : ℝ) ![4, 5] c := by
  rw [discreteVectorEPR_def, Fin.sum_univ_four]
  simp only [ce4Lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, zero_div, add_zero]
  set w : Fin 4 → ℝ := fun l ↦
    ∑ i : Fin 2, ∑ _ ∈ Finset.univ.filter (fun j : Fin 2 ↦ c i j = l), (![4, 5] : Fin 2 → ℝ) i
  have hw_nn : ∀ l, 0 ≤ w l := fun l ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ by fin_cases i <;> norm_num
  have hterm1_nn : 0 ≤ (3 : ℝ) / (3 + w 1) := div_nonneg (by norm_num) (by linarith [hw_nn 1])
  have hterm2_nn : 0 ≤ (1 : ℝ) / (3 + w 2) := div_nonneg (by norm_num) (by linarith [hw_nn 2])
  have hnode : ∀ (i : Fin 2) (l : Fin 4),
      (∑ _ ∈ Finset.univ.filter (fun j : Fin 2 ↦ c i j = l), (![4, 5] : Fin 2 → ℝ) i) =
        if c i 0 = l ∨ c i 1 = l then (![4, 5] : Fin 2 → ℝ) i else 0 := by
    intro i l
    have hne : c i 0 ≠ c i 1 := fun h ↦ absurd (hc i h) (by decide)
    rw [Finset.sum_filter, Fin.sum_univ_two]
    by_cases h0 : c i 0 = l
    · have h1 : c i 1 ≠ l := fun h ↦ hne (h0.trans h.symm)
      simp [h0, h1]
    · by_cases h1 : c i 1 = l
      · simp [h0, h1]
      · simp [h0, h1]
  have hw_eq : ∀ l : Fin 4,
      w l = (if c 0 0 = l ∨ c 0 1 = l then (4 : ℝ) else 0) +
        (if c 1 0 = l ∨ c 1 1 = l then (5 : ℝ) else 0) := by
    intro l
    simp only [w, Fin.sum_univ_two, hnode, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hcover : (c 0 0 = 0 ∨ c 0 1 = 0) ∧ (c 1 0 = 0 ∨ c 1 1 = 0)
  · have hw0 : w 0 = 9 := by
      rw [hw_eq 0]
      simp only [hcover.1, hcover.2, ↓reduceIte]
      norm_num
    have hex0 : ∃ a0 : Fin 4, a0 ≠ 0 ∧ ∀ l : Fin 4, l ≠ 0 →
        ((c 0 0 = l ∨ c 0 1 = l) ↔ a0 = l) := by
      have hne : c 0 0 ≠ c 0 1 := fun h ↦ absurd (hc 0 h) (by decide)
      rcases hcover.1 with h00 | h01
      · refine ⟨c 0 1, fun h ↦ hne (h00.trans h.symm), fun l hl ↦ ?_⟩
        simp [h00, hl.symm]
      · refine ⟨c 0 0, fun h ↦ hne (h.trans h01.symm), fun l hl ↦ ?_⟩
        simp [h01, hl.symm]
    have hex1 : ∃ a1 : Fin 4, a1 ≠ 0 ∧ ∀ l : Fin 4, l ≠ 0 →
        ((c 1 0 = l ∨ c 1 1 = l) ↔ a1 = l) := by
      have hne : c 1 0 ≠ c 1 1 := fun h ↦ absurd (hc 1 h) (by decide)
      rcases hcover.2 with h10 | h11
      · refine ⟨c 1 1, fun h ↦ hne (h10.trans h.symm), fun l hl ↦ ?_⟩
        simp [h10, hl.symm]
      · refine ⟨c 1 0, fun h ↦ hne (h.trans h11.symm), fun l hl ↦ ?_⟩
        simp [h11, hl.symm]
    obtain ⟨a0, ha0_ne, ha0⟩ := hex0
    obtain ⟨a1, ha1_ne, ha1⟩ := hex1
    have hw1 : w 1 = (if a0 = 1 then (4 : ℝ) else 0) + (if a1 = 1 then (5 : ℝ) else 0) := by
      simp only [hw_eq 1, ha0 1 (by decide), ha1 1 (by decide)]
    have hw2 : w 2 = (if a0 = 2 then (4 : ℝ) else 0) + (if a1 = 2 then (5 : ℝ) else 0) := by
      simp only [hw_eq 2, ha0 2 (by decide), ha1 2 (by decide)]
    change (1487 / 168 : ℝ) ≤ 100 / (3 + w 0) + 3 / (3 + w 1) + 1 / (3 + w 2)
    rw [hw0, hw1, hw2]
    fin_cases a0 <;> fin_cases a1
    all_goals first
      | exact absurd rfl ha0_ne
      | exact absurd rfl ha1_ne
      | (simp; norm_num)
  · have hw0_le : w 0 ≤ 5 := by
      rw [hw_eq 0]
      by_cases h0 : c 0 0 = 0 ∨ c 0 1 = 0
      · have h1 : ¬ (c 1 0 = 0 ∨ c 1 1 = 0) := fun h1 ↦ hcover ⟨h0, h1⟩
        simp only [h0, h1, ↓reduceIte]
        norm_num
      · simp only [h0, ↓reduceIte]
        split_ifs <;> norm_num
    have hterm0 : (100 : ℝ) / 8 ≤ 100 / (3 + w 0) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith [hw_nn 0]) (by linarith)
    linarith

private theorem ce4Eigenvector_trace_ge (c : Fin 2 → Fin 2 → Fin 4)
    (hc : ∀ i, Function.Injective (c i)) {s : Fin 2 → Fin 2 → ℝ} (hs : ∀ i j, s i j ^ 2 = 1) :
    (1487 / 168 : ℝ) ≤
      (lossEPRNormMatrix ce4P ce4Loss 0 *
        (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5]
          (fun i j ↦ s i j • ce4V (c i j)))⁻¹).trace := by
  rw [trace_mul_orthonormalVectorPrecisionMatrix_inv_of_signed_eigenvectors
    ce4EPRNormMatrix_eigenbasis (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) c hs]
  exact ce4Discrete_ge c hc

private theorem continuous_orthonormalVectorPrecisionMatrix_inv {n₀ : ℝ} {n : Fin 2 → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) :
    Continuous (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦
      (orthonormalVectorPrecisionMatrix n₀ n μ)⁻¹) := by
  have hcoord : ∀ (i j : Fin 2) (x : Fin 4),
      Continuous (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦ μ i j x) :=
    fun i j x ↦ (continuous_apply x).comp ((continuous_apply j).comp (continuous_apply i))
  have hA : Continuous (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦
      orthonormalVectorPrecisionMatrix n₀ n μ) := by
    refine continuous_matrix fun x₁ x₂ ↦ ?_
    have hfun :
        (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦
            orthonormalVectorPrecisionMatrix n₀ n μ x₁ x₂) =
          fun μ ↦ n₀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) x₁ x₂ +
            (n 0 * (μ 0 0 x₁ * μ 0 0 x₂) + n 0 * (μ 0 1 x₁ * μ 0 1 x₂)) +
            (n 1 * (μ 1 0 x₁ * μ 1 0 x₂) + n 1 * (μ 1 1 x₁ * μ 1 1 x₂)) := by
      ext μ
      simp [orthonormalVectorPrecisionMatrix_def, outerProd_apply, Fin.sum_univ_two]
      ring
    rw [hfun]
    have ht : ∀ i j : Fin 2, Continuous (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦
        n i * (μ i j x₁ * μ i j x₂)) :=
      fun i j ↦ continuous_const.mul ((hcoord i j x₁).mul (hcoord i j x₂))
    exact (continuous_const.add ((ht 0 0).add (ht 0 1))).add ((ht 1 0).add (ht 1 1))
  rw [continuous_iff_continuousAt]
  intro μ
  exact (hA.continuousAt).matrix_inv
    (posDef_orthonormalVectorPrecisionMatrix hn₀ hn μ).det_pos.ne'

private theorem exists_globalMin_ce4Obj :
    ∃ μStar : Fin 2 → Fin 2 → Fin 4 → ℝ,
      (∀ i j₁ j₂, μStar i j₁ ⬝ᵥ μStar i j₂ = if j₁ = j₂ then 1 else 0) ∧
      ∀ μ : Fin 2 → Fin 2 → Fin 4 → ℝ,
        (∀ i j₁ j₂, μ i j₁ ⬝ᵥ μ i j₂ = if j₁ = j₂ then 1 else 0) →
        (lossEPRNormMatrix ce4P ce4Loss 0 *
            (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] μStar)⁻¹).trace ≤
          (lossEPRNormMatrix ce4P ce4Loss 0 *
            (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace := by
  let S : Set (Fin 2 → Fin 2 → Fin 4 → ℝ) :=
    {μ | ∀ i j₁ j₂, μ i j₁ ⬝ᵥ μ i j₂ = if j₁ = j₂ then 1 else 0}
  have hcoord : ∀ (i j : Fin 2) (x : Fin 4),
      Continuous (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦ μ i j x) :=
    fun i j x ↦ (continuous_apply x).comp ((continuous_apply j).comp (continuous_apply i))
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ i : Fin 2, ⋂ j₁ : Fin 2, ⋂ j₂ : Fin 2,
        {μ : Fin 2 → Fin 2 → Fin 4 → ℝ | μ i j₁ ⬝ᵥ μ i j₂ = if j₁ = j₂ then 1 else 0} := by
      ext μ
      simp [S]
    rw [hEq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j₁ ↦ isClosed_iInter fun j₂ ↦
      isClosed_eq ?_ continuous_const
    have hdot : (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦ μ i j₁ ⬝ᵥ μ i j₂) =
        fun μ ↦ μ i j₁ 0 * μ i j₂ 0 + μ i j₁ 1 * μ i j₂ 1 +
          μ i j₁ 2 * μ i j₂ 2 + μ i j₁ 3 * μ i j₂ 3 := by
      ext μ
      simp [dotProduct, Fin.sum_univ_four]
    rw [hdot]
    exact (((hcoord i j₁ 0).mul (hcoord i j₂ 0)).add ((hcoord i j₁ 1).mul (hcoord i j₂ 1))).add
      ((hcoord i j₁ 2).mul (hcoord i j₂ 2)) |>.add ((hcoord i j₁ 3).mul (hcoord i j₂ 3))
  have hS_sub :
      S ⊆ Set.pi Set.univ (fun _ : Fin 2 ↦
        Set.pi Set.univ (fun _ : Fin 2 ↦
          Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc (-1 : ℝ) 1))) := by
    intro μ hμ i _ j _ x _
    have hsq : (μ i j x) ^ 2 ≤ 1 := by
      have h1 : μ i j ⬝ᵥ μ i j = 1 := by simpa using hμ i j j
      have hle : μ i j x * μ i j x ≤ ∑ y : Fin 4, μ i j y * μ i j y :=
        Finset.single_le_sum (fun y _ ↦ mul_self_nonneg (μ i j y)) (Finset.mem_univ x)
      rw [sq]
      exact hle.trans_eq h1
    constructor <;> nlinarith
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨ce4Mu, ce4Mu_ortho⟩
  have hcont :
      Continuous (fun μ : Fin 2 → Fin 2 → Fin 4 → ℝ ↦
        (lossEPRNormMatrix ce4P ce4Loss 0 *
          (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace) := by
    have hinv := continuous_orthonormalVectorPrecisionMatrix_inv (n₀ := (3 : ℝ)) (n := ![4, 5])
      (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    exact (continuous_const.matrix_mul hinv).matrix_trace
  obtain ⟨μStar, hμStarS, hmin⟩ := hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
  exact ⟨μStar, hμStarS, fun μ hμ ↦ hmin hμ⟩

/-- Standing-hypothesis non-vacuity witness for vector transmission: there exist a strictly
positive distribution on `Fin 4`, a `C²` globally Lipschitz loss on `ℝ³` with a unique global risk
minimizer `θStar`, positive definite expected Hessian, strictly decreasing nonnegative eigenvalues
of the EPR norm matrix, and distinct positive natural sample sizes. -/
theorem exists_corollary7_standing_hypotheses_witness :
    ∃ (P : Fin 4 → ℝ) (l : Fin 4 → (Fin 3 → ℝ) → ℝ) (θStar : Fin 3 → ℝ)
      (lam : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) (n₀ : ℕ) (n : Fin 2 → ℕ),
      IsPosDistribution P ∧
      (∀ x, ContDiff ℝ 2 (l x)) ∧
      (∀ x, ∃ K : NNReal, LipschitzWith K (l x)) ∧
      (∀ θ, θ ≠ θStar → popRisk P l θStar < popRisk P l θ) ∧
      (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef ∧
      IsOrthonormalEigenbasis (lossEPRNormMatrix P l θStar) lam v ∧
      StrictAnti lam ∧
      (∀ j, 0 ≤ lam j) ∧
      0 < n₀ ∧ (∀ i, 0 < n i) ∧ n 0 ≠ n 1 ∧ n₀ ≠ n 0 ∧ n₀ ≠ n 1 := by
  refine ⟨ce4P, ce4Loss, 0, ce4Lam, ce4V, 3, ![4, 5],
    ce4P_isPos, ce4Loss_contDiff, ce4Loss_lipschitz, ce4PopRisk_strict_min, ?_,
    ce4EPRNormMatrix_eigenbasis, ce4Lam_strictAnti, ?_, by omega, ?_, by simp, by simp, by simp⟩
  · rw [ce4ExpectedHessian_eq_one]
    exact Matrix.PosDef.one
  · intro j
    fin_cases j <;> norm_num [ce4Lam]
  · intro i
    fin_cases i <;> simp

/-- Quantitative ERM-realizable counterexample to global eigenvector optimality for vector
transmission on `Fin 4` with `D = 3`, `k = 2`, `m = 2`, and distinct positive natural sample sizes
`n₀ = 3, n₁ = 4, n₂ = 5`: there exists an orthonormal frame tuple `μ` achieving trace objective
`53 / 6 = 1484 / 168`, whereas every orthonormal signed eigenvector allocation achieves at least
`1487 / 168 > 53 / 6`. -/
theorem exists_corollary7_strict_counterexample :
    ∃ (P : Fin 4 → ℝ) (l : Fin 4 → (Fin 3 → ℝ) → ℝ) (θStar : Fin 3 → ℝ)
      (lam : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) (μ : Fin 2 → Fin 2 → Fin 4 → ℝ),
      IsPosDistribution P ∧
      (∀ x, ContDiff ℝ 2 (l x)) ∧
      (∀ x, ∃ K : NNReal, LipschitzWith K (l x)) ∧
      (∀ θ, θ ≠ θStar → popRisk P l θStar < popRisk P l θ) ∧
      (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef ∧
      IsOrthonormalEigenbasis (lossEPRNormMatrix P l θStar) lam v ∧
      StrictAnti lam ∧
      (∀ j, 0 ≤ lam j) ∧
      (∀ i j₁ j₂, μ i j₁ ⬝ᵥ μ i j₂ = if j₁ = j₂ then 1 else 0) ∧
      (lossEPRNormMatrix P l θStar *
          (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace = 53 / 6 ∧
      (∀ (c : Fin 2 → Fin 2 → Fin 4) (s : Fin 2 → Fin 2 → ℝ),
        (∀ i, Function.Injective (c i)) → (∀ i j, s i j ^ 2 = 1) →
        (1487 / 168 : ℝ) ≤ (lossEPRNormMatrix P l θStar *
          (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5]
            (fun i j ↦ s i j • v (c i j)))⁻¹).trace) ∧
      (∀ (c : Fin 2 → Fin 2 → Fin 4) (s : Fin 2 → Fin 2 → ℝ),
        (∀ i, Function.Injective (c i)) → (∀ i j, s i j ^ 2 = 1) →
        (lossEPRNormMatrix P l θStar *
            (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace <
          (lossEPRNormMatrix P l θStar *
            (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5]
              (fun i j ↦ s i j • v (c i j)))⁻¹).trace) := by
  refine ⟨ce4P, ce4Loss, 0, ce4Lam, ce4V, ce4Mu,
    ce4P_isPos, ce4Loss_contDiff, ce4Loss_lipschitz, ce4PopRisk_strict_min,
    by rw [ce4ExpectedHessian_eq_one]; exact Matrix.PosDef.one,
    ce4EPRNormMatrix_eigenbasis, ce4Lam_strictAnti,
    fun j ↦ by fin_cases j <;> norm_num [ce4Lam],
    ce4Mu_ortho, ce4NonEigenvector_trace,
    fun c s hc hs ↦ ce4Eigenvector_trace_ge c hc hs,
    fun c s hc hs ↦ by
      rw [ce4NonEigenvector_trace]
      linarith [ce4Eigenvector_trace_ge c hc hs]⟩

/-- Exact refutation of global eigenvector optimality for vector transmission under all standing
and local hypotheses of the ERM distributed learning model: on `Fin 4` with `D = 3`, `k = 2`,
`m = 2`, and distinct positive natural sample sizes `n₀ = 3, n₁ = 4, n₂ = 5`, the continuous
Stiefel-product objective attains a global minimum strictly below the best orthonormal signed
eigenvector allocation (`53 / 6 < 1487 / 168`), so no global minimizer can consist solely of
eigenvectors of the EPR norm matrix. -/
theorem refute_corollary7_vector_eigenvector_optimality :
    ¬ (∀ (P : Fin 4 → ℝ) (l : Fin 4 → (Fin 3 → ℝ) → ℝ) (θStar : Fin 3 → ℝ)
      (lam : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) (n₀ : ℕ) (n : Fin 2 → ℕ),
      IsPosDistribution P →
      (∀ x, ContDiff ℝ 2 (l x)) →
      (∀ x, ∃ K : NNReal, LipschitzWith K (l x)) →
      (∀ θ, θ ≠ θStar → popRisk P l θStar < popRisk P l θ) →
      (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef →
      IsOrthonormalEigenbasis (lossEPRNormMatrix P l θStar) lam v →
      StrictAnti lam →
      (∀ j, 0 ≤ lam j) →
      0 < n₀ →
      (∀ i, 0 < n i) →
      n 0 ≠ n 1 →
      n₀ ≠ n 0 →
      n₀ ≠ n 1 →
      ∀ (μStar : Fin 2 → Fin 2 → Fin 4 → ℝ),
        (∀ i j₁ j₂, μStar i j₁ ⬝ᵥ μStar i j₂ = if j₁ = j₂ then 1 else 0) →
        (∀ μ : Fin 2 → Fin 2 → Fin 4 → ℝ,
          (∀ i j₁ j₂, μ i j₁ ⬝ᵥ μ i j₂ = if j₁ = j₂ then 1 else 0) →
          (lossEPRNormMatrix P l θStar *
              (orthonormalVectorPrecisionMatrix (n₀ : ℝ) (fun i ↦ (n i : ℝ)) μStar)⁻¹).trace ≤
            (lossEPRNormMatrix P l θStar *
              (orthonormalVectorPrecisionMatrix (n₀ : ℝ) (fun i ↦ (n i : ℝ)) μ)⁻¹).trace) →
        ∀ i j, ∃ l : Fin 4, μStar i j = v l ∨ μStar i j = -v l) := by
  intro hCor
  obtain ⟨μStar, hμStar_ortho, hμStar_min⟩ := exists_globalMin_ce4Obj
  have hcast : (fun i : Fin 2 ↦ ((![4, 5] : Fin 2 → ℕ) i : ℝ)) = ![4, 5] := by
    ext i
    fin_cases i <;> norm_num
  have hmin_cast :
      ∀ μ : Fin 2 → Fin 2 → Fin 4 → ℝ,
        (∀ i j₁ j₂, μ i j₁ ⬝ᵥ μ i j₂ = if j₁ = j₂ then 1 else 0) →
        (lossEPRNormMatrix ce4P ce4Loss 0 *
            (orthonormalVectorPrecisionMatrix ((3 : ℕ) : ℝ)
              (fun i ↦ ((![4, 5] : Fin 2 → ℕ) i : ℝ)) μStar)⁻¹).trace ≤
          (lossEPRNormMatrix ce4P ce4Loss 0 *
            (orthonormalVectorPrecisionMatrix ((3 : ℕ) : ℝ)
              (fun i ↦ ((![4, 5] : Fin 2 → ℕ) i : ℝ)) μ)⁻¹).trace := by
    simpa [hcast] using hμStar_min
  have heig :=
    hCor ce4P ce4Loss 0 ce4Lam ce4V 3 ![4, 5]
      ce4P_isPos ce4Loss_contDiff ce4Loss_lipschitz ce4PopRisk_strict_min
      (by rw [ce4ExpectedHessian_eq_one]; exact Matrix.PosDef.one)
      ce4EPRNormMatrix_eigenbasis ce4Lam_strictAnti
      (fun j ↦ by fin_cases j <;> norm_num [ce4Lam])
      (by omega) (fun i ↦ by fin_cases i <;> simp) (by simp) (by simp) (by simp)
      μStar hμStar_ortho hmin_cast
  choose c hc using heig
  let s : Fin 2 → Fin 2 → ℝ := fun i j ↦ if μStar i j = ce4V (c i j) then 1 else -1
  have hs : ∀ i j, s i j ^ 2 = 1 := by
    intro i j
    dsimp only [s]
    split_ifs <;> norm_num
  have hμStar_eq : μStar = fun i j ↦ s i j • ce4V (c i j) := by
    ext i j x
    dsimp only [s]
    rcases hc i j with hpos | hneg
    · simp [hpos]
    · split_ifs with h
      · simp [h]
      · simp [hneg]
  have hc_inj : ∀ i, Function.Injective (c i) := by
    intro i j₁ j₂ hEq
    by_contra hne
    have hortho := hμStar_ortho i j₁ j₂
    simp only [hne, ↓reduceIte, hμStar_eq] at hortho
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hEq, ce4V_ortho, ↓reduceIte,
      mul_one] at hortho
    have hsq : (s i j₂ * s i j₁) ^ 2 = 1 := by
      rw [mul_pow, hs i j₂, hs i j₁, one_mul]
    rw [hortho] at hsq
    norm_num at hsq
  have hlower :
      (1487 / 168 : ℝ) ≤
        (lossEPRNormMatrix ce4P ce4Loss 0 *
          (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] μStar)⁻¹).trace := by
    rw [hμStar_eq]
    exact ce4Eigenvector_trace_ge c hc_inj hs
  have hupper :
      (lossEPRNormMatrix ce4P ce4Loss 0 *
        (orthonormalVectorPrecisionMatrix (3 : ℝ) ![4, 5] μStar)⁻¹).trace ≤ 53 / 6 := by
    rw [← ce4NonEigenvector_trace]
    exact hμStar_min ce4Mu ce4Mu_ortho
  linarith

end Corollary7Refutation

/-! ### Part 3: The $m$-th partition and Algorithm 2 discrete global optimality -/

section MthPartitionAndAlgorithm2

/-- Counterexample showing that no literal set-of-subsets $2$-th partition `IsMthPartition 2`
exists on a singleton `Fin 1`, because only one nonempty subset `{0}` exists. -/
theorem not_exists_isMthPartition_two_fin_one :
    ¬ ∃ 𝒯 : Finset (Finset (Fin 1)), IsMthPartition 2 𝒯 := by
  rintro ⟨𝒯, h𝒯⟩
  have hsub : 𝒯.filter (fun A : Finset (Fin 1) ↦ (0 : Fin 1) ∈ A) ⊆ {Finset.univ} := by
    intro A hA
    have h0 : (0 : Fin 1) ∈ A := (Finset.mem_filter.mp hA).2
    rw [Finset.mem_singleton]
    ext x
    fin_cases x
    simp [h0]
  have hcard_le : (𝒯.filter (fun A : Finset (Fin 1) ↦ (0 : Fin 1) ∈ A)).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  have hcard_eq : (𝒯.filter (fun A : Finset (Fin 1) ↦ (0 : Fin 1) ∈ A)).card = 2 :=
    h𝒯.card_filter_mem_eq 0
  omega

/-- Allowing repeated node subsets via `IsIndexedMthPartition` resolves the literal
set-of-subsets obstruction: a $2$-th indexed partition of `Fin 1` is witnessed by two copies of
`{0}`. -/
theorem exists_isIndexedMthPartition_two_fin_one :
    ∃ (r : ℕ) (t : Fin r → Finset (Fin 1)), IsIndexedMthPartition 2 t := by
  refine ⟨2, fun _ : Fin 2 ↦ {0}, ?_, ?_, ?_⟩
  · intro j
    exact ⟨0, Finset.mem_singleton_self 0⟩
  · ext x
    fin_cases x
    simp
  · intro a
    fin_cases a
    simp

/-- Double-counting identity for an indexed $m$-th partition: the block cardinalities sum to
$m |T|$. -/
theorem IsIndexedMthPartition.sum_card_eq {T : Type*} [Fintype T] [DecidableEq T] {r m : ℕ}
    {t : Fin r → Finset T} (ht : IsIndexedMthPartition m t) :
    ∑ j : Fin r, (t j).card = m * Fintype.card T := by
  calc
    ∑ j : Fin r, (t j).card
        = ∑ j : Fin r, ∑ a : T, if a ∈ t j then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext a
          simp
    _ = ∑ a : T, ∑ j : Fin r, if a ∈ t j then 1 else 0 := Finset.sum_comm
    _ = ∑ a : T, (Finset.univ.filter (fun j : Fin r ↦ a ∈ t j)).card := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ _ : T, m := Finset.sum_congr rfl fun a _ ↦ ht.card_filter_mem_eq a
    _ = m * Fintype.card T := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Weighted double-counting identity for an indexed $m$-th partition: the sum of block weights
equals $m$ times the total weight. -/
theorem IsIndexedMthPartition.sum_weight_eq {T : Type*} [Fintype T] [DecidableEq T] {r m : ℕ}
    {t : Fin r → Finset T} (ht : IsIndexedMthPartition m t) (w : T → ℝ) :
    ∑ j : Fin r, ∑ a ∈ t j, w a = (m : ℝ) * ∑ a : T, w a := by
  calc
    ∑ j : Fin r, ∑ a ∈ t j, w a
        = ∑ j : Fin r, ∑ a : T, if a ∈ t j then w a else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext a
          simp
    _ = ∑ a : T, ∑ j : Fin r, if a ∈ t j then w a else 0 := Finset.sum_comm
    _ = ∑ a : T, ((Finset.univ.filter (fun j : Fin r ↦ a ∈ t j)).card : ℝ) * w a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a : T, (m : ℝ) * w a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [ht.card_filter_mem_eq a]
    _ = (m : ℝ) * ∑ a : T, w a := (Finset.mul_sum ..).symm

/-- Every injective eigenvector allocation `c : Fin k → Fin m → Fin d` with `0 < m` induces an
indexed $m$-th partition on the nonempty fibers `{i : Fin k | ∃ j : Fin m, c i j = l}` indexed by
the active eigenvector directions. -/
theorem isIndexedMthPartition_of_injective_allocation {d k m : ℕ} (hm : 0 < m)
    {c : Fin k → Fin m → Fin d} (hc : ∀ i, Function.Injective (c i)) :
    ∃ (r : ℕ) (t : Fin r → Finset (Fin k)),
      r ≤ d ∧ IsIndexedMthPartition m t ∧
      ∃ e : Fin r ↪ Fin d,
        (∀ q : Fin r, t q = Finset.univ.filter (fun i : Fin k ↦ ∃ j : Fin m, c i j = e q)) ∧
        (∀ l : Fin d, (∃ i j, c i j = l) ↔ ∃ q : Fin r, e q = l) := by
  let fiber : Fin d → Finset (Fin k) :=
    fun l ↦ Finset.univ.filter (fun i : Fin k ↦ ∃ j : Fin m, c i j = l)
  let active : Finset (Fin d) := Finset.univ.filter (fun l : Fin d ↦ (fiber l).Nonempty)
  let r : ℕ := active.card
  have hrd : r ≤ d := by
    calc r = active.card := rfl
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := Finset.card_fin d
  let eqv : Fin r ≃ active := active.equivFin.symm
  let e : Fin r ↪ Fin d :=
    ⟨fun q ↦ (eqv q).1, fun q₁ q₂ h ↦ eqv.injective (Subtype.ext h)⟩
  have he : ∀ q, e q = (eqv q).1 := fun _ ↦ rfl
  let t : Fin r → Finset (Fin k) := fun q ↦ fiber (e q)
  have he_mem : ∀ l : Fin d, l ∈ active ↔ ∃ i j, c i j = l := by
    intro l
    simp only [active, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty]
  have he_iff : ∀ l : Fin d, (∃ i j, c i j = l) ↔ ∃ q : Fin r, e q = l := by
    intro l
    rw [← he_mem l]
    constructor
    · intro hl
      exact ⟨eqv.symm ⟨l, hl⟩, by simp [he]⟩
    · rintro ⟨q, rfl⟩
      exact (eqv q).2
  have ht_part : IsIndexedMthPartition m t := by
    refine ⟨?_, ?_, ?_⟩
    · intro q
      exact (Finset.mem_filter.mp (eqv q).2).2
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      have hl_mem : c a ⟨0, hm⟩ ∈ active := (he_mem _).mpr ⟨a, ⟨0, hm⟩, rfl⟩
      refine ⟨eqv.symm ⟨c a ⟨0, hm⟩, hl_mem⟩, ?_⟩
      simp only [t, fiber, he, Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨0, hm⟩, rfl⟩
    · intro a
      have hbij :
          (Finset.univ : Finset (Fin m)).card =
            (Finset.univ.filter (fun q : Fin r ↦ a ∈ t q)).card := by
        refine Finset.card_bij
          (fun j _ ↦ eqv.symm ⟨c a j, (he_mem _).mpr ⟨a, j, rfl⟩⟩) ?_ ?_ ?_
        · intro j _
          simp only [t, fiber, he, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply]
          exact ⟨j, rfl⟩
        · intro j₁ _ j₂ _ h
          have hsub := congr_arg Subtype.val (eqv.symm.injective h)
          exact hc a hsub
        · intro q hq
          have ha_mem : a ∈ fiber (e q) := (Finset.mem_filter.mp hq).2
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha_mem).2
          refine ⟨j, Finset.mem_univ j, ?_⟩
          apply eqv.injective
          apply Subtype.ext
          simpa [he] using hj
      rw [← hbij, Finset.card_fin]
  exact ⟨r, t, hrd, ht_part, e, fun _ ↦ rfl, he_iff⟩

/-- Every indexed $m$-th partition with $r \le d$ blocks is realized by an injective eigenvector
allocation matching the identity-permutation partition objective. -/
theorem exists_injective_allocation_of_isIndexedMthPartition {d k m r : ℕ} (hrd : r ≤ d)
    (lam : Fin d → ℝ) (n₀ : ℝ) (n : Fin k → ℝ)
    {t : Fin r → Finset (Fin k)} (ht : IsIndexedMthPartition m t) :
    ∃ c : Fin k → Fin m → Fin d,
      (∀ i, Function.Injective (c i)) ∧
      discreteVectorEPR lam n₀ n c =
        partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d)) := by
  let S : Fin k → Finset (Fin r) := fun i ↦ Finset.univ.filter (fun q : Fin r ↦ i ∈ t q)
  let f : ∀ i : Fin k, Fin m ≃ S i :=
    fun i ↦ ((S i).equivFin.trans (finCongr (ht.card_filter_mem_eq i))).symm
  let c : Fin k → Fin m → Fin d := fun i j ↦ Fin.castLE hrd (f i j).1
  have hc_inj : ∀ i, Function.Injective (c i) := fun i j₁ j₂ h ↦
    (f i).injective (Subtype.ext (Fin.castLE_injective hrd h))
  refine ⟨c, hc_inj, ?_⟩
  rw [discreteVectorEPR_def, partitionPermObjective_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Equiv.refl_apply]
  congr 2
  by_cases hl : l.val < r
  · rw [paddedBlockWeights_of_lt n t hl]
    let q : Fin r := ⟨l.val, hl⟩
    have hinner : ∀ i : Fin k,
        (∑ _ ∈ Finset.univ.filter (fun j : Fin m ↦ c i j = l), n i) =
          if i ∈ t q then n i else 0 := by
      intro i
      by_cases hi : i ∈ t q
      · have hqS : q ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hi⟩
        let j₀ : Fin m := (f i).symm ⟨q, hqS⟩
        have hfilt : Finset.univ.filter (fun j : Fin m ↦ c i j = l) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have hq_eq : (f i j).1 = q := Fin.ext (by simpa [c, q] using congr_arg Fin.val h)
            have hsub : f i j = ⟨q, hqS⟩ := Subtype.ext hq_eq
            calc j = (f i).symm (f i j) := ((f i).symm_apply_apply j).symm
              _ = j₀ := by rw [hsub]
          · rintro rfl
            apply Fin.ext
            simp [c, j₀, q]
        rw [hfilt, Finset.sum_singleton]
        simp only [hi, ↓reduceIte]
      · have hfilt : Finset.univ.filter (fun j : Fin m ↦ c i j = l) = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun j _ h ↦ ?_
          have hq_eq : (f i j).1 = q := Fin.ext (by simpa [c, q] using congr_arg Fin.val h)
          have hmem : i ∈ t (f i j).1 := (Finset.mem_filter.mp (f i j).2).2
          rw [hq_eq] at hmem
          exact hi hmem
        rw [hfilt, Finset.sum_empty]
        simp only [hi, ↓reduceIte]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [q]
  · rw [paddedBlockWeights_of_ge n t (not_lt.mp hl)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ c i j = l) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun j _ h ↦ ?_
      have hval : (f i j).1.val = l.val := by simpa [c] using congr_arg Fin.val h
      exact hl (hval ▸ (f i j).1.isLt)
    rw [hfilt, Finset.sum_empty]

private theorem exists_perm_extending_embedding {d r : ℕ} (hrd : r ≤ d) (e : Fin r ↪ Fin d) :
    ∃ σ : Equiv.Perm (Fin d), ∀ q : Fin r, σ (Fin.castLE hrd q) = e q := by
  let S₁ : Finset (Fin d) := Finset.univ.image (Fin.castLE hrd)
  let S₂ : Finset (Fin d) := Finset.univ.image e
  have hcard₁ : S₁.card = r := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrd), Finset.card_fin]
  have hcard₂ : S₂.card = r := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hcomp_card : Fintype.card {l : Fin d // l ∉ S₁} = Fintype.card {l : Fin d // l ∉ S₂} := by
    have h1 : Fintype.card {l : Fin d // l ∉ S₁} = (Finset.univ \ S₁).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext l
      simp
    have h2 : Fintype.card {l : Fin d // l ∉ S₂} = (Finset.univ \ S₂).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext l
      simp
    rw [h1, h2, Finset.card_sdiff, Finset.card_sdiff]
    simp [hcard₁, hcard₂]
  let eComp : {l : Fin d // l ∉ S₁} ≃ {l : Fin d // l ∉ S₂} :=
    Fintype.equivOfCardEq hcomp_card
  have hmemS₁ : ∀ l : Fin d, l ∈ S₁ ↔ l.val < r := by
    intro l
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      exact q.isLt
    · intro hlt
      exact ⟨⟨l.val, hlt⟩, Fin.ext rfl⟩
  let f : Fin d → Fin d := fun l ↦
    if h : l.val < r then e ⟨l.val, h⟩
    else (eComp ⟨l, fun hmem ↦ h ((hmemS₁ l).mp hmem)⟩).1
  have hf_inj : Function.Injective f := by
    intro l₁ l₂ hEq
    dsimp only [f] at hEq
    by_cases h₁ : l₁.val < r <;> by_cases h₂ : l₂.val < r
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      exact Fin.ext (Fin.mk.inj (e.injective hEq))
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      exfalso
      have hmem : e ⟨l₁.val, h₁⟩ ∈ S₂ :=
        Finset.mem_image.mpr ⟨⟨l₁.val, h₁⟩, Finset.mem_univ _, rfl⟩
      rw [hEq] at hmem
      exact (eComp ⟨l₂, fun hm ↦ h₂ ((hmemS₁ l₂).mp hm)⟩).2 hmem
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      exfalso
      have hmem : e ⟨l₂.val, h₂⟩ ∈ S₂ :=
        Finset.mem_image.mpr ⟨⟨l₂.val, h₂⟩, Finset.mem_univ _, rfl⟩
      rw [← hEq] at hmem
      exact (eComp ⟨l₁, fun hm ↦ h₁ ((hmemS₁ l₁).mp hm)⟩).2 hmem
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have hsub := eComp.injective (Subtype.ext hEq)
      exact congr_arg Subtype.val hsub
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun q ↦ ?_⟩
  simp only [Equiv.ofBijective_apply, f, Fin.val_castLE, q.isLt, ↓reduceDIte, Fin.eta]

/-- Full global optimality of the $m$-th partition search over all injective eigenvector
allocations: for antitone eigenvalues $\lambda$, $n_0 > 0$, $n_i \ge 0$, and $m > 0$, every
injective eigenvector allocation `c` has discrete EPR at least the sorted identity-permutation
objective of its induced antitone-sorted indexed $m$-th partition. -/
theorem exists_antitone_isIndexedMthPartition_le_discreteVectorEPR {d k m : ℕ}
    {lam : Fin d → ℝ} (hlam : Antitone lam) {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (hm : 0 < m)
    {c : Fin k → Fin m → Fin d} (hc : ∀ i, Function.Injective (c i)) :
    ∃ (r : ℕ) (t : Fin r → Finset (Fin k)),
      r ≤ d ∧ IsIndexedMthPartition m t ∧
      Antitone (fun q : Fin r ↦ ∑ i ∈ t q, n i) ∧
      partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d)) ≤
        discreteVectorEPR lam n₀ n c := by
  obtain ⟨r, t₀, hrd, ht₀, e, ht₀_eq, he_iff⟩ :=
    isIndexedMthPartition_of_injective_allocation hm hc
  let w₀ : Fin r → ℝ := fun q ↦ ∑ i ∈ t₀ q, n i
  let τ : Equiv.Perm (Fin r) := Tuple.sort (fun q : Fin r ↦ -(w₀ q))
  have hτ_anti : Antitone (fun q : Fin r ↦ w₀ (τ q)) := by
    intro q₁ q₂ hq
    have hmono := Tuple.monotone_sort (fun q : Fin r ↦ -(w₀ q)) hq
    dsimp only [Function.comp_apply] at hmono
    linarith
  let t : Fin r → Finset (Fin k) := fun q ↦ t₀ (τ q)
  have ht_part : IsIndexedMthPartition m t := by
    refine ⟨fun q ↦ ht₀.nonempty (τ q), ?_, ?_⟩
    · ext a
      rw [← ht₀.biUnion_eq_univ]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, t]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨τ q, hq⟩, fun ⟨q, hq⟩ ↦ ⟨τ.symm q, by simpa using hq⟩⟩
    · intro a
      have hcard :
          (Finset.univ.filter (fun q : Fin r ↦ a ∈ t q)).card =
            (Finset.univ.filter (fun q : Fin r ↦ a ∈ t₀ q)).card := by
        refine Finset.card_bij (fun q _ ↦ τ q) ?_ ?_ ?_
        · intro q hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
        · intro q₁ _ q₂ _ h
          exact τ.injective h
        · intro q hq
          refine ⟨τ.symm q, ?_, τ.apply_symm_apply q⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [t] using (Finset.mem_filter.mp hq).2⟩
      rw [hcard, ht₀.card_filter_mem_eq a]
  let e' : Fin r ↪ Fin d := τ.toEmbedding.trans e
  obtain ⟨σ, hσ⟩ := exists_perm_extending_embedding hrd e'
  have hweight_eq : ∀ j : Fin d,
      (∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun b : Fin m ↦ c i b = σ j), n i) =
        paddedBlockWeights n t j := by
    intro j
    by_cases hj : j.val < r
    · rw [paddedBlockWeights_of_lt n t hj]
      let q : Fin r := ⟨j.val, hj⟩
      have hσj : σ j = e (τ q) := by
        simpa [e', q] using hσ q
      have hinner : ∀ i : Fin k,
          (∑ _ ∈ Finset.univ.filter (fun b : Fin m ↦ c i b = σ j), n i) =
            if i ∈ t q then n i else 0 := by
        intro i
        by_cases hi : i ∈ t q
        · have hi₀ : i ∈ t₀ (τ q) := hi
          rw [ht₀_eq (τ q)] at hi₀
          obtain ⟨b₀, hb₀⟩ := (Finset.mem_filter.mp hi₀).2
          have hfilt : Finset.univ.filter (fun b : Fin m ↦ c i b = σ j) = {b₀} := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hσj]
            exact ⟨fun h ↦ hc i (h.trans hb₀.symm), fun h ↦ h ▸ hb₀⟩
          rw [hfilt, Finset.sum_singleton]
          simp only [hi, ↓reduceIte]
        · have hfilt : Finset.univ.filter (fun b : Fin m ↦ c i b = σ j) = ∅ := by
            refine Finset.filter_eq_empty_iff.mpr fun b _ hb ↦ hi ?_
            change i ∈ t₀ (τ q)
            rw [ht₀_eq (τ q)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, by rwa [← hσj]⟩
          rw [hfilt, Finset.sum_empty]
          simp only [hi, ↓reduceIte]
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp [q]
    · rw [paddedBlockWeights_of_ge n t (not_lt.mp hj)]
      have hno : ¬ ∃ q : Fin r, e q = σ j := by
        rintro ⟨q, hq⟩
        have hq' : σ (Fin.castLE hrd (τ.symm q)) = σ j := by
          rw [hσ (τ.symm q)]
          simpa [e'] using hq
        have hj_eq := σ.injective hq'
        have hval : (τ.symm q).val = j.val := by simpa using congr_arg Fin.val hj_eq
        exact hj (hval ▸ (τ.symm q).isLt)
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfilt : Finset.univ.filter (fun b : Fin m ↦ c i b = σ j) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun b _ hb ↦ ?_
        exact hno ((he_iff (σ j)).mp ⟨i, b, hb⟩)
      rw [hfilt, Finset.sum_empty]
  have hdisc_eq :
      discreteVectorEPR lam n₀ n c =
        partitionPermObjective lam n₀ (paddedBlockWeights n t) σ := by
    rw [discreteVectorEPR_def, partitionPermObjective_def]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hweight_eq j]
  have hpadded_anti : Antitone (paddedBlockWeights n t : Fin d → ℝ) := by
    intro j₁ j₂ hj₁₂
    by_cases h₂ : j₂.val < r
    · have h₁ : j₁.val < r := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj₁₂) h₂
      rw [paddedBlockWeights_of_lt n t h₁, paddedBlockWeights_of_lt n t h₂]
      exact hτ_anti (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hj₁₂))
    · rw [paddedBlockWeights_of_ge n t (not_lt.mp h₂)]
      by_cases h₁ : j₁.val < r
      · rw [paddedBlockWeights_of_lt n t h₁]
        exact Finset.sum_nonneg fun i _ ↦ hn i
      · rw [paddedBlockWeights_of_ge n t (not_lt.mp h₁)]
  have hpadded_nn : ∀ j : Fin d, 0 ≤ paddedBlockWeights n t j := by
    intro j
    rw [paddedBlockWeights_def]
    split_ifs
    · exact Finset.sum_nonneg fun i _ ↦ hn i
    · exact le_rfl
  have hrearr :
      partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d)) ≤
        partitionPermObjective lam n₀ (paddedBlockWeights n t) σ := by
    simp only [partitionPermObjective_def, Equiv.refl_apply, div_eq_mul_inv]
    have hinv_mono : Monotone (fun j : Fin d ↦ (n₀ + paddedBlockWeights n t j)⁻¹) := by
      intro j₁ j₂ hj₁₂
      have hpos₂ : 0 < n₀ + paddedBlockWeights n t j₂ :=
        add_pos_of_pos_of_nonneg hn₀ (hpadded_nn j₂)
      exact inv_anti₀ hpos₂ (add_le_add_right (hpadded_anti hj₁₂) n₀)
    exact (hlam.antivary hinv_mono).sum_mul_le_sum_comp_perm_mul
  exact ⟨r, t, hrd, ht_part, hτ_anti, hdisc_eq ▸ hrearr⟩

/-- **Algorithm 2 (`\label{alg:2}`) global discrete optimality**: for $0 < m \le d$, antitone
eigenvalues $\lambda_0 \ge \dots \ge \lambda_{d-1}$, $n_0 > 0$, and $n_i \ge 0$, there exist an
indexed $m$-th partition $t^\star : \mathrm{Fin}\, r^\star \to \mathrm{Finset}\,(\mathrm{Fin}\, k)$
with $r^\star \le d$ blocks sorted by nonincreasing block weight and an injective eigenvector
allocation $c^\star : \mathrm{Fin}\, k \to \mathrm{Fin}\, m \to \mathrm{Fin}\, d$ realizing
`paddedBlockWeights n tStar` such that $c^\star$ minimizes `discreteVectorEPR lam n₀ n` over all
injective eigenvector allocations and $t^\star$ minimizes the identity-permutation partition
objective over all indexed $m$-th partitions with $r \le d$ blocks. -/
theorem algorithm2_global_optimality {d k m : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    {lam : Fin d → ℝ} (hlam : Antitone lam) {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) :
    ∃ (rStar : ℕ) (tStar : Fin rStar → Finset (Fin k)) (cStar : Fin k → Fin m → Fin d),
      rStar ≤ d ∧
      IsIndexedMthPartition m tStar ∧
      Antitone (fun q : Fin rStar ↦ ∑ i ∈ tStar q, n i) ∧
      (∀ i, Function.Injective (cStar i)) ∧
      discreteVectorEPR lam n₀ n cStar =
        partitionPermObjective lam n₀ (paddedBlockWeights n tStar) (Equiv.refl (Fin d)) ∧
      (∀ c : Fin k → Fin m → Fin d, (∀ i, Function.Injective (c i)) →
        discreteVectorEPR lam n₀ n cStar ≤ discreteVectorEPR lam n₀ n c) ∧
      (∀ {r : ℕ} (t : Fin r → Finset (Fin k)), r ≤ d → IsIndexedMthPartition m t →
        partitionPermObjective lam n₀ (paddedBlockWeights n tStar) (Equiv.refl (Fin d)) ≤
          partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d))) := by
  classical
  let injAllocs : Finset (Fin k → Fin m → Fin d) :=
    Finset.univ.filter (fun c : Fin k → Fin m → Fin d ↦ ∀ i, Function.Injective (c i))
  have hinj_ne : injAllocs.Nonempty := by
    refine ⟨fun _ ↦ Fin.castLE hmd, ?_⟩
    simp only [injAllocs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ ↦ Fin.castLE_injective hmd
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    Finset.exists_min_image injAllocs (fun c ↦ discreteVectorEPR lam n₀ n c) hinj_ne
  have hc₀_inj : ∀ i, Function.Injective (c₀ i) := (Finset.mem_filter.mp hc₀_mem).2
  obtain ⟨rStar, tStar, hrStar, htStar, htStar_anti, hle_c₀⟩ :=
    exists_antitone_isIndexedMthPartition_le_discreteVectorEPR hlam hn₀ hn hm hc₀_inj
  obtain ⟨cStar, hcStar_inj, hcStar_eq⟩ :=
    exists_injective_allocation_of_isIndexedMthPartition hrStar lam n₀ n htStar
  refine ⟨rStar, tStar, cStar, hrStar, htStar, htStar_anti, hcStar_inj, hcStar_eq, ?_, ?_⟩
  · intro c hc
    have hc_mem : c ∈ injAllocs := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    exact hcStar_eq.trans_le (hle_c₀.trans (hc₀_min c hc_mem))
  · intro r t hrd ht
    obtain ⟨c, hc_inj, hc_eq⟩ :=
      exists_injective_allocation_of_isIndexedMthPartition hrd lam n₀ n ht
    have hc_mem : c ∈ injAllocs := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_inj⟩
    exact hle_c₀.trans ((hc₀_min c hc_mem).trans_eq hc_eq)

end MthPartitionAndAlgorithm2

end Papers.arxiv_2205_06515
