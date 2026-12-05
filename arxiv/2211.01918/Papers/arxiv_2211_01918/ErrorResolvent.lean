module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2211_01918.HamiltonianSystem

import Mathlib.Analysis.PSeries
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Error Resolvent Operator `Res(Â) = (Â - λ I)⁻¹` and Block Kernels

This module constructs the finite-dimensional Sherman–Morrison–Woodbury resolvent matrix `M(λ)`
and the explicit bounded resolvent `Res(Â) = (Â - λ I)⁻¹` of the observer error operator `Â` in
Zuyev and Kalosha (`arXiv:2211.01918`, Section IV) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_01918.resolventMatrixM`,
  `Papers.arxiv_2211_01918.isUnit_resolventMatrixM`,
  `Papers.arxiv_2211_01918.exists_norm_resolventMatrixM_inv_le`: resolvent matrix `M(λ)`,
  unconditional invertibility for `λ > 0` and `γ_s ≥ 0`, and small-`λ` inverse bound.
* `Papers.arxiv_2211_01918.errorResolventOp`,
  `Papers.arxiv_2211_01918.errorOperator_sub_smul_errorResolventOp`,
  `Papers.arxiv_2211_01918.errorResolventOp_errorOperator_sub_smul`: explicit bounded resolvent
  operator `(Â - λ I)⁻¹ : StateSpace →L[ℝ] StateSpace` and left/right inverse identities.
* `Papers.arxiv_2211_01918.resolventBlockR1`, `Papers.arxiv_2211_01918.resolventBlockR2`,
  `Papers.arxiv_2211_01918.resolventBlockR3`, `Papers.arxiv_2211_01918.resolventBlockR4`,
  `Papers.arxiv_2211_01918.stateXi_errorResolventOp_eq_tsum_blocks`,
  `Papers.arxiv_2211_01918.stateEta_errorResolventOp_eq_tsum_blocks`: matrix-kernel blocks
  and coordinate expansions of `Res(Â) ē`.
* `Papers.arxiv_2211_01918.printedResolventBlockR2_ne_resolventBlockR2_witness`: erratum
  witness showing the printed denominator `λ² + ω_j²` in `R²_{ji}` differs from the true kernel.

## Source correspondence

* `root.tex`, Section IV (`\label{sec_compact}`, lines 292–353):
  `\label{erres}`, and the four resolvent kernel blocks `R¹`–`R⁴`.

## Formalization Notes

* Section IV, `R^2_{ji}` display formula (line 347): the inner denominator prints
  `\lambda^2 + \omega_j^2` instead of `\lambda^2 + \omega_i^2`, formalized via
  `printedResolventBlockR2` and `printedResolventBlockR2_ne_resolventBlockR2_witness`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix.Norms.L2Operator NNReal ENNReal InnerProductSpace RealInnerProductSpace Ring

namespace Papers.arxiv_2211_01918

/-! ### 1. Resolvent Matrix `M(λ)` and Invertibility -/

section ResolventMatrixSection

variable {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)

private theorem summable_c_mul_div_freq (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    {lam : ℝ} (hlam : 0 < lam) (s p : Fin r) :
    Summable (fun i : ℕ ↦ (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) := by
  have hmul : Summable (fun i : ℕ ↦ |c s i * c p i|) :=
    (summable_mul_seqL2 (rowVec c hc s) (rowVec c hc p)).norm.congr fun i ↦ by
      simp [Real.norm_eq_abs]
  have hbound : Summable (fun i : ℕ ↦ (1 / lam ^ 2) * |c s i * c p i|) :=
    hmul.mul_left (1 / lam ^ 2)
  refine Summable.of_norm_bounded hbound fun i ↦ ?_
  have hden : lam ^ 2 ≤ lam ^ 2 + (ω i) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hlam2 hden), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa [one_div] using inv_anti₀ hlam2 hden) (abs_nonneg _)

/-- The `r × r` Sherman–Morrison–Woodbury resolvent matrix `M(λ)` with entries
`M_{sp}(λ) = λ γ_p ∑' i, (c_{si} c_{pi}) / (λ² + ω_i²) + δ_{sp}`. -/
def resolventMatrixM (lam : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun s p ↦
    lam * γ p * (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) + (if s = p then 1 else 0)

theorem resolventMatrixM_def (lam : ℝ) :
    resolventMatrixM ω c γ lam = fun s p ↦
      lam * γ p * (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) +
        (if s = p then 1 else 0) := rfl

@[simp, grind =] theorem resolventMatrixM_apply (lam : ℝ) (s p : Fin r) :
    resolventMatrixM ω c γ lam s p =
      lam * γ p * (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) +
        (if s = p then 1 else 0) := rfl

private theorem mulVec_resolventMatrixM_injective
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (resolventMatrixM ω c γ lam).mulVec := by
  intro v₁ v₂ h12
  have hv_eq : (resolventMatrixM ω c γ lam).mulVec (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, h12, sub_self]
  suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
  generalize hdiff : v₁ - v₂ = v at hv_eq ⊢
  let w : Fin r → ℝ := fun s ↦ γ s * v s
  have hsum_w : ∀ s : Fin r, v s + lam * ∑ p : Fin r,
      (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) * w p = 0 := fun s ↦ by
    have hvs := congr_fun hv_eq s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, resolventMatrixM_apply] at hvs
    have hsplit : (∑ p : Fin r, (lam * γ p *
          (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) +
          (if s = p then (1 : ℝ) else 0)) * v p) =
        v s + lam * ∑ p : Fin r,
          (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) * w p := by
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [w]
      ring
    linarith
  have hgram : (∑ s : Fin r, γ s * (v s) ^ 2) +
      lam * ∑' i : ℕ, (∑ s : Fin r, c s i * w s) ^ 2 / (lam ^ 2 + (ω i) ^ 2) = 0 := by
    have h0 : ∑ s : Fin r, w s * (v s + lam * ∑ p : Fin r,
        (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) * w p) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hsum_w s, mul_zero]
    have h1 : ∑ s : Fin r, w s * v s = ∑ s : Fin r, γ s * (v s) ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ by dsimp only [w]; ring
    have hterm (s p : Fin r) : Summable (fun i : ℕ ↦
        (c s i * w s) * (c p i * w p) / (lam ^ 2 + (ω i) ^ 2)) := by
      simpa only [show ∀ i : ℕ, (c s i * w s) * (c p i * w p) / (lam ^ 2 + (ω i) ^ 2) =
          (w s * w p) * ((c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) by intro i; ring] using
        (summable_c_mul_div_freq ω c hc hlam s p).mul_left (w s * w p)
    have h2 : (∑ s : Fin r, w s * (lam * ∑ p : Fin r,
          (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) * w p)) =
        lam * ∑' i : ℕ, (∑ s : Fin r, c s i * w s) ^ 2 / (lam ^ 2 + (ω i) ^ 2) := by
      calc (∑ s : Fin r, w s * (lam * ∑ p : Fin r,
            (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) * w p))
          = lam * ∑ s : Fin r, ∑ p : Fin r,
              ∑' i : ℕ, (c s i * w s) * (c p i * w p) / (lam ^ 2 + (ω i) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hmul_p : w s * (lam * ((∑' i : ℕ, c s i * c p i / (lam ^ 2 + (ω i) ^ 2)) * w p)) =
                (lam * w s * w p) * (∑' i : ℕ, c s i * c p i / (lam ^ 2 + (ω i) ^ 2)) := by ring
            rw [hmul_p, ← tsum_mul_left, ← tsum_mul_left]
            exact tsum_congr fun i ↦ by ring
        _ = lam * ∑ s : Fin r, ∑' i : ℕ, ∑ p : Fin r,
              (c s i * w s) * (c p i * w p) / (lam ^ 2 + (ω i) ^ 2) := by
            congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
            exact (Summable.tsum_finsetSum fun p _ ↦ hterm s p).symm
        _ = lam * ∑' i : ℕ, ∑ s : Fin r, ∑ p : Fin r,
              (c s i * w s) * (c p i * w p) / (lam ^ 2 + (ω i) ^ 2) := by
            congr 1
            refine (Summable.tsum_finsetSum fun s _ ↦ ?_).symm
            exact summable_sum fun p _ ↦ hterm s p
        _ = lam * ∑' i : ℕ, (∑ s : Fin r, c s i * w s) ^ 2 / (lam ^ 2 + (ω i) ^ 2) := by
            congr 1; refine tsum_congr fun i ↦ ?_
            simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    simp_rw [mul_add, Finset.sum_add_distrib, h1, h2] at h0
    exact h0
  have hfirst : ∑ s : Fin r, γ s * (v s) ^ 2 = 0 := by
    have hA : 0 ≤ ∑ s : Fin r, γ s * (v s) ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hγ s) (sq_nonneg _)
    have hB : 0 ≤ lam * ∑' i : ℕ, (∑ s : Fin r, c s i * w s) ^ 2 / (lam ^ 2 + (ω i) ^ 2) :=
      mul_nonneg hlam.le (tsum_nonneg fun _ ↦ by positivity)
    linarith
  have hw0 : ∀ p : Fin r, w p = 0 := fun p ↦ by
    have hp : γ p * (v p) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_nonneg (hγ s) (sq_nonneg _)).mp
        hfirst p (Finset.mem_univ p)
    dsimp only [w]
    rcases mul_eq_zero.mp hp with hgp | hvp
    · rw [hgp, zero_mul]
    · rw [sq_eq_zero_iff.mp hvp, mul_zero]
  ext s
  have hs := hsum_w s
  simp only [hw0, mul_zero, Finset.sum_const_zero, add_zero] at hs
  exact hs

/-- Unconditional invertibility of `resolventMatrixM ω c γ lam` for all `λ > 0` and
nonnegative gains `γ_s ≥ 0`. -/
theorem isUnit_resolventMatrixM (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (resolventMatrixM ω c γ lam) :=
  Matrix.mulVec_injective_iff_isUnit.mp (mulVec_resolventMatrixM_injective ω c γ hc hγ hlam)

private theorem norm_toEuclideanCLM_le_sqrt_sum_sq (A : Matrix (Fin r) (Fin r) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) A‖ ≤
      Real.sqrt (∑ s : Fin r, ∑ p : Fin r, (A s p) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hx_norm : ‖x‖ ^ 2 = ∑ p : Fin r, (x p) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [Real.norm_eq_abs]
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) A x‖ ^ 2 ≤
      (∑ s : Fin r, ∑ p : Fin r, (A s p) ^ 2) * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    calc ∑ s : Fin r, (∑ p : Fin r, A s p * x p) ^ 2
        ≤ ∑ s : Fin r, (∑ p : Fin r, (A s p) ^ 2) * (∑ p : Fin r, (x p) ^ 2) :=
          Finset.sum_le_sum fun s _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ A s p) (fun p ↦ x p)
      _ = (∑ s : Fin r, ∑ p : Fin r, (A s p) ^ 2) * ‖x‖ ^ 2 := by
          rw [← Finset.sum_mul, hx_norm]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  have hnn : 0 ≤ ∑ s : Fin r, ∑ p : Fin r, (A s p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg x)]

/-- Small-`λ` perturbation bound for `M(λ)⁻¹` under square-summable `c` and uniform positive
frequency lower bound `0 < δ ≤ |ω_i|`. -/
theorem exists_norm_resolventMatrixM_inv_le
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    {δ : ℝ} (hδ : 0 < δ) (hω_ge : ∀ i : ℕ, δ ≤ |ω i|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam ∈ Set.Ioo 0 Λ,
      IsUnit (resolventMatrixM ω c γ lam) ∧
        ‖(Matrix.toEuclideanLin (resolventMatrixM ω c γ lam)⁻¹).toContinuousLinearMap‖ ≤
          1 + C * lam := by
  let K0 : ℝ := Real.sqrt (∑ s : Fin r, ∑ p : Fin r,
    (|γ p| * ‖rowVec c hc s‖ * ‖rowVec c hc p‖ / δ ^ 2) ^ 2)
  have hK0_nn : 0 ≤ K0 := Real.sqrt_nonneg _
  have hdiff (lam : ℝ) (hlam : 0 < lam) :
      ‖Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (resolventMatrixM ω c γ lam - 1)‖ ≤
        K0 * lam := by
    have hsub (s p : Fin r) : (resolventMatrixM ω c γ lam - 1) s p =
        lam * γ p * (∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)) := by
      simp only [Matrix.sub_apply, Matrix.one_apply, resolventMatrixM_apply]; ring
    have hentry (s p : Fin r) : |(resolventMatrixM ω c γ lam - 1) s p| ≤
        (|γ p| * ‖rowVec c hc s‖ * ‖rowVec c hc p‖ / δ ^ 2) * lam := by
      rw [hsub, abs_mul, abs_mul, abs_of_pos hlam]
      have hsumm := summable_c_mul_div_freq ω c hc hlam s p
      have habs : Summable (fun i : ℕ ↦ |(c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)|) :=
        hsumm.norm.congr fun i ↦ by rw [Real.norm_eq_abs]
      have hcs_sum : Summable (fun i : ℕ ↦ (1 / δ ^ 2) * |c s i * c p i|) :=
        ((summable_mul_seqL2 (rowVec c hc s) (rowVec c hc p)).norm.congr
          fun i ↦ by simp [Real.norm_eq_abs]).mul_left (1 / δ ^ 2)
      have hterm (i : ℕ) : |(c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)| ≤
          (1 / δ ^ 2) * |c s i * c p i| := by
        have hδ2 : δ ^ 2 ≤ (ω i) ^ 2 := by
          rw [← sq_abs (ω i)]; exact pow_le_pow_left₀ hδ.le (hω_ge i) 2
        have hden : δ ^ 2 ≤ lam ^ 2 + (ω i) ^ 2 := le_add_of_nonneg_of_le (sq_nonneg _) hδ2
        have hden_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
        rw [abs_div, abs_of_pos (lt_of_lt_of_le hden_pos hden), div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa [one_div] using inv_anti₀ hden_pos hden) (abs_nonneg _)
      have h1 : |∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)| ≤
          (1 / δ ^ 2) * (‖rowVec c hc s‖ * ‖rowVec c hc p‖) := by
        have h0 : |∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)| ≤
            ∑' i : ℕ, |(c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)| :=
          norm_tsum_le_tsum_norm hsumm.norm
        have h2 : ∑' i : ℕ, |(c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)| ≤
            (1 / δ ^ 2) * ∑' i : ℕ, |c s i * c p i| := by
          rw [← tsum_mul_left]
          exact habs.tsum_le_tsum hterm hcs_sum
        have h3 : ∑' i : ℕ, |c s i * c p i| ≤ ‖rowVec c hc s‖ * ‖rowVec c hc p‖ := by
          have hlp := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
            (by simpa using Real.HolderConjugate.two_two)
            (lp.toNorm (rowVec c hc s)) (lp.toNorm (rowVec c hc p))
          simpa [lp.norm_toNorm, Real.norm_eq_abs, abs_mul] using hlp
        exact h0.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      calc lam * |γ p| * |∑' i : ℕ, (c s i * c p i) / (lam ^ 2 + (ω i) ^ 2)|
          ≤ lam * |γ p| * ((1 / δ ^ 2) * (‖rowVec c hc s‖ * ‖rowVec c hc p‖)) := by gcongr
        _ = (|γ p| * ‖rowVec c hc s‖ * ‖rowVec c hc p‖ / δ ^ 2) * lam := by ring
    have hsum_sq : ∑ s : Fin r, ∑ p : Fin r, ((resolventMatrixM ω c γ lam - 1) s p) ^ 2 ≤
        (∑ s : Fin r, ∑ p : Fin r,
          (|γ p| * ‖rowVec c hc s‖ * ‖rowVec c hc p‖ / δ ^ 2) ^ 2) * lam ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry s p) 2
    calc ‖Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (resolventMatrixM ω c γ lam - 1)‖
        ≤ Real.sqrt (∑ s : Fin r, ∑ p : Fin r, ((resolventMatrixM ω c γ lam - 1) s p) ^ 2) :=
          norm_toEuclideanCLM_le_sqrt_sum_sq _
      _ ≤ Real.sqrt ((∑ s : Fin r, ∑ p : Fin r,
            (|γ p| * ‖rowVec c hc s‖ * ‖rowVec c hc p‖ / δ ^ 2) ^ 2) * lam ^ 2) :=
          Real.sqrt_le_sqrt hsum_sq
      _ = K0 * lam := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sqrt_sq hlam.le]
  let Λ : ℝ := 1 / (2 * (K0 + 1))
  have hΛ : 0 < Λ := by positivity
  refine ⟨2 * K0, by positivity, Λ, hΛ, fun lam hlam ↦ ?_⟩
  rcases hlam with ⟨hlam_pos, hlam_lt⟩
  let E := Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (1 - resolventMatrixM ω c γ lam)
  have hE_norm : ‖E‖ ≤ K0 * lam := by
    have hneg : E = -Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)
        (resolventMatrixM ω c γ lam - 1) := by
      simp only [E, ← map_neg, neg_sub]
    rw [hneg, norm_neg]
    exact hdiff lam hlam_pos
  have hK0_lt : K0 * lam < 1 / 2 := by
    have h1 : K0 * lam ≤ K0 * (1 / (2 * (K0 + 1))) := by gcongr
    have h2 : K0 * (1 / (2 * (K0 + 1))) < (K0 + 1) * (1 / (2 * (K0 + 1))) := by
      gcongr; linarith
    have h3 : (K0 + 1) * (1 / (2 * (K0 + 1))) = 1 / 2 := by
      field_simp [show K0 + 1 ≠ 0 by positivity]
    linarith [h1, h2, h3]
  have hE_lt_one : ‖E‖ < 1 := lt_of_le_of_lt hE_norm (by linarith)
  have hunit_op : IsUnit (1 - E) := isUnit_one_sub_of_norm_lt_one hE_lt_one
  have h1subE : (1 - E) = Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)
      (resolventMatrixM ω c γ lam) := by
    simp only [E, ← map_one (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)), ← map_sub]
    congr 1; ext s p; simp
  have hunitM : IsUnit (resolventMatrixM ω c γ lam) := by
    rcases hunit_op with ⟨u, hu⟩
    rw [h1subE] at hu
    refine ⟨Units.map (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm.toMonoidHom u, ?_⟩
    simp only [Units.coe_map]
    change (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm (u : _) = _
    rw [hu, StarAlgEquiv.symm_apply_apply]
  refine ⟨hunitM, ?_⟩
  have hinv_eq : (Matrix.toEuclideanLin (resolventMatrixM ω c γ lam)⁻¹).toContinuousLinearMap =
      Ring.inverse (1 - E) := by
    have hdet : IsUnit (resolventMatrixM ω c γ lam).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunitM
    rcases hunit_op with ⟨u, hu⟩
    have hmul_eq : Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)
          (resolventMatrixM ω c γ lam)⁻¹ * (u : _) = 1 := by
      rw [hu, h1subE, ← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
    have hleft : Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)
        (resolventMatrixM ω c γ lam)⁻¹ = ((u⁻¹ : _) : _) :=
      (Units.inv_eq_of_mul_eq_one_left hmul_eq).symm
    have hright : Ring.inverse (1 - E) = ((u⁻¹ : _) : _) := by
      rw [← hu, Ring.inverse_unit u]
    exact hleft.trans hright.symm
  rw [hinv_eq, ← geom_series_eq_inverse E hE_lt_one]
  by_cases hr : r = 0
  · subst hr
    have hn0 : ‖(∑' i : ℕ, E ^ i)‖ = 0 := by
      rw [norm_eq_zero]
      ext x i
      exact Fin.elim0 i
    rw [hn0]
    positivity
  · have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr)
    have hnorm_one : ‖(1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))‖ = 1 :=
      ContinuousLinearMap.norm_id
    have hgeom := (tsum_geometric_le_of_norm_lt_one E hE_lt_one)
    rw [hnorm_one, sub_self, zero_add] at hgeom
    have hinv_le : (1 - ‖E‖)⁻¹ ≤ 1 + 2 * ‖E‖ := by
      have h1e : 0 < 1 - ‖E‖ := by linarith
      rw [inv_le_iff_one_le_mul₀ h1e]
      nlinarith [norm_nonneg E, hE_lt_one]
    calc ‖∑' i : ℕ, E ^ i‖ ≤ (1 - ‖E‖)⁻¹ := hgeom
      _ ≤ 1 + 2 * ‖E‖ := hinv_le
      _ ≤ 1 + 2 * (K0 * lam) := by gcongr
      _ = 1 + (2 * K0) * lam := by ring

end ResolventMatrixSection

/-! ### 2. Explicit Resolvent `Res(Â) = (Â - λ I)⁻¹` and Block Kernels -/

section ErrorResolventSection

variable {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
  (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)

/-- Column vector `M̄` of length `r`:
`M̄_s = -∑' i, c_{si} (λ Δ̄_i + ω_i δ̄_i) / (λ² + ω_i²)`. -/
def resolventBarM (lam : ℝ) (eBar : StateSpace) : EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm fun s : Fin r ↦
    -∑' i : ℕ, c s i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2)

/-- Continuous linear map `(ē) ↦ M̄(ē)` via `hamiltonianResolventOp ω (1 / lam)`. -/
def resolventBarMCLM (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (_hlam : 0 < lam) :
    StateSpace →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  -((1 / lam : ℝ) • ((outputOperator c hc).comp (hamiltonianResolventOp ω (1 / lam))))

private theorem resolventBarMCLM_apply
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) (eBar : StateSpace) :
    resolventBarMCLM ω c hc lam hlam eBar = resolventBarM ω c lam eBar := by
  ext s
  simp only [resolventBarMCLM, resolventBarM, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  change -(1 / lam * outputOperator c hc (hamiltonianResolventOp ω (1 / lam) eBar) s) =
    -∑' i : ℕ, c s i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2)
  rw [outputOperator_apply]
  have hterm (i : ℕ) :
      c s i * stateXi (hamiltonianResolventOp ω (1 / lam) eBar) i =
        lam * (c s i * (lam * stateXi eBar i + ω i * stateEta eBar i) /
          (lam ^ 2 + (ω i) ^ 2)) := by
    rw [stateXi_hamiltonianResolventOp]
    have hden1 : (1 / lam) ^ 2 * (ω i) ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : lam ^ 2 + (ω i) ^ 2 ≠ 0 := by positivity
    field_simp [hlam.ne', hden1, hden2]
    ring
  simp_rw [hterm, tsum_mul_left]
  field_simp [hlam.ne']

/-- Parameter vector `φ = M(λ)⁻¹ M̄`. -/
def resolventPhi (lam : ℝ) (eBar : StateSpace) : EuclideanSpace ℝ (Fin r) :=
  (EuclideanSpace.equiv (Fin r) ℝ).symm
    (((resolventMatrixM ω c γ lam)⁻¹).mulVec (resolventBarM ω c lam eBar).ofLp)

/-- Continuous linear map `(ē) ↦ φ(ē)`. -/
def resolventPhiCLM (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) :
    StateSpace →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (resolventMatrixM ω c γ lam)⁻¹).comp
    (resolventBarMCLM ω c hc lam hlam)

private theorem resolventPhiCLM_apply
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) (eBar : StateSpace) :
    resolventPhiCLM ω c γ hc lam hlam eBar = resolventPhi ω c γ lam eBar := by
  ext s
  simp only [resolventPhiCLM, resolventPhi, ContinuousLinearMap.comp_apply,
    resolventBarMCLM_apply]
  change ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (resolventMatrixM ω c γ lam)⁻¹)
      (resolventBarM ω c lam eBar)) s =
    (((resolventMatrixM ω c γ lam)⁻¹).mulVec (resolventBarM ω c lam eBar).ofLp) s
  rw [Matrix.ofLp_toEuclideanCLM]

/-- Explicit bounded resolvent operator `Res(Â) = (Â - λ I)⁻¹ : H →L[ℝ] H` for `λ > 0`
(`errorOperator_sub_smul_errorResolventOp` requires nonnegative gains `γ_s ≥ 0`). -/
def errorResolventOp (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) : StateSpace →L[ℝ] StateSpace :=
  -((1 / lam : ℝ) • (hamiltonianResolventOp ω (1 / lam)).comp
    (ContinuousLinearMap.id ℝ StateSpace +
      (observerGainOperator c hc γ).comp (resolventPhiCLM ω c γ hc lam hlam)))

theorem errorResolventOp_def (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) :
    errorResolventOp ω c γ hc lam hlam =
      -((1 / lam : ℝ) • (hamiltonianResolventOp ω (1 / lam)).comp
        (ContinuousLinearMap.id ℝ StateSpace +
          (observerGainOperator c hc γ).comp (resolventPhiCLM ω c γ hc lam hlam))) := rfl

private theorem resolvent_inv_sub_eq_add_smul_errorResolventOp
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    {lam : ℝ} (hlam : 0 < lam) (eBar : StateSpace) :
    errorResolventOp ω c γ hc lam hlam eBar =
      -(1 / lam) • hamiltonianResolventOp ω (1 / lam)
        (eBar + observerGainOperator c hc γ (resolventPhi ω c γ lam eBar)) := by
  rw [errorResolventOp, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    resolventPhiCLM_apply, neg_smul]

/-- Exact `ξ`-coordinate formula for `errorResolventOp`. -/
@[simp, grind =] theorem stateXi_errorResolventOp
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) (eBar : StateSpace) (j : ℕ) :
    stateXi (errorResolventOp ω c γ hc lam hlam eBar) j =
      -(1 / (lam ^ 2 + (ω j) ^ 2)) * (lam * stateXi eBar j + ω j * stateEta eBar j +
        lam * ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s) := by
  rw [resolvent_inv_sub_eq_add_smul_errorResolventOp]
  simp only [stateXi_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    stateXi_hamiltonianResolventOp, stateXi_add, stateEta_add, lp.coeFn_add, Pi.add_apply,
    stateXi_observerGainOperator, stateEta_observerGainOperator, add_zero]
  have hden1 : (1 / lam) ^ 2 * (ω j) ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : lam ^ 2 + (ω j) ^ 2 ≠ 0 := by positivity
  have hsum : (∑ s : Fin r, (γ s * resolventPhi ω c γ lam eBar s) • rowVec c hc s) j =
      ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rowVec_apply]; ring
  rw [hsum]
  field_simp [hlam.ne', hden1, hden2]
  ring

/-- Exact `η`-coordinate formula for `errorResolventOp`. -/
@[simp, grind =] theorem stateEta_errorResolventOp
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) (eBar : StateSpace) (j : ℕ) :
    stateEta (errorResolventOp ω c γ hc lam hlam eBar) j =
      (1 / (lam ^ 2 + (ω j) ^ 2)) * (ω j * stateXi eBar j - lam * stateEta eBar j +
        ω j * ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s) := by
  rw [resolvent_inv_sub_eq_add_smul_errorResolventOp]
  simp only [stateEta_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    stateEta_hamiltonianResolventOp, stateXi_add, stateEta_add, lp.coeFn_add, Pi.add_apply,
    stateXi_observerGainOperator, stateEta_observerGainOperator, add_zero]
  have hden1 : (1 / lam) ^ 2 * (ω j) ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : lam ^ 2 + (ω j) ^ 2 ≠ 0 := by positivity
  have hsum : (∑ s : Fin r, (γ s * resolventPhi ω c γ lam eBar s) • rowVec c hc s) j =
      ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s := by
    rw [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, rowVec_apply]; ring
  rw [hsum]
  field_simp [hlam.ne', hden1, hden2]
  ring

/-- Every value `errorResolventOp ω c γ hc lam hlam eBar` belongs to `D(Â) = D(A)`. -/
theorem errorResolventOp_mem_domain
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) (eBar : StateSpace) :
    errorResolventOp ω c γ hc lam hlam eBar ∈ (errorOperator ω c hc γ).domain := by
  rw [errorOperator_domain, resolvent_inv_sub_eq_add_smul_errorResolventOp]
  exact (hamiltonianDomain ω).smul_mem _
    (hamiltonianResolventOp_mem_domain ω (one_div_ne_zero hlam.ne') _)

private theorem outputOperator_errorResolventOp
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {lam : ℝ} (hlam : 0 < lam) (eBar : StateSpace) :
    outputOperator c hc (errorResolventOp ω c γ hc lam hlam eBar) =
      resolventPhi ω c γ lam eBar := by
  have hunit := isUnit_resolventMatrixM ω c γ hc hγ hlam
  have hdet : IsUnit (resolventMatrixM ω c γ lam).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hM_mul : ((resolventMatrixM ω c γ lam).mulVec (resolventPhi ω c γ lam eBar).ofLp) =
      (resolventBarM ω c lam eBar).ofLp := by
    change (resolventMatrixM ω c γ lam).mulVec
        (((resolventMatrixM ω c γ lam)⁻¹).mulVec (resolventBarM ω c lam eBar).ofLp) =
      (resolventBarM ω c lam eBar).ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  ext p
  have hp_eq := congr_fun hM_mul p
  simp only [Matrix.mulVec, dotProduct, resolventMatrixM_apply] at hp_eq
  rw [outputOperator_apply]
  have hcoord (j : ℕ) : c p j * stateXi (errorResolventOp ω c γ hc lam hlam eBar) j =
      -(c p j * (lam * stateXi eBar j + ω j * stateEta eBar j) / (lam ^ 2 + (ω j) ^ 2)) -
        lam * ∑ s : Fin r, γ s * resolventPhi ω c γ lam eBar s *
          ((c p j * c s j) / (lam ^ 2 + (ω j) ^ 2)) := by
    rw [stateXi_errorResolventOp]
    have hsum_eq :
        c p j * (-(1 / (lam ^ 2 + (ω j) ^ 2)) *
          (lam * ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s)) =
        -(lam * ∑ s : Fin r, γ s * resolventPhi ω c γ lam eBar s *
            ((c p j * c s j) / (lam ^ 2 + (ω j) ^ 2))) := by
      have hl : c p j * (-(1 / (lam ^ 2 + (ω j) ^ 2)) *
            (lam * ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s)) =
          ∑ s : Fin r, (-(c p j * (1 / (lam ^ 2 + (ω j) ^ 2)) * lam)) *
            (γ s * c s j * resolventPhi ω c γ lam eBar s) := by
        rw [← Finset.mul_sum]; ring
      have hr : -(lam * ∑ s : Fin r, γ s * resolventPhi ω c γ lam eBar s *
            ((c p j * c s j) / (lam ^ 2 + (ω j) ^ 2))) =
          ∑ s : Fin r, (-lam) * (γ s * resolventPhi ω c γ lam eBar s *
            ((c p j * c s j) / (lam ^ 2 + (ω j) ^ 2))) := by
        rw [← Finset.mul_sum]; ring
      rw [hl, hr]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hexpand : c p j * (-(1 / (lam ^ 2 + (ω j) ^ 2)) *
          (lam * stateXi eBar j + ω j * stateEta eBar j +
            lam * ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s)) =
        -(c p j * (lam * stateXi eBar j + ω j * stateEta eBar j) / (lam ^ 2 + (ω j) ^ 2)) +
          c p j * (-(1 / (lam ^ 2 + (ω j) ^ 2)) *
            (lam * ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s)) := by
      ring
    rw [hexpand, hsum_eq]; ring
  have hs1 : Summable (fun j : ℕ ↦
      -(c p j * (lam * stateXi eBar j + ω j * stateEta eBar j) / (lam ^ 2 + (ω j) ^ 2))) := by
    have h0 : Summable (fun j : ℕ ↦
        c p j * stateXi (hamiltonianResolventOp ω (1 / lam) eBar) j) :=
      summable_rowVec_mul c hc p _
    have heq : (fun j : ℕ ↦
        -(c p j * (lam * stateXi eBar j + ω j * stateEta eBar j) / (lam ^ 2 + (ω j) ^ 2))) =
        fun j : ℕ ↦ -(1 / lam) *
          (c p j * stateXi (hamiltonianResolventOp ω (1 / lam) eBar) j) := by
      ext j
      rw [stateXi_hamiltonianResolventOp]
      have hden1 : (1 / lam) ^ 2 * (ω j) ^ 2 + 1 ≠ 0 := by positivity
      have hden2 : lam ^ 2 + (ω j) ^ 2 ≠ 0 := by positivity
      field_simp [hlam.ne', hden1, hden2]
      ring
    rw [heq]
    exact h0.mul_left _
  have hs2 : Summable (fun j : ℕ ↦
      lam * ∑ s : Fin r, γ s * resolventPhi ω c γ lam eBar s *
        ((c p j * c s j) / (lam ^ 2 + (ω j) ^ 2))) := by
    refine (summable_sum fun s _ ↦ ?_).mul_left lam
    exact (summable_c_mul_div_freq ω c hc hlam p s).mul_left _
  rw [tsum_congr hcoord, hs1.tsum_sub hs2, tsum_neg, tsum_mul_left,
    Summable.tsum_finsetSum fun s _ ↦ (summable_c_mul_div_freq ω c hc hlam p s).mul_left _]
  simp_rw [tsum_mul_left]
  have hp_rew : (∑ s : Fin r, (lam * γ s * (∑' i : ℕ, c p i * c s i / (lam ^ 2 + ω i ^ 2)) +
      if p = s then 1 else 0) * (resolventPhi ω c γ lam eBar).ofLp s) =
      resolventPhi ω c γ lam eBar p +
        lam * ∑ s : Fin r, γ s * resolventPhi ω c γ lam eBar s *
          ∑' i : ℕ, c p i * c s i / (lam ^ 2 + ω i ^ 2) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hbar_p : (resolventBarM ω c lam eBar).ofLp p =
      -∑' i : ℕ, c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) /
        (lam ^ 2 + (ω i) ^ 2) := rfl
  linarith

/-- Right-inverse identity `(Â - λ I) (Res(Â) ē) = ē`. -/
theorem errorOperator_sub_smul_errorResolventOp
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {lam : ℝ} (hlam : 0 < lam) (eBar : StateSpace) :
    errorOperator ω c hc γ
        ⟨errorResolventOp ω c γ hc lam hlam eBar,
          errorResolventOp_mem_domain ω c γ hc lam hlam eBar⟩ -
      lam • errorResolventOp ω c γ hc lam hlam eBar = eBar := by
  let w := eBar + observerGainOperator c hc γ (resolventPhi ω c γ lam eBar)
  have hw_dom : hamiltonianResolventOp ω (1 / lam) w ∈ (hamiltonianOperator ω).domain := by
    rw [hamiltonianOperator_domain]
    exact hamiltonianResolventOp_mem_domain ω (one_div_ne_zero hlam.ne') w
  have heq : errorResolventOp ω c γ hc lam hlam eBar =
      -(1 / lam) • hamiltonianResolventOp ω (1 / lam) w :=
    resolvent_inv_sub_eq_add_smul_errorResolventOp ω c γ hc hlam eBar
  have hA : hamiltonianOperator ω
      ⟨errorResolventOp ω c γ hc lam hlam eBar,
        errorResolventOp_mem_domain ω c γ hc lam hlam eBar⟩ =
      -(1 / lam) • hamiltonianOperator ω ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩ := by
    refine stateSpace_coord_ext (fun j ↦ ?_) (fun j ↦ ?_)
    · simp only [stateXi_hamiltonianOperator, stateXi_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [heq, stateEta_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [stateEta_hamiltonianOperator, stateEta_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [heq, stateXi_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hH_res : -(1 / lam) • hamiltonianOperator ω
        ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩ -
      lam • errorResolventOp ω c γ hc lam hlam eBar = w := by
    have hsub := sub_smul_hamiltonianOperator_resolventOp ω (one_div_ne_zero hlam.ne') w
    rw [heq]
    have hsl : lam • (-(1 / lam) • hamiltonianResolventOp ω (1 / lam) w) =
        -hamiltonianResolventOp ω (1 / lam) w := by
      rw [smul_smul, mul_neg, mul_one_div_cancel hlam.ne', neg_one_smul]
    have hneg_smul : -(1 / lam) • hamiltonianOperator ω
          ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩ =
        -((1 / lam) • hamiltonianOperator ω ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩) :=
      neg_smul _ _
    rw [hsl, hneg_smul]
    calc -((1 / lam) • hamiltonianOperator ω ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩) -
          (-hamiltonianResolventOp ω (1 / lam) w)
        = hamiltonianResolventOp ω (1 / lam) w -
            (1 / lam) • hamiltonianOperator ω ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩ := by
          abel
      _ = w := hsub
  rw [errorOperator_apply, hA, outputOperator_errorResolventOp ω c γ hc hγ hlam eBar]
  calc -(1 / lam) • hamiltonianOperator ω ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩ -
        observerGainOperator c hc γ (resolventPhi ω c γ lam eBar) -
        lam • errorResolventOp ω c γ hc lam hlam eBar
      = (-(1 / lam) • hamiltonianOperator ω ⟨hamiltonianResolventOp ω (1 / lam) w, hw_dom⟩ -
          lam • errorResolventOp ω c γ hc lam hlam eBar) -
          observerGainOperator c hc γ (resolventPhi ω c γ lam eBar) := by abel
    _ = w - observerGainOperator c hc γ (resolventPhi ω c γ lam eBar) := by rw [hH_res]
    _ = eBar := by dsimp only [w]; abel

/-- Left-inverse identity `Res(Â) ((Â - λ I) e) = e` for all `e ∈ D(Â)`. -/
theorem errorResolventOp_errorOperator_sub_smul
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hγ : ∀ s : Fin r, 0 ≤ γ s) {lam : ℝ} (hlam : 0 < lam)
    (e : (errorOperator ω c hc γ).domain) :
    errorResolventOp ω c γ hc lam hlam (errorOperator ω c hc γ e - lam • (e : StateSpace)) =
      (e : StateSpace) := by
  let e' : StateSpace := errorResolventOp ω c γ hc lam hlam
    (errorOperator ω c hc γ e - lam • (e : StateSpace))
  have he'_dom : e' ∈ (errorOperator ω c hc γ).domain :=
    errorResolventOp_mem_domain ω c γ hc lam hlam _
  have hdiff_mem : e' - (e : StateSpace) ∈ (errorOperator ω c hc γ).domain :=
    (errorOperator ω c hc γ).domain.sub_mem he'_dom e.2
  have hdiff_eq : errorOperator ω c hc γ ⟨e' - (e : StateSpace), hdiff_mem⟩ -
      lam • (e' - (e : StateSpace)) = 0 := by
    have hmap : errorOperator ω c hc γ ⟨e' - (e : StateSpace), hdiff_mem⟩ =
        errorOperator ω c hc γ ⟨e', he'_dom⟩ - errorOperator ω c hc γ e := by
      have := (errorOperator ω c hc γ).map_sub ⟨e', he'_dom⟩ e
      convert this using 2
    rw [hmap, smul_sub]
    have hr := errorOperator_sub_smul_errorResolventOp ω c γ hc hγ hlam
      (errorOperator ω c hc γ e - lam • (e : StateSpace))
    dsimp only [e'] at hr ⊢
    rw [sub_sub_sub_comm, hr]; abel
  have hlam_sub : lam • (e' - (e : StateSpace)) -
      errorOperator ω c hc γ ⟨e' - (e : StateSpace), hdiff_mem⟩ = 0 := by
    rw [← neg_eq_zero, neg_sub]; exact hdiff_eq
  have hinj := (isDissipative_errorOperator (ω := ω) (c := c) (hc := hc) hγ).smul_sub_injective
    hlam
  have hz : (⟨e' - (e : StateSpace), hdiff_mem⟩ : (errorOperator ω c hc γ).domain) = 0 := by
    apply hinj
    simpa [LinearPMap.map_zero] using hlam_sub
  exact sub_eq_zero.mp (congrArg Subtype.val hz)

/-- Scalar kernel block `R¹_{ji}` of `Res(Â)`. -/
def resolventBlockR1 (lam : ℝ) (j i : ℕ) : ℝ :=
  (lam / (lam ^ 2 + (ω j) ^ 2)) *
    ((lam / (lam ^ 2 + (ω i) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
      if j = i then 1 else 0)

theorem resolventBlockR1_def (lam : ℝ) (j i : ℕ) :
    resolventBlockR1 ω c γ lam j i =
      (lam / (lam ^ 2 + (ω j) ^ 2)) *
        ((lam / (lam ^ 2 + (ω i) ^ 2)) *
          (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
          if j = i then 1 else 0) := rfl

/-- Repaired scalar kernel block `R²_{ji}` of `Res(Â)` with inner denominator `λ² + ω_i²`. -/
def resolventBlockR2 (lam : ℝ) (j i : ℕ) : ℝ :=
  (1 / (lam ^ 2 + (ω j) ^ 2)) *
    (((lam * ω i) / (lam ^ 2 + (ω i) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
      ω j * if j = i then 1 else 0)

theorem resolventBlockR2_def (lam : ℝ) (j i : ℕ) :
    resolventBlockR2 ω c γ lam j i =
      (1 / (lam ^ 2 + (ω j) ^ 2)) *
        (((lam * ω i) / (lam ^ 2 + (ω i) ^ 2)) *
          (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
          ω j * if j = i then 1 else 0) := rfl

/-- Printed scalar kernel block `R²_{ji}` with denominator `λ² + ω_j²` in the inner fraction. -/
def printedResolventBlockR2 (lam : ℝ) (j i : ℕ) : ℝ :=
  (1 / (lam ^ 2 + (ω j) ^ 2)) *
    (((lam * ω i) / (lam ^ 2 + (ω j) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
      ω j * if j = i then 1 else 0)

theorem printedResolventBlockR2_def (lam : ℝ) (j i : ℕ) :
    printedResolventBlockR2 ω c γ lam j i =
      (1 / (lam ^ 2 + (ω j) ^ 2)) *
        (((lam * ω i) / (lam ^ 2 + (ω j) ^ 2)) *
          (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
          ω j * if j = i then 1 else 0) := rfl

/-- Scalar kernel block `R³_{ji}` of `Res(Â)`. -/
def resolventBlockR3 (lam : ℝ) (j i : ℕ) : ℝ :=
  -(ω j / (lam ^ 2 + (ω j) ^ 2)) *
    ((lam / (lam ^ 2 + (ω i) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
      if j = i then 1 else 0)

theorem resolventBlockR3_def (lam : ℝ) (j i : ℕ) :
    resolventBlockR3 ω c γ lam j i =
      -(ω j / (lam ^ 2 + (ω j) ^ 2)) *
        ((lam / (lam ^ 2 + (ω i) ^ 2)) *
          (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) -
          if j = i then 1 else 0) := rfl

/-- Scalar kernel block `R⁴_{ji}` of `Res(Â)`. -/
def resolventBlockR4 (lam : ℝ) (j i : ℕ) : ℝ :=
  -(1 / (lam ^ 2 + (ω j) ^ 2)) *
    (((ω j * ω i) / (lam ^ 2 + (ω i) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) +
      lam * if j = i then 1 else 0)

theorem resolventBlockR4_def (lam : ℝ) (j i : ℕ) :
    resolventBlockR4 ω c γ lam j i =
      -(1 / (lam ^ 2 + (ω j) ^ 2)) *
        (((ω j * ω i) / (lam ^ 2 + (ω i) ^ 2)) *
          (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) +
          lam * if j = i then 1 else 0) := rfl

theorem resolventBlockR3_eq (lam : ℝ) (hlam : lam ≠ 0) (j i : ℕ) :
    resolventBlockR3 ω c γ lam j i = -(ω j / lam) * resolventBlockR1 ω c γ lam j i := by
  simp only [resolventBlockR3, resolventBlockR1]
  field_simp [hlam]

private theorem summable_c_xi_div
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    {lam : ℝ} (hlam : 0 < lam) (eBar : StateSpace) (p : Fin r) :
    Summable (fun i : ℕ ↦ c p i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) := by
  have hmul : Summable (fun i : ℕ ↦ |c p i * stateXi eBar i|) :=
    (summable_mul_seqL2 (rowVec c hc p) (stateXi eBar)).norm.congr fun i ↦ by
      simp [Real.norm_eq_abs]
  refine Summable.of_norm_bounded (hmul.mul_left (1 / lam)) fun i ↦ ?_
  have hden_pos : 0 < lam ^ 2 + (ω i) ^ 2 := by positivity
  have hbd : lam / (lam ^ 2 + (ω i) ^ 2) ≤ 1 / lam := by
    rw [div_le_div_iff₀ hden_pos hlam]
    nlinarith [sq_nonneg (ω i)]
  rw [Real.norm_eq_abs, show c p i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i =
    (lam / (lam ^ 2 + (ω i) ^ 2)) * (c p i * stateXi eBar i) by ring, abs_mul,
    abs_of_pos (div_pos hlam hden_pos)]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private theorem summable_c_eta_div
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    {lam : ℝ} (hlam : 0 < lam) (eBar : StateSpace) (p : Fin r) :
    Summable (fun i : ℕ ↦ c p i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) := by
  have hmul : Summable (fun i : ℕ ↦ |c p i * stateEta eBar i|) :=
    (summable_mul_seqL2 (rowVec c hc p) (stateEta eBar)).norm.congr fun i ↦ by
      simp [Real.norm_eq_abs]
  refine Summable.of_norm_bounded (hmul.mul_left (1 / (2 * lam))) fun i ↦ ?_
  have hden_pos : 0 < lam ^ 2 + (ω i) ^ 2 := by positivity
  have hbd : |ω i| / (lam ^ 2 + (ω i) ^ 2) ≤ 1 / (2 * lam) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith [sq_nonneg (lam - |ω i|), sq_abs (ω i)]
  rw [Real.norm_eq_abs, show c p i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i =
    (ω i / (lam ^ 2 + (ω i) ^ 2)) * (c p i * stateEta eBar i) by ring, abs_mul, abs_div,
    abs_of_pos hden_pos]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private theorem summable_K_xi_div
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    {lam : ℝ} (hlam : 0 < lam) (eBar : StateSpace) (j : ℕ) :
    Summable (fun i : ℕ ↦
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) *
        (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) := by
  have h1 := summable_c_xi_div ω c hc hlam eBar
  have hrew (i : ℕ) :
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) *
          (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i =
        ∑ s : Fin r, ∑ p : Fin r, (γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j) *
          (c p i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hrew]
  exact summable_sum fun s _ ↦ summable_sum fun p _ ↦ (h1 p).mul_left _

private theorem summable_K_eta_div
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    {lam : ℝ} (hlam : 0 < lam) (eBar : StateSpace) (j : ℕ) :
    Summable (fun i : ℕ ↦
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) *
        (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) := by
  have h2 := summable_c_eta_div ω c hc hlam eBar
  have hrew (i : ℕ) :
      (∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) *
          (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i =
        ∑ s : Fin r, ∑ p : Fin r, (γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j) *
          (c p i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hrew]
  exact summable_sum fun s _ ↦ summable_sum fun p _ ↦ (h2 p).mul_left _

private theorem tsum_phi_weighted_eq
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) {lam : ℝ} (hlam : 0 < lam)
    (eBar : StateSpace) (j : ℕ) :
    ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s =
      -((∑' i : ℕ, (∑ s : Fin r, ∑ p : Fin r,
            γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) *
          (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) +
        (∑' i : ℕ, (∑ s : Fin r, ∑ p : Fin r,
            γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) *
          (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i)) := by
  let K : ℕ → ℝ := fun i ↦
    ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i
  have hs_bar (p : Fin r) : Summable (fun i : ℕ ↦
      c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2)) := by
    have h0 : Summable (fun i : ℕ ↦
        c p i * stateXi (hamiltonianResolventOp ω (1 / lam) eBar) i) :=
      summable_rowVec_mul c hc p _
    have heq : (fun i : ℕ ↦
        c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2)) =
        fun i : ℕ ↦ (1 / lam) * (c p i * stateXi (hamiltonianResolventOp ω (1 / lam) eBar) i) := by
      ext i; rw [stateXi_hamiltonianResolventOp]
      have hden1 : (1 / lam) ^ 2 * (ω i) ^ 2 + 1 ≠ 0 := by positivity
      have hden2 : lam ^ 2 + (ω i) ^ 2 ≠ 0 := by positivity
      field_simp [hlam.ne', hden1, hden2]; ring
    rw [heq]; exact h0.mul_left _
  have hlhs : ∑ s : Fin r, γ s * c s j * resolventPhi ω c γ lam eBar s =
      -(∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j *
        ∑' i : ℕ, c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) /
          (lam ^ 2 + (ω i) ^ 2)) := by
    have hinner (s : Fin r) :
        γ s * c s j * (resolventPhi ω c γ lam eBar).ofLp s =
          -∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j *
            ∑' i : ℕ, c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) /
              (lam ^ 2 + (ω i) ^ 2) := by
      change γ s * c s j *
          (((resolventMatrixM ω c γ lam)⁻¹).mulVec (resolventBarM ω c lam eBar).ofLp) s = _
      simp only [Matrix.mulVec, dotProduct, resolventBarM]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change γ s * c s j * ((resolventMatrixM ω c γ lam)⁻¹ s p * (-∑' i, _)) = _
      ring
    rw [Finset.sum_congr rfl fun s _ ↦ hinner s, Finset.sum_neg_distrib]
  have hsum_K_xi := summable_K_xi_div ω c γ hc hlam eBar j
  have hsum_K_eta := summable_K_eta_div ω c γ hc hlam eBar j
  rw [hlhs, ← hsum_K_xi.tsum_add hsum_K_eta]
  have hrhs : (∑' i : ℕ, (K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i +
        K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i)) =
      ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j *
        ∑' i : ℕ, c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) /
          (lam ^ 2 + (ω i) ^ 2) := by
    have hswap : ∀ s p : Fin r,
        γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j *
          ∑' i : ℕ, c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) /
            (lam ^ 2 + (ω i) ^ 2) =
        ∑' i : ℕ, (γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j) *
          (c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2)) :=
      fun s p ↦ (tsum_mul_left).symm
    simp_rw [hswap]
    have hs_inner (s : Fin r) : Summable (fun i : ℕ ↦
        ∑ p : Fin r, (γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j) *
          (c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2))) :=
      summable_sum fun p _ ↦ (hs_bar p).mul_left _
    have hrew_s (s : Fin r) : (∑ p : Fin r, ∑' i : ℕ,
          (γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j) *
            (c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) /
              (lam ^ 2 + (ω i) ^ 2))) =
        ∑' i : ℕ, ∑ p : Fin r, (γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j) *
          (c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2)) :=
      (Summable.tsum_finsetSum fun p _ ↦ (hs_bar p).mul_left _).symm
    simp_rw [hrew_s]
    rw [← Summable.tsum_finsetSum fun s _ ↦ hs_inner s]
    refine tsum_congr fun i ↦ ?_
    simp only [K, Finset.sum_mul]
    have h_inner_eq (s p : Fin r) :
        γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i *
            (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i +
          γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i *
            (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i =
          γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j *
            (c p i * (lam * stateXi eBar i + ω i * stateEta eBar i) / (lam ^ 2 + (ω i) ^ 2)) := by
      ring
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ h_inner_eq s p
  exact congrArg Neg.neg hrhs.symm

/-- Matrix-kernel coordinate expansion of the `ξ`-component of `Res(Â) ē`. -/
theorem stateXi_errorResolventOp_eq_tsum_blocks
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) (eBar : StateSpace) (j : ℕ) :
    stateXi (errorResolventOp ω c γ hc lam hlam eBar) j =
      ∑' i : ℕ, (resolventBlockR1 ω c γ lam j i * stateXi eBar i +
        resolventBlockR2 ω c γ lam j i * stateEta eBar i) := by
  let K : ℕ → ℝ := fun i ↦
    ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i
  have hs_xi : Summable (fun i : ℕ ↦ K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) :=
    summable_K_xi_div ω c γ hc hlam eBar j
  have hs_eta :
      Summable (fun i : ℕ ↦ K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) :=
    summable_K_eta_div ω c γ hc hlam eBar j
  have hs_ite1 : Summable (fun i : ℕ ↦
      -(lam / (lam ^ 2 + (ω j) ^ 2)) * (if j = i then (1 : ℝ) else 0) * stateXi eBar i) :=
    summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; simp [Ne.symm hi]
  have hs_ite2 : Summable (fun i : ℕ ↦
      -(1 / (lam ^ 2 + (ω j) ^ 2)) * (ω j * (if j = i then (1 : ℝ) else 0)) *
        stateEta eBar i) :=
    summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; simp [Ne.symm hi]
  have hs_r1 : Summable (fun i : ℕ ↦ resolventBlockR1 ω c γ lam j i * stateXi eBar i) := by
    have heq : (fun i : ℕ ↦ resolventBlockR1 ω c γ lam j i * stateXi eBar i) = fun i ↦
        ((1 / (lam ^ 2 + (ω j) ^ 2)) * lam) *
            (K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) +
          -(lam / (lam ^ 2 + (ω j) ^ 2)) * (if j = i then 1 else 0) * stateXi eBar i := by
      ext i; simp only [resolventBlockR1, K]; ring
    rw [heq]
    exact (hs_xi.mul_left _).add hs_ite1
  have hs_r2 : Summable (fun i : ℕ ↦ resolventBlockR2 ω c γ lam j i * stateEta eBar i) := by
    have heq : (fun i : ℕ ↦ resolventBlockR2 ω c γ lam j i * stateEta eBar i) = fun i ↦
        ((1 / (lam ^ 2 + (ω j) ^ 2)) * lam) *
            (K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) +
          -(1 / (lam ^ 2 + (ω j) ^ 2)) * (ω j * if j = i then 1 else 0) * stateEta eBar i := by
      ext i; simp only [resolventBlockR2, K]; ring
    rw [heq]
    exact (hs_eta.mul_left _).add hs_ite2
  rw [hs_r1.tsum_add hs_r2, stateXi_errorResolventOp, tsum_phi_weighted_eq ω c γ hc hlam eBar j]
  have heq1 : (∑' i : ℕ, resolventBlockR1 ω c γ lam j i * stateXi eBar i) =
      -(1 / (lam ^ 2 + (ω j) ^ 2)) * (lam * stateXi eBar j) +
        ((1 / (lam ^ 2 + (ω j) ^ 2)) * lam) *
          (∑' i : ℕ, K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) := by
    have hsplit (i : ℕ) : resolventBlockR1 ω c γ lam j i * stateXi eBar i =
        (-(lam / (lam ^ 2 + (ω j) ^ 2)) * (if j = i then (1 : ℝ) else 0) * stateXi eBar i) +
          ((1 / (lam ^ 2 + (ω j) ^ 2)) * lam) *
            (K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) := by
      simp only [resolventBlockR1, K]; ring
    rw [tsum_congr hsplit, hs_ite1.tsum_add (hs_xi.mul_left _),
      tsum_eq_single j fun i hi ↦ by simp [Ne.symm hi],
      tsum_mul_left]
    simp only [↓reduceIte, mul_one]
    ring
  have heq2 : (∑' i : ℕ, resolventBlockR2 ω c γ lam j i * stateEta eBar i) =
      -(1 / (lam ^ 2 + (ω j) ^ 2)) * (ω j * stateEta eBar j) +
        ((1 / (lam ^ 2 + (ω j) ^ 2)) * lam) *
          (∑' i : ℕ, K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) := by
    have hsplit (i : ℕ) : resolventBlockR2 ω c γ lam j i * stateEta eBar i =
        (-(1 / (lam ^ 2 + (ω j) ^ 2)) * (ω j * if j = i then (1 : ℝ) else 0) *
            stateEta eBar i) +
          ((1 / (lam ^ 2 + (ω j) ^ 2)) * lam) *
            (K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) := by
      simp only [resolventBlockR2, K]; ring
    rw [tsum_congr hsplit, hs_ite2.tsum_add (hs_eta.mul_left _),
      tsum_eq_single j fun i hi ↦ by simp [Ne.symm hi],
      tsum_mul_left]
    simp only [↓reduceIte, mul_one]
    ring
  rw [heq1, heq2]; dsimp only [K]; ring

/-- Matrix-kernel coordinate expansion of the `η`-component of `Res(Â) ē`. -/
theorem stateEta_errorResolventOp_eq_tsum_blocks
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (lam : ℝ) (hlam : 0 < lam) (eBar : StateSpace) (j : ℕ) :
    stateEta (errorResolventOp ω c γ hc lam hlam eBar) j =
      ∑' i : ℕ, (resolventBlockR3 ω c γ lam j i * stateXi eBar i +
        resolventBlockR4 ω c γ lam j i * stateEta eBar i) := by
  let K : ℕ → ℝ := fun i ↦
    ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i
  have hs_xi : Summable (fun i : ℕ ↦ K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) :=
    summable_K_xi_div ω c γ hc hlam eBar j
  have hs_eta :
      Summable (fun i : ℕ ↦ K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) :=
    summable_K_eta_div ω c γ hc hlam eBar j
  have hs_ite1 : Summable (fun i : ℕ ↦
      (ω j / (lam ^ 2 + (ω j) ^ 2)) * (if j = i then (1 : ℝ) else 0) * stateXi eBar i) :=
    summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; simp [Ne.symm hi]
  have hs_ite2 : Summable (fun i : ℕ ↦
      -(1 / (lam ^ 2 + (ω j) ^ 2)) * (lam * (if j = i then (1 : ℝ) else 0)) *
        stateEta eBar i) :=
    summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; simp [Ne.symm hi]
  have hs_r3 : Summable (fun i : ℕ ↦ resolventBlockR3 ω c γ lam j i * stateXi eBar i) := by
    have heq : (fun i : ℕ ↦ resolventBlockR3 ω c γ lam j i * stateXi eBar i) = fun i ↦
        (-(ω j / (lam ^ 2 + (ω j) ^ 2))) *
            (K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) +
          (ω j / (lam ^ 2 + (ω j) ^ 2)) * (if j = i then 1 else 0) * stateXi eBar i := by
      ext i; simp only [resolventBlockR3, K]; ring
    rw [heq]
    exact (hs_xi.mul_left _).add hs_ite1
  have hs_r4 : Summable (fun i : ℕ ↦ resolventBlockR4 ω c γ lam j i * stateEta eBar i) := by
    have heq : (fun i : ℕ ↦ resolventBlockR4 ω c γ lam j i * stateEta eBar i) = fun i ↦
        (-(ω j / (lam ^ 2 + (ω j) ^ 2))) *
            (K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) +
          -(1 / (lam ^ 2 + (ω j) ^ 2)) * (lam * if j = i then 1 else 0) * stateEta eBar i := by
      ext i; simp only [resolventBlockR4, K]; ring
    rw [heq]
    exact (hs_eta.mul_left _).add hs_ite2
  rw [hs_r3.tsum_add hs_r4, stateEta_errorResolventOp, tsum_phi_weighted_eq ω c γ hc hlam eBar j]
  have heq3 : (∑' i : ℕ, resolventBlockR3 ω c γ lam j i * stateXi eBar i) =
      (1 / (lam ^ 2 + (ω j) ^ 2)) * (ω j * stateXi eBar j) -
        ((1 / (lam ^ 2 + (ω j) ^ 2)) * ω j) *
          (∑' i : ℕ, K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) := by
    have hsplit (i : ℕ) : resolventBlockR3 ω c γ lam j i * stateXi eBar i =
        ((ω j / (lam ^ 2 + (ω j) ^ 2)) * (if j = i then (1 : ℝ) else 0) * stateXi eBar i) +
          (-(1 / (lam ^ 2 + (ω j) ^ 2)) * ω j) *
            (K i * (lam / (lam ^ 2 + (ω i) ^ 2)) * stateXi eBar i) := by
      simp only [resolventBlockR3, K]; ring
    rw [tsum_congr hsplit, hs_ite1.tsum_add (hs_xi.mul_left _),
      tsum_eq_single j fun i hi ↦ by simp [Ne.symm hi],
      tsum_mul_left]
    simp only [↓reduceIte, mul_one]
    ring
  have heq4 : (∑' i : ℕ, resolventBlockR4 ω c γ lam j i * stateEta eBar i) =
      (1 / (lam ^ 2 + (ω j) ^ 2)) * (-(lam * stateEta eBar j)) -
        ((1 / (lam ^ 2 + (ω j) ^ 2)) * ω j) *
          (∑' i : ℕ, K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) := by
    have hsplit (i : ℕ) : resolventBlockR4 ω c γ lam j i * stateEta eBar i =
        (-(1 / (lam ^ 2 + (ω j) ^ 2)) * (lam * if j = i then (1 : ℝ) else 0) *
            stateEta eBar i) +
          (-(1 / (lam ^ 2 + (ω j) ^ 2)) * ω j) *
            (K i * (ω i / (lam ^ 2 + (ω i) ^ 2)) * stateEta eBar i) := by
      simp only [resolventBlockR4, K]; ring
    rw [tsum_congr hsplit, hs_ite2.tsum_add (hs_eta.mul_left _),
      tsum_eq_single j fun i hi ↦ by simp [Ne.symm hi],
      tsum_mul_left]
    simp only [↓reduceIte, mul_one]
    ring
  rw [heq3, heq4]; dsimp only [K]; ring

private theorem witness_hc_summable :
    ∀ _ : Fin 1, Summable (fun j : ℕ ↦ (1 / ((j : ℝ) + 1)) ^ 2) := fun _ ↦ by
  have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
    simp
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp

/-- Erratum counterexample for the `R²_{ji}` denominator typo: on the concrete system `r = 1`,
`ω j = j + 1`, `c 0 j = 1 / (j + 1)`, `γ 0 = 1`, `λ = 1` (which satisfies Assumptions 1–4), the
printed kernel `printedResolventBlockR2` disagrees with the true resolvent kernel
`resolventBlockR2` at `(j, i) = (0, 1)` and fails to invert `(Â - I)` on
`mkState 0 (lp.single 2 1 1)`. -/
theorem printedResolventBlockR2_ne_resolventBlockR2_witness :
    let ω : ℕ → ℝ := fun j ↦ (j : ℝ) + 1
    let c : Fin 1 → ℕ → ℝ := fun _ j ↦ 1 / ((j : ℝ) + 1)
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    ∃ hc : ∀ s : Fin 1, Summable (fun j : ℕ ↦ (c s j) ^ 2),
      printedResolventBlockR2 ω c γ 1 0 1 ≠ resolventBlockR2 ω c γ 1 0 1 ∧
        (∑' i : ℕ, (resolventBlockR1 ω c γ 1 0 i * stateXi (mkState 0 (lp.single 2 1 1)) i +
            printedResolventBlockR2 ω c γ 1 0 i * stateEta (mkState 0 (lp.single 2 1 1)) i)) ≠
          stateXi (errorResolventOp ω c γ hc 1 one_pos (mkState 0 (lp.single 2 1 1))) 0 := by
  intro ω c γ
  refine ⟨witness_hc_summable, ?_⟩
  let hc := witness_hc_summable
  have hM_pos : 0 < resolventMatrixM ω c γ 1 0 0 := by
    have htsum : 0 ≤ ∑' i : ℕ, (c 0 i * c 0 i) / (1 ^ 2 + (ω i) ^ 2) :=
      tsum_nonneg fun _ ↦ by positivity
    simp only [resolventMatrixM_apply, γ, one_mul, ↓reduceIte]; linarith
  have hinv_pos : 0 < (resolventMatrixM ω c γ 1)⁻¹ 0 0 := by
    have hmul := congr_fun (congr_fun
      (Matrix.mul_nonsing_inv (resolventMatrixM ω c γ 1)
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_resolventMatrixM ω c γ hc (fun _ ↦ zero_le_one) one_pos))) 0) 0
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
      Matrix.one_apply_eq] at hmul
    nlinarith
  have hdiff_blocks :
      printedResolventBlockR2 ω c γ 1 0 1 ≠ resolventBlockR2 ω c γ 1 0 1 := by
    let m0 := (resolventMatrixM ω c γ 1)⁻¹ 0 0
    have h1 : printedResolventBlockR2 ω c γ 1 0 1 = (1 / 2) * (m0 * (1 / 2)) := by
      simp only [printedResolventBlockR2, Fintype.sum_unique, Fin.default_eq_zero, γ, c, ω]
      change (1 / (1 ^ 2 + ((0 : ℕ) + 1 : ℝ) ^ 2)) *
        (1 * ((1 : ℕ) + 1 : ℝ) / (1 ^ 2 + ((0 : ℕ) + 1 : ℝ) ^ 2) *
          (1 * m0 * (1 / ((0 : ℕ) + 1 : ℝ)) * (1 / ((1 : ℕ) + 1 : ℝ))) -
          ((0 : ℕ) + 1 : ℝ) * if (0 : ℕ) = 1 then 1 else 0) = _
      norm_num
    have h2 : resolventBlockR2 ω c γ 1 0 1 = (1 / 2) * (m0 * (1 / 5)) := by
      simp only [resolventBlockR2, Fintype.sum_unique, Fin.default_eq_zero, γ, c, ω]
      change (1 / (1 ^ 2 + ((0 : ℕ) + 1 : ℝ) ^ 2)) *
        (1 * ((1 : ℕ) + 1 : ℝ) / (1 ^ 2 + ((1 : ℕ) + 1 : ℝ) ^ 2) *
          (1 * m0 * (1 / ((0 : ℕ) + 1 : ℝ)) * (1 / ((1 : ℕ) + 1 : ℝ))) -
          ((0 : ℕ) + 1 : ℝ) * if (0 : ℕ) = 1 then 1 else 0) = _
      norm_num; ring
    rw [h1, h2]
    intro heq
    have hm0_pos : 0 < m0 := hinv_pos
    linarith
  refine ⟨hdiff_blocks, ?_⟩
  rw [stateXi_errorResolventOp_eq_tsum_blocks ω c γ hc 1 one_pos]
  have hzero_xi (i : ℕ) : stateXi (mkState 0 (lp.single 2 1 1)) i = 0 := by
    simp [stateXi_mkState]
  have heta (i : ℕ) :
      stateEta (mkState 0 (lp.single 2 1 1)) i = if i = 1 then (1 : ℝ) else 0 := by
    rw [stateEta_mkState, lp.single_apply]
    split_ifs with h
    · simp [h]
    · simp [Ne.symm h]
  simp_rw [hzero_xi, mul_zero, zero_add, heta]
  rw [tsum_eq_single 1 (fun i hi ↦ by simp [hi]),
    tsum_eq_single 1 (fun i hi ↦ by simp [hi])]
  simpa using hdiff_blocks

end ErrorResolventSection

end Papers.arxiv_2211_01918
