module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Probability.Independence.Integration

/-!
# Concentration Tools: Matrix Norms, Bernstein, Sub-Gamma MGFs, and Matrix Chernoff

This module formalizes the matrix-norm identities, Bernstein's inequality, coordinate complex
Bernstein moment-generating function bounds, and the complex Matrix Chernoff inequality from
Section 2 of Felix Bartel, *Error Guarantees for Least Squares Approximation with Noisy Samples
in Domain Adaptation* (`arXiv:2204.04436v1`), under standard Lean axioms:

- Spectral and Frobenius matrix norm characterizations (`l2_opNorm_eq_sqrt_maxEigenvalue`,
  `frobeniusNorm`, `frobeniusNorm_def`, `sq_frobeniusNorm`, `frobeniusNorm_mul_le_opNorm_mul`,
  `sq_frobeniusNorm_le_card_mul_sq_opNorm`).
- Bernstein's concentration inequality for averages of independent bounded centered real random
  variables (`bernstein_avg_tail`, `bernstein_avg_ge_tail`).
- Complex coordinate MGF and diagonal sub-gamma MGF bounds under Bernstein even-moment growth
  (`integrable_and_mgf_re_mul_le`, `hasTwoSidedSubGammaMGF_norm_sq_sub_integral`).
- Complex Matrix Chernoff lower- and upper-tail bounds for sums of independent Hermitian positive
  semidefinite random matrices (`matrix_chernoff_lambdaMin_le_log`,
  `matrix_chernoff_lambdaMin_le_quad`, `matrix_chernoff_lambdaMax_ge_log`,
  `matrix_chernoff_lambdaMax_ge_quad`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2204_04436

/-! ### Spectral and Frobenius Matrix Norms -/

/-- The Frobenius norm `‖A‖_F = √(∑ k, ∑ i, ‖A k i‖ ^ 2)` of a matrix over a seminormed group. -/
noncomputable def frobeniusNorm {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (A : Matrix m n α) : ℝ :=
  Real.sqrt (∑ k : m, ∑ i : n, ‖A k i‖ ^ 2)

theorem frobeniusNorm_def {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (A : Matrix m n α) :
    frobeniusNorm A = Real.sqrt (∑ k : m, ∑ i : n, ‖A k i‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem frobeniusNorm_zero {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] :
    frobeniusNorm (0 : Matrix m n α) = 0 := by
  simp [frobeniusNorm_def]

theorem frobeniusNorm_nonneg {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (A : Matrix m n α) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_frobeniusNorm {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α]
    (A : Matrix m n α) :
    frobeniusNorm A ^ 2 = ∑ k : m, ∑ i : n, ‖A k i‖ ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem frobeniusNorm_conjTranspose {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) :
    frobeniusNorm Aᴴ = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, Finset.sum_comm]
  simp

/-- Bridge between `frobeniusNorm` and Mathlib's `Matrix.frobeniusSeminormedAddCommGroup` norm. -/
theorem frobeniusNorm_eq_mathlib_frobenius_norm {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A : Matrix m n α) :
    frobeniusNorm A =
      @Norm.norm (Matrix m n α) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  let : SeminormedAddCommGroup (Matrix m n α) := Matrix.frobeniusSeminormedAddCommGroup
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp

/-- Spectral norm identity `‖A‖_{2→2} = √(λ_max(Aᴴ * A))` on nonempty column index types. -/
theorem l2_opNorm_eq_sqrt_maxEigenvalue {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] [RCLike 𝕜] (A : Matrix m n 𝕜) :
    ‖A‖ = Real.sqrt (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.maxEigenvalue := by
  have hsq : ‖A‖ ^ 2 = (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.maxEigenvalue := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self A,
      (Matrix.posSemidef_conjTranspose_mul_self A).l2_opNorm_eq_maxEigenvalue]
  rw [← hsq, Real.sqrt_sq (norm_nonneg A)]

private lemma sum_norm_sq_col_le_opNorm_sq {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A : Matrix m n 𝕜) (j : n) :
    ∑ i : m, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  let f : n → 𝕜 := Pi.single j 1
  set ej : EuclideanSpace 𝕜 n := WithLp.toLp 2 f
  have hej : ‖ej‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ x : n, ‖f x‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [f]
      · intro x _ hxj
        simp [f, Pi.single_eq_of_ne hxj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simpa [ej] using congrArg Real.sqrt hsum
  have hcol : ∑ i : m, ‖A i j‖ ^ 2 = ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (A *ᵥ ej.ofLp) i = A i j := by
      simp only [ej, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp [f]
      · intro x _ hxj
        simp [f, Pi.single_eq_of_ne hxj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp [hmul]
  rw [hcol]
  have hle : ‖WithLp.toLp 2 (A *ᵥ ej.ofLp)‖ ≤ ‖A‖ := by
    simpa [hej] using A.l2_opNorm_mulVec ej
  exact sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ ej.ofLp))]) hle

/-- Submultiplicativity of Frobenius norm under left multiplication by a bounded operator:
`‖A * B‖_F ≤ ‖A‖_{2→2} * ‖B‖_F`. -/
theorem frobeniusNorm_mul_le_opNorm_mul {l m n 𝕜 : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [RCLike 𝕜] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    frobeniusNorm (A * B) ≤ ‖A‖ * frobeniusNorm B := by
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg A) (frobeniusNorm_nonneg B)), frobeniusNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hcomm1 : (∑ k : l, ∑ j : n, ‖(A * B) k j‖ ^ 2) = ∑ j : n, ∑ k : l, ‖(A * B) k j‖ ^ 2 :=
    Finset.sum_comm
  have hcomm2 : (∑ r : m, ∑ j : n, ‖B r j‖ ^ 2) = ∑ j : n, ∑ r : m, ‖B r j‖ ^ 2 :=
    Finset.sum_comm
  rw [mul_pow, sq_frobeniusNorm, hcomm1, hcomm2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set bj : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun r ↦ B r j)
  have hbj : ‖bj‖ ^ 2 = ∑ r : m, ‖B r j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hab : ∑ i : l, ‖(A * B) i j‖ ^ 2 = ‖WithLp.toLp 2 (A *ᵥ bj.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [bj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hab, ← hbj, ← mul_pow]
  have hle : ‖WithLp.toLp 2 (A *ᵥ bj.ofLp)‖ ≤ ‖A‖ * ‖bj‖ := A.l2_opNorm_mulVec bj
  exact sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ bj.ofLp))]) hle

/-- Squared Frobenius norm bound `‖A‖_F ^ 2 ≤ m * ‖A‖_{2→2} ^ 2` for an `m × n` matrix. -/
theorem sq_frobeniusNorm_le_card_mul_sq_opNorm {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) :
    frobeniusNorm A ^ 2 ≤ (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
  classical
  rw [← frobeniusNorm_conjTranspose A, sq_frobeniusNorm, Finset.sum_comm]
  calc
    ∑ i : m, ∑ j : n, ‖Aᴴ j i‖ ^ 2 ≤ ∑ _i : m, ‖Aᴴ‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sum_norm_sq_col_le_opNorm_sq Aᴴ i
    _ = (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      simp

/-! ### Theorem 2.1: Bernstein's Inequality -/

/-- **Bernstein's inequality (weak-tail form)**: for mutually independent centered real random
variables `ξ₁, …, ξₙ` (`0 < n`) with `𝔼[ξᵢ²] ≤ σ²` and `|ξᵢ| ≤ B` a.s. (`0 < B ∨ σ ≠ 0`),
`μ.real {ω | 2 B t / (3 n) + √(2 σ² t / n) ≤ n⁻¹ ∑ ξᵢ} ≤ exp (-t)` for all `t ≥ 0`. -/
theorem bernstein_avg_ge_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → ℝ}
    (hindep : iIndepFun ξ μ) (hmeas : ∀ i, AEMeasurable (ξ i) μ)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0) {σ B : ℝ} (hB : 0 ≤ B)
    (hBσ : 0 < B ∨ σ ≠ 0) (hvar : ∀ i, ∫ ω, ξ i ω ^ 2 ∂μ ≤ σ ^ 2)
    (hbdd : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * B * t / (3 * (n : ℝ)) + Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω} ≤ Real.exp (-t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [mul_zero, zero_div, Real.sqrt_zero, add_zero, neg_zero, Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ε : ℝ := 2 * B * t / 3 + Real.sqrt (2 * (n : ℝ) * σ ^ 2 * t)
  have hε_pos : 0 < ε := by
    rcases hBσ with hB_pos | hσ_ne
    · exact add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
    · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ_ne
      exact add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hev : {ω | 2 * B * t / (3 * (n : ℝ)) + Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω} = {ω | ε ≤ ∑ i : Fin n, ξ i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hdiv : ε / (n : ℝ) = 2 * B * t / (3 * (n : ℝ)) + Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) := by
      have hsq : Real.sqrt (2 * (n : ℝ) * σ ^ 2 * t) / (n : ℝ) =
          Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) := by
        have h1 : (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn_pos.le).symm
        calc
          Real.sqrt (2 * (n : ℝ) * σ ^ 2 * t) / (n : ℝ)
              = Real.sqrt (2 * (n : ℝ) * σ ^ 2 * t) / Real.sqrt ((n : ℝ) ^ 2) := by rw [← h1]
          _ = Real.sqrt (2 * (n : ℝ) * σ ^ 2 * t / (n : ℝ) ^ 2) :=
              (Real.sqrt_div (by positivity) ((n : ℝ) ^ 2)).symm
          _ = Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) := by
              congr 1
              field_simp [hn_pos.ne']
      dsimp only [ε]
      rw [add_div, hsq]
      congr 1
      ring
    rw [← hdiv, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)]
  rw [hev]
  have hL2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (ξ i) 2 μ := fun i _ ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable B (by simpa using hbdd i)
  set v : ℝ := ∑ i : Fin n, ∫ ω, ξ i ω ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (ξ i ω)
  have hv_le : v ≤ (n : ℝ) * σ ^ 2 := by
    calc
      v ≤ ∑ _i : Fin n, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvar i
      _ = (n : ℝ) * σ ^ 2 := by simp
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · rw [hindep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm hε_pos]
    exact Real.exp_nonneg _
  · have hB_pos : 0 < B := by
      rcases hB.eq_or_lt with rfl | hB_pos
      · exfalso
        have hzero : v = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hae : (fun ω ↦ ξ i ω ^ 2) =ᵐ[μ] 0 := by
            filter_upwards [hbdd i] with ω hω
            have h0 : ξ i ω = 0 := abs_nonpos_iff.mp hω
            simp [h0]
          simpa using integral_congr_ae hae
        linarith
      · exact hB_pos
    have hup : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ, ξ i ω ≤ B := fun i _ ↦ by
      filter_upwards [hbdd i] with ω hω using (le_abs_self _).trans hω
    calc
      μ.real {ω | ε ≤ ∑ i : Fin n, ξ i ω}
          ≤ Real.exp (-(v / B ^ 2) * bennettRate (B * ε / v)) :=
        hindep.measureReal_sum_ge_le_exp_bennettRate hL2 (fun i _ ↦ hmean i) hup hB_pos hv_pos
          hε_pos.le
      _ ≤ Real.exp (-ε ^ 2 / (2 * (v + B * ε / 3))) :=
        exp_neg_bennettRate_le_exp_neg_bernstein hB_pos hv_pos hε_pos.le
      _ ≤ Real.exp (-t) := by
        refine Real.exp_le_exp.mpr ?_
        have hden : 0 < 2 * (v + B * ε / 3) := by positivity
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
        have hsq : Real.sqrt (2 * (n : ℝ) * σ ^ 2 * t) ^ 2 = 2 * (n : ℝ) * σ ^ 2 * t :=
          Real.sq_sqrt (by positivity)
        have hrt_nn : 0 ≤ B * t * Real.sqrt (2 * (n : ℝ) * σ ^ 2 * t) := by positivity
        dsimp only [ε]
        nlinarith

/-- **Bernstein's inequality (Theorem 2.1)**: for mutually independent centered real random
variables `ξ₁, …, ξₙ` with `𝔼[ξᵢ²] ≤ σ²` and `|ξᵢ| ≤ B` a.s. (`0 ≤ B`), the sample average
exceeds `2 B t / (3 n) + √(2 σ² t / n)` with probability at most `exp (-t)` for all `t ≥ 0`. -/
theorem bernstein_avg_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ξ : Fin n → Ω → ℝ}
    (hindep : iIndepFun ξ μ) (hmeas : ∀ i, AEMeasurable (ξ i) μ)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0) {σ B : ℝ} (hB : 0 ≤ B)
    (hvar : ∀ i, ∫ ω, ξ i ω ^ 2 ∂μ ≤ σ ^ 2) (hbdd : ∀ i, ∀ᵐ ω ∂μ, |ξ i ω| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * B * t / (3 * (n : ℝ)) + Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) <
        (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω} ≤ Real.exp (-t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.exp_nonneg]
  by_cases hBσ : 0 < B ∨ σ ≠ 0
  · have hsub : {ω | 2 * B * t / (3 * (n : ℝ)) + Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) <
        (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω} ⊆
        {ω | 2 * B * t / (3 * (n : ℝ)) + Real.sqrt (2 * σ ^ 2 * t / (n : ℝ)) ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω} := fun _ hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    exact (measureReal_mono hsub).trans
      (bernstein_avg_ge_tail hn hindep hmeas hmean hB hBσ hvar hbdd ht)
  · push Not at hBσ
    have hB0 : B = 0 := le_antisymm hBσ.1 hB
    rcases hBσ with ⟨_, rfl⟩
    subst hB0
    have hae : ∀ᵐ ω ∂μ, ∑ i : Fin n, ξ i ω = 0 := by
      filter_upwards [(Filter.eventually_all.mpr hbdd)] with ω hω
      exact Finset.sum_eq_zero fun i _ ↦ abs_nonpos_iff.mp (hω i)
    have hnull : μ {ω | (0 : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      intro hsum
      simp [hsum] at hω
    simp [measureReal_def, hnull, Real.exp_nonneg]

/-! ### Theorem 2.2 & Corollary 2.3: Complex Hanson–Wright Inequalities -/

private lemma ofReal_integral_exp_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ) :
    ENNReal.ofReal (∫ ω, Real.exp (f ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma integrable_and_integral_exp_of_lintegral_le_local {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEMeasurable (fun ω ↦ Real.exp (f ω)) μ)
    (hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω)) ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ Real.exp (f ω)) μ ∧ ∫ ω, Real.exp (f ω) ∂μ ≤ C := by
  have hint : Integrable (fun ω ↦ Real.exp (f ω)) μ := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp (ofReal_integral_exp_local hint ▸ hle)⟩

private lemma fac_bound_three_fourths : ∀ p : ℕ,
    (1 : ℝ) / ((2 * p + 2).factorial : ℝ) + 1 / ((2 * p + 3).factorial : ℝ) +
      (if p = 0 then 0 else 1 / (4 * ((2 * p + 1).factorial : ℝ))) ≤
      (3 / 4 : ℝ) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2)
  | 0 => by norm_num [Nat.factorial]
  | 1 => by norm_num [Nat.factorial]
  | p + 2 => by
    have hp2 : p + 2 ≠ 0 := by omega
    simp only [hp2, ↓reduceIte]
    set q : ℕ := p + 3
    have hq : 3 ≤ q := by omega
    have hind : ∀ m : ℕ, 3 ≤ m →
        4 ^ m * (m.factorial) ^ 2 ≤ 3 ^ m * (2 * m - 1).factorial := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num [Nat.factorial]
      | succ k hk ih =>
        have hstep : 4 * (k + 1) ^ 2 ≤ 3 * ((2 * k + 1) * (2 * k)) := by nlinarith
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have hfac2 : (2 * k).factorial = 2 * k * (2 * k - 1).factorial :=
          (Nat.mul_factorial_pred (show 2 * k ≠ 0 by omega)).symm
        have rhs_eq : 3 ^ (k + 1) * (2 * (k + 1) - 1).factorial =
            3 ^ k * 3 * ((2 * k + 1) * (2 * k * (2 * k - 1).factorial)) := by
          rw [pow_succ, h1, Nat.factorial_succ, hfac2]
        rw [pow_succ, Nat.factorial_succ, rhs_eq]
        calc
          4 ^ k * 4 * ((k + 1) * k.factorial) ^ 2
              = (4 ^ k * k.factorial ^ 2) * (4 * (k + 1) ^ 2) := by ring
          _ ≤ (3 ^ k * (2 * k - 1).factorial) * (3 * ((2 * k + 1) * (2 * k))) :=
              Nat.mul_le_mul ih hstep
          _ = 3 ^ k * 3 * ((2 * k + 1) * (2 * k * (2 * k - 1).factorial)) := by ring
    have hq_nat := hind q hq
    have hq_real : (4 : ℝ) ^ q * ((q.factorial : ℝ) ^ 2) ≤
        (3 : ℝ) ^ q * ((2 * q - 1).factorial : ℝ) := by exact_mod_cast hq_nat
    have hsub1 : (1 : ℝ) / ((2 * q).factorial : ℝ) + 1 / ((2 * q + 1).factorial : ℝ) +
        1 / (4 * ((2 * q - 1).factorial : ℝ)) ≤ 1 / ((2 * q - 1).factorial : ℝ) := by
      have hf1 : (6 : ℝ) * ((2 * q - 1).factorial : ℝ) ≤ ((2 * q).factorial : ℝ) := by
        have h2q : 2 * q = (2 * q - 1) + 1 := by omega
        rw [h2q, Nat.factorial_succ]
        push_cast
        have : (6 : ℝ) ≤ (2 * q - 1 : ℕ) + 1 := by exact_mod_cast (show 6 ≤ 2 * q by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 * q - 1).factorial]
      have hf2 : (6 : ℝ) * ((2 * q - 1).factorial : ℝ) ≤ ((2 * q + 1).factorial : ℝ) :=
        hf1.trans (by exact_mod_cast Nat.factorial_le (by omega))
      have hdpos : (0 : ℝ) < ((2 * q - 1).factorial : ℝ) := by positivity
      have hle1 : (1 : ℝ) / ((2 * q).factorial : ℝ) ≤ 1 / (6 * ((2 * q - 1).factorial : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hf1
      have hle2 : (1 : ℝ) / ((2 * q + 1).factorial : ℝ) ≤ 1 / (6 * ((2 * q - 1).factorial : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hf2
      linarith [show (1 : ℝ) / (6 * ((2 * q - 1).factorial : ℝ)) +
          1 / (6 * ((2 * q - 1).factorial : ℝ)) + 1 / (4 * ((2 * q - 1).factorial : ℝ)) =
          (7 / 12 : ℝ) * (1 / ((2 * q - 1).factorial : ℝ)) by ring,
        show (0 : ℝ) ≤ 1 / ((2 * q - 1).factorial : ℝ) by positivity]
    have hsub2 : (1 : ℝ) / ((2 * q - 1).factorial : ℝ) ≤
        (3 / 4 : ℝ) ^ q / ((q.factorial : ℝ) ^ 2) := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have he1 : 2 * (p + 2) + 2 = 2 * q := by omega
    have he2 : 2 * (p + 2) + 3 = 2 * q + 1 := by omega
    have he3 : 2 * (p + 2) + 1 = 2 * q - 1 := by omega
    rw [he1, he2, he3]
    exact hsub1.trans hsub2

private lemma summable_even_bessel (u : ℝ) :
    Summable fun p : ℕ ↦ ((3 / 4 : ℝ) * u ^ 2) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2) := by
  have hu2 : 0 ≤ (3 / 4 : ℝ) * u ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u)
  have hexp : Summable fun n : ℕ ↦ ((3 / 4 : ℝ) * u ^ 2) ^ n / (n.factorial : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp ((3 / 4 : ℝ) * u ^ 2)).summable
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
    ((summable_nat_add_iff 1).mpr hexp)
  exact div_le_div_of_nonneg_left (pow_nonneg hu2 _) (by positivity) (by
    rw [sq]
    have h1 : (1 : ℝ) ≤ ((p + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (p + 1)
    nlinarith)

private lemma exp_sub_one_sub_le_tsum_even (u : ℝ) :
    Real.exp u - 1 - u ≤
      ∑' p : ℕ, ((3 / 4 : ℝ) * u ^ 2) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2) := by
  have hu2 : 0 ≤ (3 / 4 : ℝ) * u ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u)
  have hsum_bessel := summable_even_bessel u
  rcases le_total u 0 with hu | hu
  · have hneg : Real.exp u - 1 - u ≤ (3 / 4 : ℝ) * u ^ 2 := by
      let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - (Real.exp x - 1 - x)
      have hderiv : ∀ x ≤ (0 : ℝ), HasDerivAt g (x - (Real.exp x - 1)) x := fun x _ ↦ by
        have hd := ((hasDerivAt_pow 2 x).div_const 2).sub
          (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x))
        exact hd.congr_deriv (by ring)
      have hanti : AntitoneOn g (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hderiv x (interior_subset hx)).deriv]
          linarith [Real.add_one_le_exp x])
      have hle := hanti hu (le_rfl : (0 : ℝ) ∈ Iic 0) hu
      dsimp only [g] at hle
      norm_num at hle
      nlinarith
    refine hneg.trans ?_
    have h0 : ((3 / 4 : ℝ) * u ^ 2) ^ (0 + 1) / (((0 + 1).factorial : ℝ) ^ 2) =
        (3 / 4 : ℝ) * u ^ 2 := by norm_num
    exact (le_of_eq h0.symm).trans (hsum_bessel.le_tsum 0 fun _ _ ↦ by positivity)
  · have hs : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ))
        (Real.exp u - (1 + u)) := by
      have h0 : HasSum (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
      simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using (hasSum_nat_add_iff' 2).mpr h0
    have hpart (N : ℕ) : ∑ k ∈ Finset.range (2 * N), u ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        ∑ p ∈ Finset.range (N + 1),
          ((3 / 4 : ℝ) * u ^ 2) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2) := by
      have hpair : ∑ k ∈ Finset.range (2 * N), u ^ (k + 2) / ((k + 2).factorial : ℝ) =
          ∑ p ∈ Finset.range N, (u ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ) +
            u ^ (2 * p + 3) / ((2 * p + 3).factorial : ℝ)) := by
        induction N with
        | zero => simp
        | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      rw [hpair]
      have hamgm (p : ℕ) : u ^ (2 * p + 3) ≤ u ^ (2 * p + 2) + u ^ (2 * p + 4) / 4 := by
        have hsq : 0 ≤ (u ^ (p + 1) - u ^ (p + 2) / 2) ^ 2 := sq_nonneg _
        have he1 : (u ^ (p + 1)) ^ 2 = u ^ (2 * p + 2) := by rw [← pow_mul]; congr 1; omega
        have he2 : u ^ (p + 1) * u ^ (p + 2) = u ^ (2 * p + 3) := by rw [← pow_add]; congr 1; omega
        have he3 : (u ^ (p + 2)) ^ 2 = u ^ (2 * p + 4) := by rw [← pow_mul]; congr 1; omega
        nlinarith
      calc
        ∑ p ∈ Finset.range N, (u ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ) +
            u ^ (2 * p + 3) / ((2 * p + 3).factorial : ℝ))
            ≤ ∑ p ∈ Finset.range N,
                ((1 / ((2 * p + 2).factorial : ℝ) + 1 / ((2 * p + 3).factorial : ℝ)) *
                  u ^ (2 * p + 2) +
                (1 / (4 * ((2 * p + 3).factorial : ℝ))) * u ^ (2 * p + 4)) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hdiv := div_le_div_of_nonneg_right (hamgm p)
                (by positivity : (0 : ℝ) ≤ ((2 * p + 3).factorial : ℝ))
              linarith [show (u ^ (2 * p + 2) + u ^ (2 * p + 4) / 4) /
                  ((2 * p + 3).factorial : ℝ) =
                (1 / ((2 * p + 3).factorial : ℝ)) * u ^ (2 * p + 2) +
                  (1 / (4 * ((2 * p + 3).factorial : ℝ))) * u ^ (2 * p + 4) by ring,
                show u ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ) =
                  (1 / ((2 * p + 2).factorial : ℝ)) * u ^ (2 * p + 2) by ring]
        _ ≤ ∑ p ∈ Finset.range (N + 1),
              (1 / ((2 * p + 2).factorial : ℝ) + 1 / ((2 * p + 3).factorial : ℝ) +
                (if p = 0 then 0 else 1 / (4 * ((2 * p + 1).factorial : ℝ)))) *
                u ^ (2 * p + 2) := by
              rw [Finset.sum_add_distrib]
              have hshift : (∑ p ∈ Finset.range N,
                  (1 / (4 * ((2 * p + 3).factorial : ℝ))) * u ^ (2 * p + 4)) =
                  ∑ p ∈ Finset.range (N + 1),
                    (if p = 0 then 0 else 1 / (4 * ((2 * p + 1).factorial : ℝ))) *
                      u ^ (2 * p + 2) := by
                rw [Finset.sum_range_succ']
                simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
                  and_false]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                congr 2
              have hpad : (∑ p ∈ Finset.range N,
                  (1 / ((2 * p + 2).factorial : ℝ) + 1 / ((2 * p + 3).factorial : ℝ)) *
                    u ^ (2 * p + 2)) ≤
                  ∑ p ∈ Finset.range (N + 1),
                    (1 / ((2 * p + 2).factorial : ℝ) + 1 / ((2 * p + 3).factorial : ℝ)) *
                      u ^ (2 * p + 2) := by
                rw [Finset.sum_range_succ]
                linarith [show (0 : ℝ) ≤ (1 / ((2 * N + 2).factorial : ℝ) +
                    1 / ((2 * N + 3).factorial : ℝ)) * u ^ (2 * N + 2) by positivity]
              rw [hshift]
              refine (add_le_add_left hpad _).trans_eq ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ ∑ p ∈ Finset.range (N + 1),
              ((3 / 4 : ℝ) * u ^ 2) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hpow : u ^ (2 * p + 2) = (u ^ 2) ^ (p + 1) := by rw [← pow_mul]; congr 1
              rw [hpow, mul_pow, mul_div_right_comm]
              exact mul_le_mul_of_nonneg_right (fac_bound_three_fourths p) (by positivity)
    have htend : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), u ^ (k + 2) / ((k + 2).factorial : ℝ))
        atTop (𝓝 (Real.exp u - (1 + u))) :=
      hs.tendsto_sum_nat.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), u ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        ∑' p : ℕ, ((3 / 4 : ℝ) * u ^ 2) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2) := fun N ↦
      (hpart N).trans (hsum_bessel.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity)
    linarith [le_of_tendsto htend (Filter.Eventually.of_forall hbound)]

/-- Moment-generating function bound for `Re(conj(w) * Z)` of a centered complex random variable `Z`
satisfying the Bernstein even-moment condition `𝔼[‖Z‖^{2p}] ≤ p! B^{2p-2} σ² / 2` (`p ≥ 1`). -/
theorem integrable_and_mgf_re_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℂ} (hZm : AEMeasurable Z μ)
    (hmean : ∫ ω, Z ω ∂μ = 0) {B σ : ℝ} (hB : 0 < B)
    (hint : ∀ p : ℕ, 1 ≤ p → Integrable (fun ω ↦ ‖Z ω‖ ^ (2 * p)) μ)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      ∫ ω, ‖Z ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ ^ 2 / 2)
    (w : ℂ) :
    Integrable (fun ω ↦ Real.exp (Complex.re (star w * Z ω))) μ ∧
      ∫ ω, Real.exp (Complex.re (star w * Z ω)) ∂μ ≤
        (1 + (σ ^ 2 / (4 * B ^ 2)) * (Real.exp ((3 / 4 : ℝ) * B ^ 2 * ‖w‖ ^ 2) - 1)) ^ 2 := by
  set X : Ω → ℝ := fun ω ↦ Complex.re (star w * Z ω)
  have hXm : AEMeasurable X μ :=
    Complex.continuous_re.measurable.comp_aemeasurable (hZm.const_mul (star w))
  have hZ_int : Integrable Z μ := by
    have hL2 : MemLp Z 2 μ := (memLp_two_iff_integrable_sq_norm hZm.aestronglyMeasurable).mpr
      (by simpa using hint 1 le_rfl)
    exact hL2.integrable one_le_two
  have hX_int : Integrable X μ := Complex.reCLM.integrable_comp (hZ_int.const_mul (star w))
  have hX_mean : ∫ ω, X ω ∂μ = 0 := by
    change ∫ ω, Complex.reCLM (star w * Z ω) ∂μ = 0
    rw [Complex.reCLM.integral_comp_comm (hZ_int.const_mul (star w)), integral_const_mul, hmean,
      mul_zero, map_zero]
  have hX_abs (ω : Ω) : |X ω| ≤ ‖w‖ * ‖Z ω‖ :=
    (Complex.abs_re_le_norm (star w * Z ω)).trans_eq (by rw [norm_mul, norm_star])
  set C : ℝ := (σ ^ 2 / (2 * B ^ 2)) * (Real.exp ((3 / 4 : ℝ) * B ^ 2 * ‖w‖ ^ 2) - 1)
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  let g : ℕ → Ω → ℝ≥0∞ := fun p ω ↦
    ENNReal.ofReal (((3 / 4 : ℝ) * X ω ^ 2) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2))
  have hg_meas (p : ℕ) : AEMeasurable (g p) μ :=
    ((((hXm.pow_const 2).const_mul (3 / 4 : ℝ)).pow_const (p + 1)).div_const _).ennreal_ofReal
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (X ω) - 1 - X ω) ≤ ∑' p : ℕ, g p ω := by
    refine (ENNReal.ofReal_le_ofReal (exp_sub_one_sub_le_tsum_even (X ω))).trans_eq ?_
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_even_bessel (X ω))
  have hterm_le (p : ℕ) : ∫⁻ ω, g p ω ∂μ ≤
      ENNReal.ofReal ((σ ^ 2 / (2 * B ^ 2)) *
        (((3 / 4 : ℝ) * B ^ 2 * ‖w‖ ^ 2) ^ (p + 1) / ((p + 1).factorial : ℝ))) := by
    set c : ℝ := (3 / 4 : ℝ) ^ (p + 1) / (((p + 1).factorial : ℝ) ^ 2)
    have hpow_le (ω : Ω) : (X ω ^ 2) ^ (p + 1) ≤ ‖w‖ ^ (2 * (p + 1)) * ‖Z ω‖ ^ (2 * (p + 1)) := by
      have h1 : |X ω| ^ (2 * (p + 1)) ≤ (‖w‖ * ‖Z ω‖) ^ (2 * (p + 1)) :=
        pow_le_pow_left₀ (abs_nonneg _) (hX_abs ω) _
      rwa [pow_mul, sq_abs, mul_pow] at h1
    have hf_int : Integrable (fun ω ↦ c * (X ω ^ 2) ^ (p + 1)) μ := by
      refine Integrable.mono'
        (((hint (p + 1) (by omega)).const_mul (‖w‖ ^ (2 * (p + 1)))).const_mul c)
        (((hXm.pow_const 2).pow_const (p + 1)).const_mul c).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ c * (X ω ^ 2) ^ (p + 1))]
      exact mul_le_mul_of_nonneg_left (hpow_le ω) (by positivity)
    have hlin_eq : ∫⁻ ω, g p ω ∂μ = ENNReal.ofReal (∫ ω, c * (X ω ^ 2) ^ (p + 1) ∂μ) := by
      refine (lintegral_congr fun ω ↦ ?_).trans
        (ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ by positivity)).symm
      dsimp only [g, c]
      congr 1
      rw [mul_pow]
      ring
    rw [hlin_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_le : ∫ ω, c * (X ω ^ 2) ^ (p + 1) ∂μ ≤
        c * ‖w‖ ^ (2 * (p + 1)) * ∫ ω, ‖Z ω‖ ^ (2 * (p + 1)) ∂μ := by
      rw [integral_const_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← integral_const_mul]
      have hx_int : Integrable (fun ω ↦ (X ω ^ 2) ^ (p + 1)) μ := by
        refine (hf_int.const_mul c⁻¹).congr (.of_forall fun ω ↦ ?_)
        have hc_ne : c ≠ 0 := by dsimp [c]; positivity
        dsimp
        field_simp [hc_ne]
      exact integral_mono hx_int ((hint (p + 1) (by omega)).const_mul _) hpow_le
    refine hint_le.trans ?_
    refine (mul_le_mul_of_nonneg_left (hmom (p + 1) (by omega)) (by positivity)).trans_eq ?_
    have hb_exp : 2 * (p + 1) - 2 = 2 * p := by omega
    have hfac_ne : ((p + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [hb_exp]
    dsimp only [c]
    have hB_pow : B ^ (2 * p) * B ^ 2 = (B ^ 2) ^ (p + 1) := by
      rw [← pow_add, ← pow_mul]
      congr 1
    have hw_pow : ‖w‖ ^ (2 * (p + 1)) = (‖w‖ ^ 2) ^ (p + 1) := pow_mul ‖w‖ 2 (p + 1)
    rw [hw_pow]
    field_simp [hB.ne', hfac_ne]
    linear_combination (3 : ℝ) ^ (p + 1) * (‖w‖ ^ 2) ^ (p + 1) * σ ^ 2 *
      ((p + 1).factorial : ℝ) * (-hB_pow)
  have hsum_rhs : HasSum (fun p : ℕ ↦ (σ ^ 2 / (2 * B ^ 2)) *
      (((3 / 4 : ℝ) * B ^ 2 * ‖w‖ ^ 2) ^ (p + 1) / ((p + 1).factorial : ℝ))) C := by
    set u : ℝ := (3 / 4 : ℝ) * B ^ 2 * ‖w‖ ^ 2
    have hu_exp : HasSum (fun k : ℕ ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp u - 1) := by
      have h0 : HasSum (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
      simpa [Finset.sum_range_one, Nat.factorial] using (hasSum_nat_add_iff' 1).mpr h0
    exact hu_exp.mul_left (σ ^ 2 / (2 * B ^ 2))
  have hlin_phi : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω) - 1 - X ω) ∂μ ≤ ENNReal.ofReal C := by
    calc
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω) - 1 - X ω) ∂μ
          ≤ ∫⁻ ω, ∑' p : ℕ, g p ω ∂μ := lintegral_mono hpt
      _ = ∑' p : ℕ, ∫⁻ ω, g p ω ∂μ := lintegral_tsum hg_meas
      _ ≤ ∑' p : ℕ, ENNReal.ofReal ((σ ^ 2 / (2 * B ^ 2)) *
            (((3 / 4 : ℝ) * B ^ 2 * ‖w‖ ^ 2) ^ (p + 1) / ((p + 1).factorial : ℝ))) :=
          tsum_le_tsum hterm_le
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_rhs.summable,
            hsum_rhs.tsum_eq]
  have hphi_nn (ω : Ω) : 0 ≤ Real.exp (X ω) - 1 - X ω := by
    linarith [Real.add_one_le_exp (X ω)]
  have hphi_int : Integrable (fun ω ↦ Real.exp (X ω) - 1 - X ω) μ :=
    ⟨((hXm.exp.sub aemeasurable_const).sub hXm).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall hphi_nn)]
      exact hlin_phi.trans_lt ENNReal.ofReal_lt_top⟩
  have hphi_le : ∫ ω, (Real.exp (X ω) - 1 - X ω) ∂μ ≤ C :=
    (ENNReal.ofReal_le_ofReal_iff hC_nn).mp
      (ofReal_integral_eq_lintegral_ofReal hphi_int (.of_forall hphi_nn) ▸ hlin_phi)
  have h1X_int : Integrable (fun ω ↦ 1 + X ω) μ := (integrable_const (1 : ℝ)).add hX_int
  have hexp_int : Integrable (fun ω ↦ Real.exp (X ω)) μ :=
    (hphi_int.add h1X_int).congr (.of_forall fun _ ↦ by dsimp; ring)
  refine ⟨hexp_int, ?_⟩
  have hexp_eq : ∫ ω, Real.exp (X ω) ∂μ = 1 + ∫ ω, (Real.exp (X ω) - 1 - X ω) ∂μ := by
    have h1 : (fun ω ↦ Real.exp (X ω)) =
        fun ω ↦ (Real.exp (X ω) - 1 - X ω) + (1 + X ω) := funext fun _ ↦ by ring
    rw [h1, integral_add hphi_int h1X_int, integral_add (integrable_const (1 : ℝ)) hX_int,
      integral_const, probReal_univ, one_smul, hX_mean]
    ring
  rw [hexp_eq]
  set E : ℝ := Real.exp ((3 / 4 : ℝ) * B ^ 2 * ‖w‖ ^ 2) - 1
  have htwo : C = 2 * ((σ ^ 2 / (4 * B ^ 2)) * E) := by dsimp [C, E]; ring
  have hsq_nn : 0 ≤ ((σ ^ 2 / (4 * B ^ 2)) * E) ^ 2 := sq_nonneg _
  linarith

/-- Two-sided sub-gamma MGF bound for the centered squared norm `‖Z‖² - 𝔼[‖Z‖²]` under the
Bernstein even-moment condition `𝔼[‖Z‖^{2p}] ≤ p! B^{2p-2} σ² / 2` (`p ≥ 1`). -/
theorem hasTwoSidedSubGammaMGF_norm_sq_sub_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℂ} (hZm : AEMeasurable Z μ)
    {B σ : ℝ} (hB : 0 < B) (hσ : 0 ≤ σ)
    (hint : ∀ p : ℕ, 1 ≤ p → Integrable (fun ω ↦ ‖Z ω‖ ^ (2 * p)) μ)
    (hmom : ∀ p : ℕ, 1 ≤ p →
      ∫ ω, ‖Z ω‖ ^ (2 * p) ∂μ ≤ (p.factorial : ℝ) * B ^ (2 * p - 2) * σ ^ 2 / 2) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ‖Z ω‖ ^ 2 - ∫ ω', ‖Z ω'‖ ^ 2 ∂μ)
      (2 * Real.toNNReal B ^ 2 * Real.toNNReal σ ^ 2) (Real.toNNReal B ^ 2) μ := by
  set Y : Ω → ℝ := fun ω ↦ ‖Z ω‖ ^ 2
  set m₂ : ℝ := ∫ ω, Y ω ∂μ
  have hm₂_nn : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hYm : AEMeasurable Y μ := (hZm.norm).pow_const 2
  have hY_int : Integrable Y μ := by simpa [Y] using hint 1 le_rfl
  have hYp_int (k : ℕ) : Integrable (fun ω ↦ Y ω ^ (k + 2)) μ := by
    simpa only [Y, ← pow_mul] using hint (k + 2) (by omega)
  have hjensen (k : ℕ) : m₂ ^ (k + 2) ≤ ∫ ω, Y ω ^ (k + 2) ∂μ :=
    (convexOn_pow (k + 2)).map_integral_le ((continuous_pow (k + 2)).continuousOn) isClosed_Ici
      (.of_forall fun _ ↦ sq_nonneg _) hY_int (hYp_int k)
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have hmain {s : ℝ} (hcs : ((Real.toNNReal B ^ 2 : ℝ≥0) : ℝ) * |s| < 1) :
      Integrable (fun ω ↦ Real.exp (s * (Y ω - m₂))) μ ∧
        mgf (fun ω ↦ Y ω - m₂) μ s ≤
          Real.exp (((2 * Real.toNNReal B ^ 2 * Real.toNNReal σ ^ 2 : ℝ≥0) : ℝ) * s ^ 2 /
            (2 * (1 - ((Real.toNNReal B ^ 2 : ℝ≥0) : ℝ) * |s|))) := by
    have hBs : B ^ 2 * |s| < 1 := by
      push_cast at hcs
      rwa [Real.coe_toNNReal B hB.le] at hcs
    set W : Ω → ℝ := fun ω ↦ s * (Y ω - m₂)
    have hWm : AEMeasurable W μ := (hYm.sub_const m₂).const_mul s
    have hW_int : Integrable W μ := (hY_int.sub (integrable_const m₂)).const_mul s
    have hW_mean : ∫ ω, W ω ∂μ = 0 := by
      simp [W, m₂, integral_const_mul, integral_sub hY_int (integrable_const m₂)]
    have hexp_abs (x : ℝ) : Real.exp x - 1 - x ≤ Real.exp |x| - 1 - |x| := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx]
        let ψ : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
        have hψ : ∀ u ≥ (0 : ℝ), HasDerivAt ψ (Real.exp u + Real.exp (-u) - 2) u := fun u _ ↦ by
          have hd := ((Real.hasDerivAt_exp u).sub
            ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).sub
            ((hasDerivAt_id u).const_mul 2)
          exact hd.congr_deriv (by ring)
        have hmono : MonotoneOn ψ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u hu ↦ (hψ u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hψ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            rw [(hψ u (interior_subset hu)).deriv]
            have hp := Real.exp_pos u
            rw [Real.exp_neg]
            have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
            have hdiv : 2 ≤ Real.exp u + (Real.exp u)⁻¹ := by
              field_simp [hp.ne']
              nlinarith
            linarith)
        have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) (neg_nonneg.mpr hx) (neg_nonneg.mpr hx)
        dsimp only [ψ] at h0
        simp only [neg_neg, neg_zero, Real.exp_zero, sub_self, mul_zero] at h0
        linarith
    set C : ℝ := B ^ 2 * σ ^ 2 * s ^ 2 / (1 - B ^ 2 * |s|)
    have hC_nn : 0 ≤ C := div_nonneg (by positivity) (sub_pos.mpr hBs).le
    let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (‖W ω‖ ^ (k + 2) / ((k + 2).factorial : ℝ))
    have hg_meas (k : ℕ) : AEMeasurable (g k) μ :=
      (((hWm.norm).pow_const (k + 2)).div_const _).ennreal_ofReal
    have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (W ω) - 1 - W ω) ≤ ∑' k : ℕ, g k ω := by
      have hs : HasSum (fun k : ℕ ↦ ‖W ω‖ ^ (k + 2) / ((k + 2).factorial : ℝ))
          (Real.exp ‖W ω‖ - (1 + ‖W ω‖)) := by
        have h0 : HasSum (fun k : ℕ ↦ ‖W ω‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖W ω‖) := by
          simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖W ω‖
        simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using (hasSum_nat_add_iff' 2).mpr h0
      refine (ENNReal.ofReal_le_ofReal ((hexp_abs (W ω)).trans_eq ?_)).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable)
      have hts := hs.tsum_eq
      rw [← Real.norm_eq_abs]
      linarith
    have hterm_le (k : ℕ) : ∫⁻ ω, g k ω ∂μ ≤
        ENNReal.ofReal (B ^ 2 * σ ^ 2 * s ^ 2 * (B ^ 2 * |s|) ^ k) := by
      have habs_sub (ω : Ω) : |Y ω - m₂| ^ (k + 2) ≤ Y ω ^ (k + 2) + m₂ ^ (k + 2) := by
        have hmax : |Y ω - m₂| ≤ max (Y ω) m₂ := by
          rw [abs_le]
          exact ⟨by linarith [sq_nonneg ‖Z ω‖, le_max_right (Y ω) m₂],
            by linarith [hm₂_nn, le_max_left (Y ω) m₂]⟩
        calc
          |Y ω - m₂| ^ (k + 2) ≤ (max (Y ω) m₂) ^ (k + 2) :=
            pow_le_pow_left₀ (abs_nonneg _) hmax _
          _ ≤ Y ω ^ (k + 2) + m₂ ^ (k + 2) := by
            rcases le_total (Y ω) m₂ with hle | hle
            · rw [max_eq_right hle]; linarith [pow_nonneg (sq_nonneg ‖Z ω‖) (k + 2)]
            · rw [max_eq_left hle]; linarith [pow_nonneg hm₂_nn (k + 2)]
      set c : ℝ := |s| ^ (k + 2) / ((k + 2).factorial : ℝ)
      have hdom_int : Integrable (fun ω ↦ c * (Y ω ^ (k + 2) + m₂ ^ (k + 2))) μ :=
        ((hYp_int k).add (integrable_const (m₂ ^ (k + 2)))).const_mul c
      have hpt_dom (ω : Ω) : ‖W ω‖ ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
          c * (Y ω ^ (k + 2) + m₂ ^ (k + 2)) := by
        rw [Real.norm_eq_abs]
        dsimp only [W, c]
        rw [abs_mul, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
        exact mul_le_mul_of_nonneg_left (habs_sub ω) (by positivity)
      have hf_int : Integrable (fun ω ↦ ‖W ω‖ ^ (k + 2) / ((k + 2).factorial : ℝ)) μ :=
        Integrable.mono' hdom_int
          (((hWm.norm).pow_const (k + 2)).div_const _).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact hpt_dom ω)
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hint_le : ∫ ω, ‖W ω‖ ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ ≤
          c * (2 * ∫ ω, Y ω ^ (k + 2) ∂μ) := by
        calc
          ∫ ω, ‖W ω‖ ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ
              ≤ ∫ ω, c * (Y ω ^ (k + 2) + m₂ ^ (k + 2)) ∂μ := integral_mono hf_int hdom_int hpt_dom
          _ = c * ((∫ ω, Y ω ^ (k + 2) ∂μ) + m₂ ^ (k + 2)) := by
                rw [integral_const_mul, integral_add (hYp_int k) (integrable_const _),
                  integral_const, probReal_univ, one_smul]
          _ ≤ c * (2 * ∫ ω, Y ω ^ (k + 2) ∂μ) :=
                mul_le_mul_of_nonneg_left (by linarith [hjensen k]) (by positivity)
      refine hint_le.trans ?_
      have hmom_k : ∫ ω, Y ω ^ (k + 2) ∂μ ≤
          ((k + 2).factorial : ℝ) * B ^ (2 * k + 2) * σ ^ 2 / 2 := by
        simpa only [Y, ← pow_mul, show 2 * (k + 2) - 2 = 2 * k + 2 by omega] using
          hmom (k + 2) (by omega)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom_k zero_le_two)
        (by positivity)).trans_eq ?_
      have hfac_ne : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
      dsimp only [c]
      rw [show |s| ^ (k + 2) = s ^ 2 * |s| ^ k by rw [pow_add, sq_abs, mul_comm],
        show B ^ (2 * k + 2) = B ^ 2 * (B ^ 2) ^ k by rw [pow_add, pow_mul, mul_comm]]
      field_simp [hfac_ne]
      rw [mul_pow]
      ring
    have hgeom : HasSum (fun k : ℕ ↦ B ^ 2 * σ ^ 2 * s ^ 2 * (B ^ 2 * |s|) ^ k) C :=
      (hasSum_geometric_of_lt_one (by positivity) hBs).mul_left (B ^ 2 * σ ^ 2 * s ^ 2)
    have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp (W ω) - 1 - W ω) ∂μ ≤ ENNReal.ofReal C := by
      calc
        ∫⁻ ω, ENNReal.ofReal (Real.exp (W ω) - 1 - W ω) ∂μ
            ≤ ∫⁻ ω, ∑' k : ℕ, g k ω ∂μ := lintegral_mono hpt
        _ = ∑' k : ℕ, ∫⁻ ω, g k ω ∂μ := lintegral_tsum hg_meas
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (B ^ 2 * σ ^ 2 * s ^ 2 * (B ^ 2 * |s|) ^ k) :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal C := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable,
              hgeom.tsum_eq]
    have hphi_nn (ω : Ω) : 0 ≤ Real.exp (W ω) - 1 - W ω := by
      linarith [Real.add_one_le_exp (W ω)]
    have hphi_int : Integrable (fun ω ↦ Real.exp (W ω) - 1 - W ω) μ :=
      ⟨((hWm.exp.sub aemeasurable_const).sub hWm).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (.of_forall hphi_nn)]
        exact hlin.trans_lt ENNReal.ofReal_lt_top⟩
    have hphi_le : ∫ ω, (Real.exp (W ω) - 1 - W ω) ∂μ ≤ C :=
      (ENNReal.ofReal_le_ofReal_iff hC_nn).mp
        (ofReal_integral_eq_lintegral_ofReal hphi_int (.of_forall hphi_nn) ▸ hlin)
    have h1W_int : Integrable (fun ω ↦ 1 + W ω) μ := (integrable_const (1 : ℝ)).add hW_int
    have hexp_int : Integrable (fun ω ↦ Real.exp (W ω)) μ :=
      (hphi_int.add h1W_int).congr (.of_forall fun _ ↦ by dsimp; ring)
    refine ⟨hexp_int, ?_⟩
    have hmgf_eq : mgf (fun ω ↦ Y ω - m₂) μ s = 1 + ∫ ω, (Real.exp (W ω) - 1 - W ω) ∂μ := by
      rw [mgf]
      have h1 : (fun ω ↦ Real.exp (s * (Y ω - m₂))) =
          fun ω ↦ (Real.exp (W ω) - 1 - W ω) + (1 + W ω) := funext fun _ ↦ by dsimp [W]; ring
      rw [h1, integral_add hphi_int h1W_int, integral_add (integrable_const (1 : ℝ)) hW_int,
        integral_const, probReal_univ, one_smul, hW_mean]
      ring
    rw [hmgf_eq]
    refine (add_le_add_right hphi_le 1).trans ?_
    refine (by linarith [Real.add_one_le_exp C] : 1 + C ≤ Real.exp C).trans_eq ?_
    congr 1
    push_cast
    rw [Real.coe_toNNReal B hB.le, Real.coe_toNNReal σ hσ]
    dsimp only [C]
    field_simp [(sub_pos.mpr hBs).ne']
  exact ⟨fun s hcs ↦ (hmain hcs).1, fun s hcs ↦ (hmain hcs).2⟩

/-! ### Lemma 2.4: Complex Matrix Chernoff Inequality -/

private lemma posSemidef_finsetSum_local {m : ℕ} {ι : Type*} {s : Finset ι}
    {f : ι → Matrix (Fin m) (Fin m) ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef :=
  Finset.sum_induction f Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero hf

/-- Every finite sum of positive semidefinite complex matrices is Hermitian. -/
theorem isHermitian_sum_posSemidef {m n : ℕ} {Ω : Type*} {A : Fin n → Ω → Matrix (Fin m) (Fin m) ℂ}
    (hpsd : ∀ i ω, (A i ω).PosSemidef) (ω : Ω) :
    (∑ i : Fin n, A i ω).IsHermitian :=
  (posSemidef_finsetSum_local fun i _ ↦ hpsd i ω).isHermitian

private lemma inner_toEuclideanLin_eq_dotProduct {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m → ℂ) :
    ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℂ = star x ⬝ᵥ M *ᵥ x := by
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma norm_sq_toLp_eq_re_dotProduct {m : ℕ} (x : Fin m → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin m))‖ ^ 2 = RCLike.re (star x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, RCLike.re_eq_complex_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  rw [Complex.sq_norm, Complex.normSq_apply]

private lemma minEigenvalue_smul_one_le {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) :
    hM.minEigenvalue • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ M := by
  rw [Matrix.le_iff]
  have hH : (M - hM.minEigenvalue • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian :=
    hM.sub (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one])
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩
  have h1 := hM.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 x)
  rw [inner_toEuclideanLin_eq_dotProduct, norm_sq_toLp_eq_re_dotProduct] at h1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    map_sub, RCLike.smul_re, sub_nonneg]
  exact h1

private lemma le_maxEigenvalue_smul_one {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) :
    M ≤ hM.maxEigenvalue • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have h := minEigenvalue_smul_one_le hM.neg
  have hneg : hM.neg.minEigenvalue = -hM.maxEigenvalue := hM.minEigenvalue_neg
  rw [hneg, Matrix.le_iff] at h
  rw [Matrix.le_iff]
  convert h using 1
  ext i j
  simp [sub_eq_add_neg, add_comm]

/-- Equivalence between the Loewner bound `M ≤ R • 1` and the spectral bound `λ_max(M) ≤ R` for
Hermitian matrices on nonempty index sets. -/
theorem isHermitian_le_smul_one_iff_maxEigenvalue_le {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) (R : ℝ) :
    M ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ) ↔ hM.maxEigenvalue ≤ R := by
  refine ⟨fun hle ↦ ?_, fun hmax ↦ (le_maxEigenvalue_smul_one hM).trans ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi₀]
    let v : EuclideanSpace ℂ (Fin m) := hM.eigenvectorBasis i₀
    have hv_re : RCLike.re (star v.ofLp ⬝ᵥ v.ofLp) = 1 := by
      rw [← norm_sq_toLp_eq_re_dotProduct, hM.eigenvectorBasis.norm_eq_one i₀, one_pow]
    have hre := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v.ofLp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      show M *ᵥ v.ofLp = (hM.eigenvalues i₀ : ℂ) • v.ofLp from
        hM.mulVec_eigenvectorBasis i₀,
      dotProduct_smul, dotProduct_smul, map_sub, RCLike.smul_re,
      show ((hM.eigenvalues i₀ : ℂ) • (star v.ofLp ⬝ᵥ v.ofLp)) =
        (hM.eigenvalues i₀ : ℝ) • (star v.ofLp ⬝ᵥ v.ofLp) by rfl,
      RCLike.smul_re, hv_re] at hre
    linarith
  · rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hmax)

private lemma norm_le_of_posSemidef_le_smul_one {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM0 : M.PosSemidef) {R : ℝ} (hR : 0 ≤ R)
    (hMR : M ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ)) : ‖M‖ ≤ R := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [show M = 0 from Subsingleton.elim _ _, norm_zero]
    exact hR
  have : NeZero m := ⟨hm.ne'⟩
  rw [hM0.l2_opNorm_eq_maxEigenvalue]
  exact (isHermitian_le_smul_one_iff_maxEigenvalue_le hM0.isHermitian R).mp hMR

private lemma posSemidef_integral_of_posSemidef_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Matrix (Fin m) (Fin m) ℂ}
    (hmeas : AEMeasurable Z μ) (hpsd : ∀ ω, (Z ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hle : ∀ᵐ ω ∂μ, Z ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    (∫ ω, Z ω ∂μ).PosSemidef := by
  have hint : Integrable Z μ := Integrable.of_bound hmeas.aestronglyMeasurable R
    (hle.mono fun ω hω ↦ norm_le_of_posSemidef_le_smul_one (hpsd ω) hR.le hω)
  let T : Matrix (Fin m) (Fin m) ℂ →L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c M ↦ by simp [Matrix.conjTranspose_smul]
      cont := continuous_matrix fun i j ↦ continuous_star.comp (continuous_id.matrix_elem j i) }
  have hH : (∫ ω, Z ω ∂μ).IsHermitian := by
    change T (∫ ω, Z ω ∂μ) = ∫ ω, Z ω ∂μ
    exact (T.integral_comp_comm hint).symm.trans (integral_congr_ae (.of_forall fun ω ↦ (hpsd ω).1))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (star v ⬝ᵥ M *ᵥ v)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := by fun_prop }
  change 0 ≤ L (∫ ω, Z ω ∂μ)
  rw [(L.integral_comp_comm hint).symm]
  exact integral_nonneg fun ω ↦ (hpsd ω).re_dotProduct_nonneg v

/-- The expected sum `∑ i, ∫ ω, A i ω ∂μ` of bounded PSD random matrices is Hermitian. -/
theorem isHermitian_sum_integral_posSemidef {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Fin n → Ω → Matrix (Fin m) (Fin m) ℂ}
    (hmeas : ∀ i, AEMeasurable (A i) μ) (hpsd : ∀ i ω, (A i ω).PosSemidef) {R : ℝ} (hR : 0 < R)
    (hle : ∀ i, ∀ᵐ ω ∂μ, A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    (∑ i : Fin n, ∫ ω, A i ω ∂μ).IsHermitian :=
  (posSemidef_finsetSum_local fun i _ ↦
    posSemidef_integral_of_posSemidef_le (hmeas i) (hpsd i) hR (hle i)).isHermitian

/-- **Matrix Chernoff lower-tail inequality, logarithmic rate (Lemma 2.4a)**: for independent
Hermitian PSD random matrices `A₁, …, Aₙ ∈ ℂ^{m×m}` (`[NeZero m]`) satisfying `Aᵢ ≤ R • I` a.s.
(`0 < R`) and every `t ∈ [0, 1]`,
`ℙ(λ_min(∑ Aᵢ) ≤ (1 - t) μ_min) ≤ m exp (-(μ_min / R) (t + (1 - t) log (1 - t)))`. -/
theorem matrix_chernoff_lambdaMin_le_log {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m]
    {A : Fin n → Ω → Matrix (Fin m) (Fin m) ℂ} (hindep : iIndepFun A μ)
    (hmeas : ∀ i, AEMeasurable (A i) μ) (hpsd : ∀ i ω, (A i ω).PosSemidef)
    {R : ℝ} (hR : 0 < R) (hle : ∀ i, ∀ᵐ ω ∂μ, A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let hMean := isHermitian_sum_integral_posSemidef hmeas hpsd hR hle
    μ.real {ω | (isHermitian_sum_posSemidef hpsd ω).minEigenvalue ≤ (1 - t) * hMean.minEigenvalue} ≤
      (m : ℝ) * Real.exp (-(hMean.minEigenvalue / R) * (t + (1 - t) * Real.log (1 - t))) := by
  intro hMean
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ ω, 0 ≤ A i ω :=
    fun i _ ω ↦ Matrix.nonneg_iff_posSemidef.mpr (hpsd i ω)
  have hle' : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ,
      A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ) := fun i _ ↦ hle i
  have hμ_lo : hMean.minEigenvalue • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ ∑ i : Fin n, ∫ ω, A i ω ∂μ :=
    minEigenvalue_smul_one_le hMean
  rcases ht.2.lt_or_eq with ht1 | rfl
  · have hstep := Matrix.probReal_minEigenvalue_sum_le_exp_bennettRate (s := Finset.univ)
      hindep hmeas hR hnonneg hle' hμ_lo ht.1 ht1
    simpa only [Fintype.card_fin, bennettRate_def, show 1 + -t = 1 - t by ring,
      sub_neg_eq_add, add_comm] using hstep
  · simp only [sub_self, zero_mul, Real.log_zero, mul_zero, add_zero, mul_one]
    have hbound : ∀ θ : ℝ, 0 ≤ θ →
        μ.real {ω | (isHermitian_sum_posSemidef hpsd ω).minEigenvalue ≤ 0} ≤
          (m : ℝ) * Real.exp (((Real.exp (-θ * R) - 1) / R) * hMean.minEigenvalue) := by
      intro θ hθ
      have hstep := Matrix.probReal_minEigenvalue_sum_le_exp_of_nonneg (s := Finset.univ)
        (t := 0) hindep hmeas hR hnonneg hle' hμ_lo hθ
      simpa only [Fintype.card_fin, mul_zero, zero_add] using hstep
    have htend : Tendsto
        (fun θ : ℝ ↦ (m : ℝ) * Real.exp (((Real.exp (-θ * R) - 1) / R) * hMean.minEigenvalue))
        atTop (𝓝 ((m : ℝ) * Real.exp (-(hMean.minEigenvalue / R)))) := by
      have hexp0 : Tendsto (fun θ : ℝ ↦ Real.exp (-θ * R)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun θ : ℝ ↦ θ * R) atTop atTop :=
          Tendsto.atTop_mul_const hR tendsto_id
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        exact hcomp.congr fun θ ↦ by dsimp; rw [neg_mul]
      have hinner : Tendsto (fun θ : ℝ ↦ ((Real.exp (-θ * R) - 1) / R) * hMean.minEigenvalue)
          atTop (𝓝 (((0 - 1) / R) * hMean.minEigenvalue)) :=
        ((hexp0.sub tendsto_const_nhds).div_const R).mul_const _
      rw [show ((0 - 1) / R) * hMean.minEigenvalue = -(hMean.minEigenvalue / R) by ring] at hinner
      exact ((Real.continuous_exp.tendsto _).comp hinner).const_mul (m : ℝ)
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨0, hbound⟩)

/-- **Matrix Chernoff lower-tail inequality, quadratic rate (Lemma 2.4b)**: for `t ∈ [0, 1]`,
`ℙ(λ_min(∑ Aᵢ) ≤ (1 - t) μ_min) ≤ m exp (-μ_min t² / (2 R))`. -/
theorem matrix_chernoff_lambdaMin_le_quad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m]
    {A : Fin n → Ω → Matrix (Fin m) (Fin m) ℂ} (hindep : iIndepFun A μ)
    (hmeas : ∀ i, AEMeasurable (A i) μ) (hpsd : ∀ i ω, (A i ω).PosSemidef)
    {R : ℝ} (hR : 0 < R) (hle : ∀ i, ∀ᵐ ω ∂μ, A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let hMean := isHermitian_sum_integral_posSemidef hmeas hpsd hR hle
    μ.real {ω | (isHermitian_sum_posSemidef hpsd ω).minEigenvalue ≤ (1 - t) * hMean.minEigenvalue} ≤
      (m : ℝ) * Real.exp (-hMean.minEigenvalue * t ^ 2 / (2 * R)) := by
  intro hMean
  have hMean_psd : (∑ i : Fin n, ∫ ω, A i ω ∂μ).PosSemidef :=
    posSemidef_finsetSum_local fun i _ ↦
      posSemidef_integral_of_posSemidef_le (hmeas i) (hpsd i) hR (hle i)
  have hμ_nn : 0 ≤ hMean.minEigenvalue :=
    (hMean.posSemidef_iff_minEigenvalue_nonneg).mp hMean_psd
  refine (matrix_chernoff_lambdaMin_le_log hindep hmeas hpsd hR hle ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg m)
  have hrate : t ^ 2 / 2 ≤ t + (1 - t) * Real.log (1 - t) := by
    rcases ht.2.lt_or_eq with ht1 | rfl
    · have h := ProbabilityTheory.sq_div_two_le_bennettRate_neg ht.1 ht1
      simpa only [bennettRate_def, show 1 + -t = 1 - t by ring, sub_neg_eq_add, add_comm] using h
    · norm_num
  have hm_mul := mul_le_mul_of_nonneg_left hrate (div_nonneg hμ_nn hR.le)
  have eq1 : -(hMean.minEigenvalue / R) * (t + (1 - t) * Real.log (1 - t)) =
      -((hMean.minEigenvalue / R) * (t + (1 - t) * Real.log (1 - t))) := by ring
  have eq2 : -hMean.minEigenvalue * t ^ 2 / (2 * R) =
      -((hMean.minEigenvalue / R) * (t ^ 2 / 2)) := by ring
  linarith

/-- **Matrix Chernoff upper-tail inequality, logarithmic rate (Lemma 2.4c)**: for `t ∈ [0, 1]`,
`ℙ(λ_max(∑ Aᵢ) ≥ (1 + t) μ_max) ≤ m exp (-(μ_max / R) (-t + (1 + t) log (1 + t)))`. -/
theorem matrix_chernoff_lambdaMax_ge_log {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m]
    {A : Fin n → Ω → Matrix (Fin m) (Fin m) ℂ} (hindep : iIndepFun A μ)
    (hmeas : ∀ i, AEMeasurable (A i) μ) (hpsd : ∀ i ω, (A i ω).PosSemidef)
    {R : ℝ} (hR : 0 < R) (hle : ∀ i, ∀ᵐ ω ∂μ, A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let hMean := isHermitian_sum_integral_posSemidef hmeas hpsd hR hle
    μ.real {ω | (1 + t) * hMean.maxEigenvalue ≤ (isHermitian_sum_posSemidef hpsd ω).maxEigenvalue} ≤
      (m : ℝ) * Real.exp (-(hMean.maxEigenvalue / R) * (-t + (1 + t) * Real.log (1 + t))) := by
  intro hMean
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ ω, 0 ≤ A i ω :=
    fun i _ ω ↦ Matrix.nonneg_iff_posSemidef.mpr (hpsd i ω)
  have hle' : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ,
      A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ) := fun i _ ↦ hle i
  have hμ_hi : ∑ i : Fin n, ∫ ω, A i ω ∂μ ≤ hMean.maxEigenvalue • (1 : Matrix (Fin m) (Fin m) ℂ) :=
    le_maxEigenvalue_smul_one hMean
  have hstep := Matrix.probReal_maxEigenvalue_sum_ge_le_exp_bennettRate (s := Finset.univ)
    hindep hmeas hR hnonneg hle' hμ_hi ht.1
  simpa only [Fintype.card_fin, bennettRate_def, sub_eq_neg_add] using hstep

/-- **Matrix Chernoff upper-tail inequality, quadratic rate (Lemma 2.4d)**: for `t ∈ [0, 1]`,
`ℙ(λ_max(∑ Aᵢ) ≥ (1 + t) μ_max) ≤ m exp (-μ_max t² / (3 R))`. -/
theorem matrix_chernoff_lambdaMax_ge_quad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero m]
    {A : Fin n → Ω → Matrix (Fin m) (Fin m) ℂ} (hindep : iIndepFun A μ)
    (hmeas : ∀ i, AEMeasurable (A i) μ) (hpsd : ∀ i ω, (A i ω).PosSemidef)
    {R : ℝ} (hR : 0 < R) (hle : ∀ i, ∀ᵐ ω ∂μ, A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let hMean := isHermitian_sum_integral_posSemidef hmeas hpsd hR hle
    μ.real {ω | (1 + t) * hMean.maxEigenvalue ≤ (isHermitian_sum_posSemidef hpsd ω).maxEigenvalue} ≤
      (m : ℝ) * Real.exp (-hMean.maxEigenvalue * t ^ 2 / (3 * R)) := by
  intro hMean
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ ω, 0 ≤ A i ω :=
    fun i _ ω ↦ Matrix.nonneg_iff_posSemidef.mpr (hpsd i ω)
  have hle' : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂μ,
      A i ω ≤ R • (1 : Matrix (Fin m) (Fin m) ℂ) := fun i _ ↦ hle i
  have hμ_hi : ∑ i : Fin n, ∫ ω, A i ω ∂μ ≤ hMean.maxEigenvalue • (1 : Matrix (Fin m) (Fin m) ℂ) :=
    le_maxEigenvalue_smul_one hMean
  have hstep := Matrix.probReal_maxEigenvalue_sum_ge_le_exp_div_three (s := Finset.univ)
    hindep hmeas hR hnonneg hle' hμ_hi ht.1 ht.2
  simpa only [Fintype.card_fin, show -t ^ 2 * hMean.maxEigenvalue / (3 * R) =
      -hMean.maxEigenvalue * t ^ 2 / (3 * R) by ring] using hstep

end Papers.arxiv_2204_04436
