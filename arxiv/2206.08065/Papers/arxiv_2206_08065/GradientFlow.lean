module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v3), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2206_08065.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Gradient flow trajectories, Frobenius norm, and exponential loss decay

Frobenius norm spectral bridge, weight-gradient bounds, gradient-flow integral trajectories, and
exponential loss decay for Section 3 and Appendix B.4 (`proofTh4`) of Favaro, Fortini, and
Peluchetti (`arXiv:2206.08065v3`).

## Source correspondence

* Section 3 (`sec3`, eq. `dynamic_stable`, lines 307–314, 411–426): `gradFlowVelocity`,
  `IsGradientFlowTrajectory`, `ae_hasDerivAt_rescaledNNOutput_apply`,
  `sq_norm_sub_rescaledNNOutput_le`.
* Appendix B.4 (`proofTh4`): `frobeniusNorm`, `abs_minEigenvalue_sub_le_frobeniusNorm`,
  `gradW_w_sub_sq_le_norm`, `gradW_w_sub_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open MeasureTheory Filter Set Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix NNReal

/-! ### Frobenius Matrix Norm and Weyl Spectral Bridge -/

/-- Frobenius norm `‖A‖_F` on finite real matrices via
`Matrix.frobeniusSeminormedAddCommGroup`. -/
def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A

/-- Unapplied definition of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] :
    @frobeniusNorm m n _ _ =
      fun A ↦ @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by rfl

/-- Frobenius norm written as the square root of the sum of squared entries. -/
theorem frobeniusNorm_eq_sqrt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  change ‖A‖ = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp [Real.norm_eq_abs]

/-- Squared Frobenius norm equals the sum of squared matrix entries. -/
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frobeniusNorm A) ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [frobeniusNorm_eq_sqrt, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Frobenius norm is always non-negative. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A := by rw [frobeniusNorm_eq_sqrt]; exact Real.sqrt_nonneg _

/-- Frobenius norm is invariant under negation. -/
@[simp]
theorem frobeniusNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  simp only [frobeniusNorm_eq_sqrt, Matrix.neg_apply, neg_sq]

/-- Frobenius distance is symmetric: `frobeniusNorm (A - B) = frobeniusNorm (B - A)`. -/
theorem frobeniusNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  rw [← neg_sub B A, frobeniusNorm_neg]

/-- Every matrix entry is bounded in absolute value by the Frobenius norm. -/
theorem abs_apply_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ frobeniusNorm A := by
  rw [← sq_le_sq₀ (abs_nonneg _) (frobeniusNorm_nonneg A), sq_abs, frobeniusNorm_sq]
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j'))
      (Finset.mem_univ i))

/-- Square matrix Frobenius norm bound from a uniform entrywise bound. -/
theorem frobeniusNorm_le_card_mul_of_entry_le {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ i j : n, |A i j| ≤ ε) :
    frobeniusNorm A ≤ (Fintype.card n : ℝ) * ε := by
  rw [← sq_le_sq₀ (frobeniusNorm_nonneg A) (mul_nonneg (Nat.cast_nonneg _) hε), frobeniusNorm_sq]
  have hterm : ∀ i j : n, (A i j) ^ 2 ≤ ε ^ 2 := fun i j ↦ by
    rw [← sq_abs (A i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

section L2Op
open scoped Matrix.Norms.L2Operator

/-- Euclidean operator norm of a real square matrix is at most its Frobenius norm. -/
theorem l2_opNorm_le_frobeniusNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ‖A‖ ≤ frobeniusNorm A := by
  rw [Matrix.cstar_norm_def]
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n) A).opNorm_le_bound
    (frobeniusNorm_nonneg A) fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x)),
    mul_pow, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n) A x) i‖ ^ 2 ≤
      (∑ j : n, (A i j) ^ 2) * ‖x‖ ^ 2 := fun i ↦ by
    have hidx : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n) A x) i = ∑ j : n, A i j * x.ofLp j := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, sq_abs, hidx]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i ·) (x.ofLp ·)).trans_eq ?_
    congr 1; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm

end L2Op

/-- Weyl's minimum-eigenvalue perturbation bound controlled by the Frobenius norm. -/
theorem abs_minEigenvalue_sub_le_frobeniusNorm {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |hA.minEigenvalue - hB.minEigenvalue| ≤ frobeniusNorm (A - B) :=
  (hA.abs_minEigenvalue_sub_le_l2_opNorm hB).trans (l2_opNorm_le_frobeniusNorm (A - B))

/-! ### Gradient Flow Velocity Field and Integral Trajectories -/

/-- Non-negativity of `(m : ℝ) * Real.log m` for every natural width `m`. -/
theorem nonneg_cast_mul_log (m : ℕ) : 0 ≤ (m : ℝ) * Real.log m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · exact mul_nonneg (Nat.cast_nonneg m)
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)))

/-- Cancellation of `(Real.log m) ^ (2 / α)` against `((m * Real.log m) ^ (-(1 / α))) ^ 2` for
`2 ≤ m`. -/
theorem rpow_cancel_log_sq {α : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (Real.log m) ^ (2 / α) * (((m : ℝ) * Real.log m) ^ (-(1 / α))) ^ 2 =
      (m : ℝ) ^ (-(2 / α)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [sq, ← Real.rpow_add (mul_pos hm_pos hlog_pos), show -(1 / α) + -(1 / α) = -(2 / α) by ring,
    Real.mul_rpow hm_pos.le hlog_pos.le, show (Real.log m) ^ (2 / α) *
      ((m : ℝ) ^ (-(2 / α)) * (Real.log m) ^ (-(2 / α))) =
      (m : ℝ) ^ (-(2 / α)) * ((Real.log m) ^ (2 / α) * (Real.log m) ^ (-(2 / α))) by ring,
    ← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma relu_inner_le_norm_mul {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) :
    relu ⟪v, x⟫_ℝ ≤ ‖v‖ * ‖x‖ := by
  rw [relu_eq_max]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (abs_real_inner_le_norm v x)

/-- Cauchy–Schwarz cross-layer bound `∑ i, |W₁.w i| * ‖W₂.w0 i‖ ≤ ‖W₁‖ * ‖W₂‖`. -/
theorem sum_abs_w_mul_norm_w0_le {d m : ℕ} (W₁ W₂ : NNWeights d m) :
    ∑ i : Fin m, |W₁.w i| * ‖W₂.w0 i‖ ≤ ‖W₁‖ * ‖W₂‖ := by
  rw [← sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (|W₁.w ·|) (‖W₂.w0 ·‖)).trans ?_
  simp_rw [sq_abs]
  exact (mul_le_mul W₁.w_norm_sq_le W₂.w0_norm_sq_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

/-- Derivative rule for `r ↦ Real.exp (c * r)` at `s`. -/
theorem hasDerivAt_exp_const_mul (c s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s := by
  simpa only [Function.comp_def, mul_one, mul_comm] using
    (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)

private lemma ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun r ↦ ∑ i ∈ s, f i r) a b := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert j s hjs ih =>
      have heq : (fun r ↦ ∑ i ∈ insert j s, f i r) = (fun r ↦ f j r + ∑ i ∈ s, f i r) := by
        ext r; exact Finset.sum_insert hjs
      rw [heq]; exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Norm bound for the parameter gradient `gradW α m x W`. -/
theorem norm_gradW_le {d : ℕ} (α : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (W : NNWeights d m) :
    ‖gradW α m x W‖ ≤ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖x‖ * ‖W‖ := by
  set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hc : 0 ≤ c := Real.rpow_nonneg (nonneg_cast_mul_log m) _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hc (norm_nonneg x)) (norm_nonneg W)),
    NNWeights.norm_sq_eq]
  have hw0 : ∑ i : Fin m, ‖(gradW α m x W).w0 i‖ ^ 2 ≤
      c ^ 2 * ‖x‖ ^ 2 * ∑ i : Fin m, (W.w i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [gradW_w0_eq, gradW_w0_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
      mul_pow]
    have hite : (if 0 < ⟪W.w0 i, x⟫_ℝ then (1 : ℝ) else 0) ^ 2 ≤ 1 := by
      split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg (W.w i))) hite)
      (sq_nonneg ‖x‖)).trans_eq (by ring)
  have hw : ∑ i : Fin m, ((gradW α m x W).w i) ^ 2 ≤
      c ^ 2 * ‖x‖ ^ 2 * ∑ i : Fin m, ‖W.w0 i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [gradW_w_eq, gradW_w_apply, mul_pow]
    have hsq : (relu ⟪W.w0 i, x⟫_ℝ) ^ 2 ≤ (‖W.w0 i‖ * ‖x‖) ^ 2 := by
      rw [← sq_abs (relu ⟪W.w0 i, x⟫_ℝ), abs_of_nonneg (relu_nonneg _)]
      exact pow_le_pow_left₀ (relu_nonneg _) (relu_inner_le_norm_mul (W.w0 i) x) 2
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg c)).trans_eq (by ring)
  refine (add_le_add hw0 hw).trans_eq ?_
  rw [← mul_add, add_comm (∑ i : Fin m, (W.w i) ^ 2), ← NNWeights.norm_sq_eq]; ring

/-- Pointwise bound on `|rescaledNNOutput α m X W j|` in terms of `‖W‖ ^ 2`. -/
theorem abs_rescaledNNOutput_apply_le {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W : NNWeights d m) (j : Fin k) :
    |rescaledNNOutput α m X W j| ≤ ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖X j‖ * ‖W‖ ^ 2 := by
  set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hc : 0 ≤ c := Real.rpow_nonneg (nonneg_cast_mul_log m) _
  rw [rescaledNNOutput_apply, abs_mul, abs_of_nonneg hc]
  have hsum : |∑ i : Fin m, W.w i * relu ⟪W.w0 i, X j⟫_ℝ| ≤
      ‖X j‖ * ∑ i : Fin m, |W.w i| * ‖W.w0 i‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (relu_inner_le_norm_mul (W.w0 i) (X j))
      (abs_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
    ((sum_abs_w_mul_norm_w0_le W W).trans_eq (sq ‖W‖).symm) (norm_nonneg _))) hc).trans_eq
    (by ring)

/-- Local Lipschitz bound for each coordinate of `rescaledNNOutput`. -/
theorem norm_rescaledNNOutput_sub_apply_le {d k : ℕ} (α : ℝ) (m : ℕ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (W₁ W₂ : NNWeights d m) (j : Fin k) :
    |rescaledNNOutput α m X W₁ j - rescaledNNOutput α m X W₂ j| ≤
      ((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖X j‖ * (‖W₁‖ + ‖W₂‖) * ‖W₁ - W₂‖ := by
  set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hc : 0 ≤ c := Real.rpow_nonneg (nonneg_cast_mul_log m) _
  rw [rescaledNNOutput_apply, rescaledNNOutput_apply, ← mul_sub, abs_mul, abs_of_nonneg hc,
    ← Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin m, |(W₁.w i - W₂.w i) * relu ⟪W₁.w0 i, X j⟫_ℝ| ≤
      ‖X j‖ * (‖W₁ - W₂‖ * ‖W₁‖) :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (relu_nonneg _), ← NNWeights.sub_w]
      exact (mul_le_mul_of_nonneg_left (relu_inner_le_norm_mul (W₁.w0 i) (X j))
        (abs_nonneg _)).trans_eq (by ring)).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (sum_abs_w_mul_norm_w0_le (W₁ - W₂) W₁) (norm_nonneg _)))
  have h2 : ∑ i : Fin m, |W₂.w i * (relu ⟪W₁.w0 i, X j⟫_ℝ - relu ⟪W₂.w0 i, X j⟫_ℝ)| ≤
      ‖X j‖ * (‖W₂‖ * ‖W₁ - W₂‖) :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, NNWeights.sub_w0]
      have hrel : |relu ⟪W₁.w0 i, X j⟫_ℝ - relu ⟪W₂.w0 i, X j⟫_ℝ| ≤
          ‖W₁.w0 i - W₂.w0 i‖ * ‖X j‖ := (abs_relu_sub_relu_le _ _).trans <| by
        rw [← inner_sub_left]; exact abs_real_inner_le_norm (W₁.w0 i - W₂.w0 i) (X j)
      exact (mul_le_mul_of_nonneg_left hrel (abs_nonneg _)).trans_eq (by ring)).trans
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
          (sum_abs_w_mul_norm_w0_le W₂ (W₁ - W₂)) (norm_nonneg _)))
  have hsp : ∑ i : Fin m, |W₁.w i * relu ⟪W₁.w0 i, X j⟫_ℝ - W₂.w i * relu ⟪W₂.w0 i, X j⟫_ℝ| ≤
      (∑ i : Fin m, |(W₁.w i - W₂.w i) * relu ⟪W₁.w0 i, X j⟫_ℝ|) +
        ∑ i : Fin m, |W₂.w i * (relu ⟪W₁.w0 i, X j⟫_ℝ - relu ⟪W₂.w0 i, X j⟫_ℝ)| := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show W₁.w i * relu ⟪W₁.w0 i, X j⟫_ℝ - W₂.w i * relu ⟪W₂.w0 i, X j⟫_ℝ =
      (W₁.w i - W₂.w i) * relu ⟪W₁.w0 i, X j⟫_ℝ +
        W₂.w i * (relu ⟪W₁.w0 i, X j⟫_ℝ - relu ⟪W₂.w0 i, X j⟫_ℝ) by ring]
    exact abs_add_le _ _
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (hsp.trans (add_le_add h1 h2))) hc).trans_eq (by ring)

/-- Weight-space gradient-flow velocity field for squared error loss with learning rate `η`. -/
def gradFlowVelocity {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k))
    (W : NNWeights d m) : NNWeights d m :=
  -η • ∑ j : Fin k, (rescaledNNOutput α m X W j - Y j) • gradW α m (X j) W

/-- Unapplied definition of `gradFlowVelocity`. -/
theorem gradFlowVelocity_def {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k)) :
    gradFlowVelocity α m η X Y = fun W ↦
      -η • ∑ j : Fin k, (rescaledNNOutput α m X W j - Y j) • gradW α m (X j) W := by rfl

/-- Pointwise evaluation formula for `gradFlowVelocity`. -/
@[simp]
theorem gradFlowVelocity_apply {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k)) (W : NNWeights d m) :
    gradFlowVelocity α m η X Y W =
      -η • ∑ j : Fin k, (rescaledNNOutput α m X W j - Y j) • gradW α m (X j) W := by rfl

/-- Measurability of the gradient-flow velocity field `gradFlowVelocity α m η X Y`. -/
@[fun_prop]
theorem measurable_gradFlowVelocity {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k)) :
    Measurable (gradFlowVelocity α m η X Y) := by
  rw [gradFlowVelocity_def]
  refine Measurable.const_smul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_) (-η)
  exact (((PiLp.continuous_apply 2 _ j).measurable.comp
    (measurable_rescaledNNOutput α m X)).sub measurable_const).smul (measurable_gradW α m (X j))

/-- Explicit norm bound on `gradFlowVelocity α m η X Y W`. -/
theorem norm_gradFlowVelocity_le {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k)) (W : NNWeights d m) :
    ‖gradFlowVelocity α m η X Y W‖ ≤ |η| * ∑ j : Fin k,
        ((((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖X j‖ * ‖W‖ ^ 2 + |Y j|) *
          (((m : ℝ) * Real.log m) ^ (-(1 / α)) * ‖X j‖ * ‖W‖)) := by
  rw [gradFlowVelocity_apply, norm_smul, norm_neg, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    (abs_nonneg η)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul
    ((abs_sub _ _).trans (add_le_add (abs_rescaledNNOutput_apply_le α m X W j) le_rfl))
    (norm_gradW_le α m (X j) W) (norm_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (nonneg_cast_mul_log m) _) (norm_nonneg _)) (sq_nonneg _)) (abs_nonneg _))

/-- Uniform norm bound for `gradFlowVelocity` on bounded balls `‖W‖ ≤ R`. -/
theorem exists_bound_gradFlowVelocity {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : NNWeights d m, ‖W‖ ≤ R → ‖gradFlowVelocity α m η X Y W‖ ≤ C := by
  set R' := max R 0; set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  have hc : 0 ≤ c := Real.rpow_nonneg (nonneg_cast_mul_log m) _
  refine ⟨|η| * ∑ j : Fin k, (c * ‖X j‖ * R' ^ 2 + |Y j|) * (c * ‖X j‖ * R'),
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hc (norm_nonneg _)) (sq_nonneg _)) (abs_nonneg _))
      (mul_nonneg (mul_nonneg hc (norm_nonneg _)) (le_max_right R 0))), fun W hW ↦ ?_⟩
  have hWR' : ‖W‖ ≤ R' := hW.trans (le_max_left R 0)
  refine (norm_gradFlowVelocity_le α m η X Y W).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hWR' 2)
        (mul_nonneg hc (norm_nonneg _))) le_rfl)
      (mul_le_mul_of_nonneg_left hWR' (mul_nonneg hc (norm_nonneg _)))
      (mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _))
      (add_nonneg (mul_nonneg (mul_nonneg hc (norm_nonneg _)) (sq_nonneg _)) (abs_nonneg _)))
      (abs_nonneg _))

/-- Integral-equation gradient-flow trajectory `W : ℝ → NNWeights d m` starting at `W0` with
learning rate `η`. -/
def IsGradientFlowTrajectory {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k))
    (W0 : NNWeights d m) (W : ℝ → NNWeights d m) : Prop :=
  W 0 = W0 ∧ ContinuousOn W (Set.Ici 0) ∧
    ∀ t ≥ 0, W t = W0 + ∫ s in (0 : ℝ)..t, gradFlowVelocity α m η X Y (W s)

/-- Unapplied definition of `IsGradientFlowTrajectory`. -/
theorem isGradientFlowTrajectory_def {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k)) (W0 : NNWeights d m) :
    IsGradientFlowTrajectory α m η X Y W0 = fun W ↦
      W 0 = W0 ∧ ContinuousOn W (Set.Ici 0) ∧
        ∀ t ≥ 0, W t = W0 + ∫ s in (0 : ℝ)..t, gradFlowVelocity α m η X Y (W s) := by rfl

/-- Characterization of `IsGradientFlowTrajectory`. -/
@[simp]
theorem isGradientFlowTrajectory_iff {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k))
    (W0 : NNWeights d m) (W : ℝ → NNWeights d m) :
    IsGradientFlowTrajectory α m η X Y W0 W ↔
      W 0 = W0 ∧ ContinuousOn W (Set.Ici 0) ∧
        ∀ t ≥ 0, W t = W0 + ∫ s in (0 : ℝ)..t, gradFlowVelocity α m η X Y (W s) := Iff.rfl

/-- Interval integrability of `gradFlowVelocity` along any curve continuous on `[a, b]`. -/
theorem intervalIntegrable_velocity_of_continuousOn {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k))
    {W : ℝ → NNWeights d m} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn W (Set.Icc a b)) :
    IntervalIntegrable (fun s ↦ gradFlowVelocity α m η X Y (W s)) volume a b := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨C, _, hC⟩ := exists_bound_gradFlowVelocity α m η X Y R
  have hvmeas : AEStronglyMeasurable (fun s ↦ gradFlowVelocity α m η X Y (W s))
      (volume.restrict (Set.Ioc a b)) :=
    ((measurable_gradFlowVelocity α m η X Y).comp_aemeasurable
      ((hcont.mono Set.Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact IntegrableOn.of_bound measure_Ioc_lt_top hvmeas C
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      hC (W s) (hR s (Set.Ioc_subset_Icc_self hs)))

/-- Every classical solution with right-hand / `Ici 0`-derivative `gradFlowVelocity` satisfies
`IsGradientFlowTrajectory`. -/
theorem isGradientFlowTrajectory_of_hasDerivWithinAt {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k))
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m} (h0 : W 0 = W0)
    (hd : ∀ t ≥ 0, HasDerivWithinAt W (gradFlowVelocity α m η X Y (W t)) (Set.Ici 0) t) :
    IsGradientFlowTrajectory α m η X Y W0 W := by
  have hcont : ContinuousOn W (Set.Ici 0) := fun t ht ↦ (hd t ht).continuousWithinAt
  refine ⟨h0, hcont, fun t ht ↦ ?_⟩
  have hint := intervalIntegrable_velocity_of_continuousOn α m η X Y ht
    (hcont.mono Set.Icc_subset_Ici_self)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (hcont.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hd s hs.1.le).mono fun _ hu ↦ hs.1.trans hu |>.le) hint
  rw [hftc, h0]; abel

/-- Every everywhere-differentiable solution on `[0, ∞)` satisfies `IsGradientFlowTrajectory`. -/
theorem isGradientFlowTrajectory_of_hasDerivAt {d k : ℕ} (α : ℝ) (m : ℕ) (η : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) (Y : EuclideanSpace ℝ (Fin k))
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m} (h0 : W 0 = W0)
    (hd : ∀ t ≥ 0, HasDerivAt W (gradFlowVelocity α m η X Y (W t)) t) :
    IsGradientFlowTrajectory α m η X Y W0 W :=
  isGradientFlowTrajectory_of_hasDerivWithinAt α m η X Y h0 fun t ht ↦ (hd t ht).hasDerivWithinAt

namespace IsGradientFlowTrajectory

/-- Initial condition `W 0 = W0` of a gradient-flow trajectory. -/
theorem zero {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ} {X : Fin k → EuclideanSpace ℝ (Fin d)}
    {Y : EuclideanSpace ℝ (Fin k)} {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) : W 0 = W0 := hW.1

/-- Continuity of a gradient-flow trajectory on `[0, ∞)`. -/
theorem continuousOn {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ} {X : Fin k → EuclideanSpace ℝ (Fin d)}
    {Y : EuclideanSpace ℝ (Fin k)} {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) : ContinuousOn W (Set.Ici 0) := hW.2.1

/-- Integral representation `W t = W0 + ∫ s in 0..t, gradFlowVelocity ... (W s)` for `t ≥ 0`. -/
theorem eq_integral {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ} {X : Fin k → EuclideanSpace ℝ (Fin d)}
    {Y : EuclideanSpace ℝ (Fin k)} {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) {t : ℝ} (ht : 0 ≤ t) :
    W t = W0 + ∫ s in (0 : ℝ)..t, gradFlowVelocity α m η X Y (W s) := hW.2.2 t ht

/-- On `[0, T]` (`0 ≤ T`), the gradient-flow velocity along `W` is interval integrable. -/
theorem intervalIntegrable_velocity {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ}
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ gradFlowVelocity α m η X Y (W s)) volume 0 T :=
  intervalIntegrable_velocity_of_continuousOn α m η X Y hT
    (hW.continuousOn.mono Set.Icc_subset_Ici_self)

/-- On every compact interval `[0, T]`, a gradient-flow trajectory is Lipschitz. -/
theorem lipschitzOnWith {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ}
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : NNReal, LipschitzOnWith K W (Set.Icc 0 T) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hW.continuousOn.mono Set.Icc_subset_Ici_self)
  obtain ⟨C, hC0, hC⟩ := exists_bound_gradFlowVelocity α m η X Y R
  have hint := hW.intervalIntegrable_velocity hT
  refine ⟨(⟨C, hC0⟩ : ℝ≥0), LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
  rw [dist_comm (W t₁) (W t₂), dist_eq_norm (W t₂) (W t₁), dist_comm t₁ t₂, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  have hint2 : IntervalIntegrable (fun s ↦ gradFlowVelocity α m η X Y (W s)) volume 0 t₂ :=
    hint.mono_set (by rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht₂.1]
                      exact Set.Icc_subset_Icc le_rfl ht₂.2)
  have hint1 : IntervalIntegrable (fun s ↦ gradFlowVelocity α m η X Y (W s)) volume 0 t₁ :=
    hint.mono_set (by rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht₁.1]
                      exact Set.Icc_subset_Icc le_rfl ht₁.2)
  have hdiff : W t₂ - W t₁ = ∫ s in t₁..t₂, gradFlowVelocity α m η X Y (W s) := by
    rw [hW.eq_integral ht₂.1, hW.eq_integral ht₁.1, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left hint2 hint1
  have hint12 : IntervalIntegrable (fun s ↦ ‖gradFlowVelocity α m η X Y (W s)‖) volume t₁ t₂ :=
    (hint.mono_set (by rw [Set.uIcc_of_le hT, Set.uIcc_of_le hle]
                       exact Set.Icc_subset_Icc ht₁.1 ht₂.2)).norm
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans
    ((intervalIntegral.integral_mono_on hle hint12 intervalIntegrable_const fun s hs ↦
      hC (W s) (hR s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩)).trans_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]; rfl

/-- On every compact interval `[0, T]` (`0 ≤ T`), a gradient-flow trajectory is absolutely
continuous. -/
theorem absolutelyContinuousOnInterval {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ}
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval W 0 T := by
  obtain ⟨K, hK⟩ := hW.lipschitzOnWith hT
  rw [← Set.uIcc_of_le hT] at hK; exact hK.absolutelyContinuousOnInterval

/-- Almost everywhere on `(0, T]`, `W` has derivative `gradFlowVelocity α m η X Y (W s)` and
every ReLU pre-activation `t ↦ relu ⟪(W t).w0 i, X j⟫_ℝ` is differentiable at `s`. -/
theorem ae_hasDerivAt_and_differentiableAt_relu {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ}
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s, s ∈ Set.Ioc 0 T →
      HasDerivAt W (gradFlowVelocity α m η X Y (W s)) s ∧
        ∀ i : Fin m, ∀ j : Fin k, DifferentiableAt ℝ (fun t ↦ relu ⟪(W t).w0 i, X j⟫_ℝ) s := by
  have hderiv_int := (hW.intervalIntegrable_velocity hT).ae_hasDerivAt_integral
  have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
  have hneT : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff]
  have hrelu_diff : ∀ᵐ s : ℝ, s ∈ Set.uIcc 0 T →
      ∀ i : Fin m, ∀ j : Fin k, DifferentiableAt ℝ (fun t ↦ relu ⟪(W t).w0 i, X j⟫_ℝ) s := by
    have hall : ∀ p : Fin m × Fin k, ∀ᵐ s : ℝ,
        s ∈ Set.uIcc 0 T → DifferentiableAt ℝ (fun t ↦ relu ⟪(W t).w0 p.1, X p.2⟫_ℝ) s := by
      intro ⟨i, j⟩
      have hlip : LipschitzWith ‖X j‖₊ (fun V : NNWeights d m ↦ relu ⟪V.w0 i, X j⟫_ℝ) :=
        LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ by
          rw [Real.dist_eq, dist_eq_norm]
          refine (abs_relu_sub_relu_le _ _).trans ?_; rw [← inner_sub_left]
          exact (abs_real_inner_le_norm (W₁.w0 i - W₂.w0 i) (X j)).trans (by
            rw [mul_comm, ← NNWeights.sub_w0]
            exact mul_le_mul_of_nonneg_left ((W₁ - W₂).w0_apply_norm_le i) (norm_nonneg _))
      exact (hlip.comp_absolutelyContinuousOnInterval
        (hW.absolutelyContinuousOnInterval hT)).ae_differentiableAt
    rw [← ae_all_iff] at hall; exact hall.mono fun s hs hsu i j ↦ hs (i, j) hsu
  filter_upwards [hderiv_int, hne0, hneT, hrelu_diff] with s hs_int hs0 hsT hs_relu hsIoc
  have hsIoo : s ∈ Set.Ioo 0 T :=
    ⟨lt_of_le_of_ne hsIoc.1.le (Ne.symm hs0), lt_of_le_of_ne hsIoc.2 hsT⟩
  have hsu : s ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT]; exact Set.Ioo_subset_Icc_self hsIoo
  have hW_eq : W =ᶠ[𝓝 s] fun t ↦ W0 + ∫ v in (0 : ℝ)..t, gradFlowVelocity α m η X Y (W v) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hsIoo.1 hsIoo.2) fun t ht ↦ hW.eq_integral ht.1
  have h0u : (0 : ℝ) ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  exact ⟨((hs_int hsu 0 h0u).const_add W0).congr_of_eventuallyEq hW_eq, fun i j ↦ hs_relu hsu i j⟩

/-- On `[0, T]` (`0 ≤ T`), each output coordinate `t ↦ rescaledNNOutput α m X (W t) j` is
absolutely continuous. -/
theorem absolutelyContinuousOnInterval_rescaledNNOutput_apply {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ}
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) {T : ℝ} (hT : 0 ≤ T) (j : Fin k) :
    AbsolutelyContinuousOnInterval (fun t ↦ rescaledNNOutput α m X (W t) j) 0 T := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hW.continuousOn.mono Set.Icc_subset_Ici_self)
  set c := ((m : ℝ) * Real.log m) ^ (-(1 / α))
  set K : ℝ≥0 := ⟨max 0 (c * ‖X j‖ * (2 * max 0 R)), le_max_left _ _⟩
  have hlip : LipschitzOnWith K (fun V : NNWeights d m ↦ rescaledNNOutput α m X V j)
      (Metric.closedBall (0 : NNWeights d m) (max 0 R)) :=
    LipschitzOnWith.of_dist_le_mul fun W₁ hW₁ W₂ hW₂ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hW₁ hW₂; rw [Real.dist_eq, dist_eq_norm]
      exact (norm_rescaledNNOutput_sub_apply_le α m X W₁ W₂ j).trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (add_le_add hW₁ hW₂)
          (mul_nonneg (Real.rpow_nonneg (nonneg_cast_mul_log m) _) (norm_nonneg _))).trans
          ((le_of_eq (by ring)).trans (le_max_right _ _))) (norm_nonneg _))
  have hmap : Set.MapsTo W (Set.uIcc 0 T) (Metric.closedBall (0 : NNWeights d m) (max 0 R)) :=
    fun s hs ↦ by
      rw [Set.uIcc_of_le hT] at hs; rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR s hs).trans (le_max_right 0 R)
  exact hlip.comp_absolutelyContinuousOnInterval hmap (hW.absolutelyContinuousOnInterval hT)

/-- Almost everywhere on `(0, T]`, the rescaled output satisfies `\eqref{dynamic_stable}`. -/
theorem ae_hasDerivAt_rescaledNNOutput_apply {d k : ℕ} {α : ℝ} {m : ℕ} {η : ℝ}
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m η X Y W0 W) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s, s ∈ Set.Ioc 0 T → ∀ j : Fin k,
      HasDerivAt (fun t ↦ rescaledNNOutput α m X (W t) j)
        (-η * ∑ j' : Fin k, ntkMatrix α m X (W s) j j' *
          (rescaledNNOutput α m X (W s) j' - Y j')) s := by
  refine (hW.ae_hasDerivAt_and_differentiableAt_relu hT).mono fun s hs hsIoc j ↦ ?_
  obtain ⟨hWs, hdrelu⟩ := hs hsIoc
  have hchain := hasDerivAt_rescaledNNOutput_apply α m X hWs j fun i ↦ hdrelu i j
  have hid : ⟪gradW α m (X j) (W s), gradFlowVelocity α m η X Y (W s)⟫_ℝ =
      -η * ∑ j' : Fin k, ntkMatrix α m X (W s) j j' *
        (rescaledNNOutput α m X (W s) j' - Y j') := by
    rw [gradFlowVelocity_apply, real_inner_smul_right, inner_sum]; congr 1
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [real_inner_smul_right, ntkMatrix_apply]; ring
  rwa [hid] at hchain

/-- Almost everywhere on `(0, T]`, when `η = (Real.log m) ^ (2 / α)` and `2 ≤ m`, the rescaled
output derivative is given by `-rescaledNTK * (f_t - Y)`. -/
theorem ae_hasDerivAt_rescaledNNOutput_apply_of_eta {d k : ℕ} {α : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y W0 W)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s, s ∈ Set.Ioc 0 T → ∀ j : Fin k,
      HasDerivAt (fun t ↦ rescaledNNOutput α m X (W t) j)
        (-∑ j' : Fin k, rescaledNTK α m X (W s) j j' *
          (rescaledNNOutput α m X (W s) j' - Y j')) s := by
  refine (hW.ae_hasDerivAt_rescaledNNOutput_apply hT).mono fun s hs hsIoc j ↦ ?_
  have hsum : -((Real.log m) ^ (2 / α)) * ∑ j' : Fin k, ntkMatrix α m X (W s) j j' *
        (rescaledNNOutput α m X (W s) j' - Y j') =
      -∑ j' : Fin k, rescaledNTK α m X (W s) j j' *
        (rescaledNNOutput α m X (W s) j' - Y j') := by
    rw [neg_mul, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ ↦ M j j')
      (rescaledNTK_eq_rpow_smul_ntkMatrix α hm X (W s))
    simp only [Matrix.smul_apply, smul_eq_mul] at he; rw [← he]; ring
  have h0 := hs hsIoc j; rwa [hsum] at h0

/-- Exponential loss decay along a gradient-flow trajectory when `rescaledNTK` has minimum
eigenvalue bounded below by `lam / 2` on `[0, t]`. -/
theorem sq_norm_sub_rescaledNNOutput_le {d k : ℕ} [NeZero k] {α : ℝ} {m : ℕ} (hm : 2 ≤ m)
    {X : Fin k → EuclideanSpace ℝ (Fin d)} {Y : EuclideanSpace ℝ (Fin k)}
    {W0 : NNWeights d m} {W : ℝ → NNWeights d m}
    (hW : IsGradientFlowTrajectory α m ((Real.log m) ^ (2 / α)) X Y W0 W)
    {lam t : ℝ} (ht : 0 ≤ t)
    (hmin : ∀ s ∈ Set.Icc 0 t,
      lam / 2 ≤ (posSemidef_rescaledNTK α m X (W s)).isHermitian.minEigenvalue) :
    ‖Y - rescaledNNOutput α m X (W t)‖ ^ 2 ≤
      Real.exp (-lam * t) * ‖Y - rescaledNNOutput α m X W0‖ ^ 2 := by
  let L : ℝ → ℝ := fun s ↦ ∑ j : Fin k, (rescaledNNOutput α m X (W s) j - Y j) ^ 2
  have hL_eq : ∀ s : ℝ, ‖Y - rescaledNNOutput α m X (W s)‖ ^ 2 = L s := fun s ↦ by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  have hL_ac : AbsolutelyContinuousOnInterval L 0 t := ac_finset_sum Finset.univ fun j _ ↦ by
    have hd := (hW.absolutelyContinuousOnInterval_rescaledNNOutput_apply ht j).sub
      ((LipschitzWith.const (Y j)).lipschitzOnWith.absolutelyContinuousOnInterval)
    convert hd.mul hd using 1; ext r; simp [sq]
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * L s
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t :=
    ((Real.contDiff_exp.comp (contDiff_const.mul
      contDiff_id)).contDiffOn).absolutelyContinuousOnInterval.mul hL_ac
  let g' : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (lam * L s - 2 * ∑ j : Fin k,
    (rescaledNNOutput α m X (W s) j - Y j) * ∑ j' : Fin k,
      rescaledNTK α m X (W s) j j' * (rescaledNNOutput α m X (W s) j' - Y j'))
  have hg'_nonpos : ∀ s ∈ Set.Icc 0 t, g' s ≤ 0 := fun s hs ↦ by
    let e : Fin k → ℝ := fun j ↦ rescaledNNOutput α m X (W s) j - Y j
    have hL_dot : L s = e ⬝ᵥ e := Finset.sum_congr rfl fun j _ ↦ sq (e j)
    have hquad :=
      (posSemidef_rescaledNTK α m X (W s)).isHermitian.minEigenvalue_mul_dotProduct_le e
    have hineq : (lam / 2) * L s ≤ e ⬝ᵥ (rescaledNTK α m X (W s) *ᵥ e) :=
      hL_dot.symm ▸ (mul_le_mul_of_nonneg_right (hmin s hs)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).trans hquad
    have hbr : lam * L s - 2 * ∑ j : Fin k, e j * ∑ j' : Fin k,
        rescaledNTK α m X (W s) j j' * e j' ≤ 0 := by
      have : e ⬝ᵥ (rescaledNTK α m X (W s) *ᵥ e) =
          ∑ j : Fin k, e j * ∑ j' : Fin k, rescaledNTK α m X (W s) j j' * e j' := rfl
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbr
  have hae_deriv : ∀ᵐ s, s ∈ Set.uIoc 0 t → HasDerivAt g (g' s) s := by
    rw [Set.uIoc_of_le ht]
    refine (hW.ae_hasDerivAt_rescaledNNOutput_apply_of_eta hm ht).mono fun s hs hsIoc ↦ ?_
    have hL_deriv : HasDerivAt L (∑ j : Fin k, 2 * (rescaledNNOutput α m X (W s) j - Y j) *
        (-∑ j' : Fin k, rescaledNTK α m X (W s) j j' *
          (rescaledNNOutput α m X (W s) j' - Y j'))) s :=
      HasDerivAt.fun_sum fun j _ ↦ by
        simp only [sq]; convert ((hs hsIoc j).sub_const _).mul ((hs hsIoc j).sub_const _)
          using 1; ring
    have hmul := (hasDerivAt_exp_const_mul lam s).mul hL_deriv
    have hneg : (∑ j : Fin k, 2 * (rescaledNNOutput α m X (W s) j - Y j) *
        (-∑ j' : Fin k, rescaledNTK α m X (W s) j j' *
          (rescaledNNOutput α m X (W s) j' - Y j'))) =
        -2 * ∑ j : Fin k, (rescaledNNOutput α m X (W s) j - Y j) *
          ∑ j' : Fin k, rescaledNTK α m X (W s) j j' *
            (rescaledNNOutput α m X (W s) j' - Y j') := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hid : lam * Real.exp (lam * s) * L s + Real.exp (lam * s) *
        ∑ j : Fin k, 2 * (rescaledNNOutput α m X (W s) j - Y j) *
          (-∑ j' : Fin k, rescaledNTK α m X (W s) j j' *
            (rescaledNNOutput α m X (W s) j' - Y j')) = g' s := by
      rw [hneg]; dsimp only [g']; ring
    rwa [hid] at hmul
  have hneg : 0 ≤ ∫ s in (0 : ℝ)..t, -g' s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ neg_nonneg.mpr (hg'_nonpos s hs)
  rw [intervalIntegral.integral_neg] at hneg
  have hgt_le : g t ≤ g 0 := by linarith [hg_ac.integral_eq_sub_of_ae_hasDerivAt hae_deriv]
  have hg0 : g 0 = ‖Y - rescaledNNOutput α m X W0‖ ^ 2 := by
    simp only [g, mul_zero, Real.exp_zero, one_mul, ← hL_eq, hW.zero]
  have hgt : g t = Real.exp (lam * t) * ‖Y - rescaledNNOutput α m X (W t)‖ ^ 2 := by
    simp only [g, hL_eq]
  rw [hgt, hg0] at hgt_le
  calc ‖Y - rescaledNNOutput α m X (W t)‖ ^ 2
      = Real.exp (-lam * t) * (Real.exp (lam * t) * ‖Y - rescaledNNOutput α m X (W t)‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; simp [neg_mul]
    _ ≤ Real.exp (-lam * t) * ‖Y - rescaledNNOutput α m X W0‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hgt_le (Real.exp_pos _).le

end IsGradientFlowTrajectory

/-! ### Deterministic Perturbation Lemmas and Lemma `lem_stab3` -/

/-- Deterministic Lipschitz bound for the second-layer gradient `gradW_w`. -/
theorem gradW_w_sub_sq_le_norm {d : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) (W W0 : NNWeights d m) :
    (Real.log m) ^ (2 / α) * ‖gradW_w α m x W - gradW_w α m x W0‖ ^ 2 ≤
      (m : ℝ) ^ (-(2 / α)) * ‖x‖ ^ 2 * ‖W - W0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin m, ‖(gradW_w α m x W - gradW_w α m x W0) i‖ ^ 2 ≤
      (((m : ℝ) * Real.log m) ^ (-(1 / α))) ^ 2 * (‖x‖ ^ 2 * ‖W - W0‖ ^ 2) := by
    have heq : ∑ i : Fin m, ‖(gradW_w α m x W - gradW_w α m x W0) i‖ ^ 2 =
        (((m : ℝ) * Real.log m) ^ (-(1 / α))) ^ 2 *
          ∑ i : Fin m, (relu ⟪W.w0 i, x⟫_ℝ - relu ⟪W0.w0 i, x⟫_ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, gradW_w_apply, Real.norm_eq_abs, sq_abs, ← mul_sub]; ring
    rw [heq]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∑ i : Fin m, (relu ⟪W.w0 i, x⟫_ℝ - relu ⟪W0.w0 i, x⟫_ℝ) ^ 2
        ≤ ∑ i : Fin m, ‖(W - W0).w0 i‖ ^ 2 * ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hrel : |relu ⟪W.w0 i, x⟫_ℝ - relu ⟪W0.w0 i, x⟫_ℝ| ≤ ‖(W - W0).w0 i‖ * ‖x‖ :=
              (abs_relu_sub_relu_le _ _).trans <| by
                rw [← inner_sub_left, ← NNWeights.sub_w0]
                exact abs_real_inner_le_norm ((W - W0).w0 i) x
            rw [← sq_abs (relu _ - relu _)]
            exact (pow_le_pow_left₀ (abs_nonneg _) hrel 2).trans_eq (by ring)
      _ = ‖x‖ ^ 2 * ∑ i : Fin m, ‖(W - W0).w0 i‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ ‖x‖ ^ 2 * ‖W - W0‖ ^ 2 := mul_le_mul_of_nonneg_left (W - W0).w0_norm_sq_le (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Real.log_nonneg (by
    exact_mod_cast (by omega : 1 ≤ m))) _)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, rpow_cancel_log_sq hm]

/-- Deterministic radius-`R` Lipschitz bound for `gradW_w` (`2 ≤ m`). -/
theorem gradW_w_sub_sq_le {d : ℕ} (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) {W W0 : NNWeights d m} {R : ℝ} (hW : ‖W - W0‖ ≤ R) :
    (Real.log m) ^ (2 / α) * ‖gradW_w α m x W - gradW_w α m x W0‖ ^ 2 ≤
      (m : ℝ) ^ (-(2 / α)) * ‖x‖ ^ 2 * R ^ 2 :=
  (gradW_w_sub_sq_le_norm α hm x W W0).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hW 2)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (sq_nonneg _)))

end Papers.arxiv_2206_08065
