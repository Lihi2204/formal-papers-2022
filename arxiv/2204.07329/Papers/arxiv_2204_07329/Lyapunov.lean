module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Risk-Aware Stability,
   Ultimate Boundedness, and Positive Invariance", arXiv:2204.07329 (v2),
   https://arxiv.org/abs/2204.07329, DOI: https://doi.org/10.1109/TAC.2023.3301817. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2204_07329.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Input-Free State Expansion, Reachability, and the Discrete-Time Lyapunov Equation

Formalization of Section III-A (`eq. (4)`) and the discrete-time Lyapunov equation (`eq. (10)–(11)`)
of Masako Kishida, *"Risk-Aware Stability, Ultimate Boundedness, and Positive Invariance"*
(`arXiv:2204.07329v2`).

## Main declarations

- `Papers.arxiv_2204_07329.linStateNoInput_eq`: Explicit state expansion
  `x_t = A^t x_0 + H_t \bar{w}_t` (`eq. (4)`).
- `Papers.arxiv_2204_07329.IsReachable`: Reachability of `(A, E)` via surjectivity of the
  `n_x`-step block controllability map `H_{n_x}`.
- `Papers.arxiv_2204_07329.trace_kronecker_blockControllability`: Trace identity
  `\mathrm{Tr}((I_t \otimes \Sigma_w) H_t^\top H_t) =`
  `\sum_{k=0}^{t-1} \mathrm{Tr}(A^k E \Sigma_w E^\top (A^\top)^k)` (`eq. (10a)`).
- `Papers.arxiv_2204_07329.discreteLyapunovSeries`,
  `Papers.arxiv_2204_07329.discreteLyapunovSeries_solve`,
  `Papers.arxiv_2204_07329.discreteLyapunovSeries_posSemidef`, and
  `Papers.arxiv_2204_07329.discreteLyapunovSeries_posDef`: Infinite series solution
  `P = \sum_{k=0}^\infty A^k E \Sigma_w E^\top (A^\top)^k \succ 0` to
  `A P A^\top - P + E \Sigma_w E^\top = 0` (`eq. (10b)–(11)`).

## Source correspondence

- Equation `(4)` (`root2.tex:272-281`): `linStateNoInput_eq`.
- Equations `(10)`–`(11)` (`root2.tex:320-330`): `trace_kronecker_blockControllability`,
  `discreteLyapunovSeries`, `discreteLyapunovSeries_solve`, `discreteLyapunovSeries_posDef`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

open Filter
open scoped Matrix Kronecker Topology

namespace Papers.arxiv_2204_07329

section Helpers

private theorem toEuclideanLin_coord {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₂) (i : ι₁) :
    (M.toEuclideanLin x).ofLp i = ∑ j : ι₂, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem toEuclideanLin_mul {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  rw [toEuclideanLin_coord, toEuclideanLin_coord]
  simp only [Matrix.mul_apply, toEuclideanLin_coord, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem toEuclideanLin_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  rw [toEuclideanLin_coord]
  simp [Matrix.one_apply]

private theorem spectralNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.spectralNorm (A ^ k) ≤ Matrix.spectralNorm A ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, Matrix.spectralNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.spectralNorm_mul_le (A ^ k) A).trans
        (mul_le_mul_of_nonneg_right ih (Matrix.spectralNorm_nonneg A))

private theorem matrix_entry_abs_le_spectralNorm {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |M i j| ≤ Matrix.spectralNorm M := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have hcoord : (M.toEuclideanLin ej).ofLp i = M i j := by
    rw [toEuclideanLin_coord]
    simp [ej]
  have h1 : |M i j| ≤ ‖M.toEuclideanLin ej‖ := by
    rw [← hcoord]
    exact PiLp.norm_apply_le (M.toEuclideanLin ej) i
  have h2 : ‖M.toEuclideanLin ej‖ ≤ Matrix.spectralNorm M * ‖ej‖ :=
    Matrix.norm_toEuclideanLin_le_spectralNorm M ej
  rw [hej_norm, mul_one] at h2
  exact h1.trans h2

private theorem transpose_pow_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (Aᵀ) ^ k = (A ^ k)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ, Matrix.transpose_mul, ih]

private def lyapTerm {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (k : ℕ) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  A ^ k * E * Sigmaw * Eᵀ * (Aᵀ) ^ k

private theorem lyapTerm_succ {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (k : ℕ) :
    lyapTerm A E Sigmaw (k + 1) = A * lyapTerm A E Sigmaw k * Aᵀ := by
  rw [lyapTerm, lyapTerm, pow_succ' A k, pow_succ Aᵀ k]
  simp only [Matrix.mul_assoc]

private theorem posSemidef_congr {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosSemidef) :
    (B * Sigma * Bᵀ).PosSemidef := by
  have hherm : (B * Sigma * Bᵀ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply,
      star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hs := congrFun (congrFun hSigma.1 r) l
    simp only [Matrix.conjTranspose_apply, star_trivial] at hs
    rw [hs]
    ring
  refine ⟨hherm, fun x ↦ ?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hinner_x : ∀ i : Fin m, (x.sum fun j xj ↦ star (x i) * (B * Sigma * Bᵀ) i j * xj) =
      ∑ j : Fin m, x i * ((B * Sigma * Bᵀ) i j * x j) := fun i ↦ by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial]
    congr 1; ext j; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hinner_x i]
  let y : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm
    (fun a : Fin n ↦ ∑ i : Fin m, B i a * x i)
  have hy := hSigma.2 y
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hy
  have hinner_y : ∀ a : Fin n, (y.sum fun b yb ↦ star (y a) * Sigma a b * yb) =
      ∑ b : Fin n, (∑ i : Fin m, B i a * x i) * (Sigma a b * ∑ j : Fin m, B j b * x j) := fun a ↦ by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial, y, Finsupp.equivFunOnFinite_symm_apply_apply]
    congr 1; ext b; ring
  rw [Finset.sum_congr rfl fun a _ ↦ hinner_y a] at hy
  have heq : (∑ a : Fin n, ∑ b : Fin n,
      (∑ i : Fin m, B i a * x i) * (Sigma a b * ∑ j : Fin m, B j b * x j)) =
      ∑ i : Fin m, ∑ j : Fin m, x i * ((B * Sigma * Bᵀ) i j * x j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    -- LHS sums over (a, b, i, j); RHS sums over (i, j, b, a)
    conv_lhs =>
      arg 2; ext a; arg 2; ext b
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i; arg 2; ext a
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i; arg 2; ext j
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  linarith

private theorem lyapTerm_posSemidef {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef) (k : ℕ) :
    (lyapTerm A E Sigmaw k).PosSemidef := by
  have heq : lyapTerm A E Sigmaw k = (A ^ k * E) * Sigmaw * (A ^ k * E)ᵀ := by
    simp only [lyapTerm, Matrix.transpose_mul, transpose_pow_eq, Matrix.mul_assoc]
  rw [heq]
  exact posSemidef_congr (A ^ k * E) hSigma

private theorem lyapTerm_spectralNorm_le {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (k : ℕ) :
    Matrix.spectralNorm (lyapTerm A E Sigmaw k) ≤
      (Matrix.spectralNorm E ^ 2 * Matrix.spectralNorm Sigmaw) *
        (Matrix.spectralNorm A ^ 2) ^ k := by
  have h1 := Matrix.spectralNorm_mul_le (A ^ k * E * Sigmaw * Eᵀ) ((Aᵀ) ^ k)
  have h2 := Matrix.spectralNorm_mul_le (A ^ k * E * Sigmaw) Eᵀ
  have h3 := Matrix.spectralNorm_mul_le (A ^ k * E) Sigmaw
  have h4 := Matrix.spectralNorm_mul_le (A ^ k) E
  have hAk := spectralNorm_pow_le A k
  have hAtk : Matrix.spectralNorm ((Aᵀ) ^ k) ≤ Matrix.spectralNorm A ^ k := by
    rw [transpose_pow_eq, Matrix.spectralNorm_transpose]
    exact hAk
  have hEt : Matrix.spectralNorm Eᵀ = Matrix.spectralNorm E := Matrix.spectralNorm_transpose E
  have hAk_nn : 0 ≤ Matrix.spectralNorm A ^ k := pow_nonneg (Matrix.spectralNorm_nonneg A) k
  have hE_nn : 0 ≤ Matrix.spectralNorm E := Matrix.spectralNorm_nonneg E
  have hS_nn : 0 ≤ Matrix.spectralNorm Sigmaw := Matrix.spectralNorm_nonneg Sigmaw
  calc
    Matrix.spectralNorm (lyapTerm A E Sigmaw k)
      ≤ Matrix.spectralNorm (A ^ k * E * Sigmaw * Eᵀ) * Matrix.spectralNorm ((Aᵀ) ^ k) := h1
    _ ≤ (Matrix.spectralNorm (A ^ k * E * Sigmaw) * Matrix.spectralNorm Eᵀ) *
          Matrix.spectralNorm ((Aᵀ) ^ k) :=
        mul_le_mul_of_nonneg_right h2 (Matrix.spectralNorm_nonneg _)
    _ ≤ ((Matrix.spectralNorm (A ^ k * E) * Matrix.spectralNorm Sigmaw) * Matrix.spectralNorm Eᵀ) *
          Matrix.spectralNorm ((Aᵀ) ^ k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Matrix.spectralNorm_nonneg _))
          (Matrix.spectralNorm_nonneg _)
    _ ≤ (((Matrix.spectralNorm (A ^ k) * Matrix.spectralNorm E) * Matrix.spectralNorm Sigmaw) *
          Matrix.spectralNorm Eᵀ) * Matrix.spectralNorm ((Aᵀ) ^ k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4 (Matrix.spectralNorm_nonneg _))
            (Matrix.spectralNorm_nonneg _))
          (Matrix.spectralNorm_nonneg _)
    _ ≤ (((Matrix.spectralNorm A ^ k * Matrix.spectralNorm E) * Matrix.spectralNorm Sigmaw) *
          Matrix.spectralNorm E) * Matrix.spectralNorm A ^ k := by
        rw [hEt]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hAk hE_nn) hS_nn) hE_nn)
          hAtk (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hAk_nn hE_nn) hS_nn) hE_nn)
    _ = (Matrix.spectralNorm E ^ 2 * Matrix.spectralNorm Sigmaw) *
          (Matrix.spectralNorm A ^ 2) ^ k := by
        rw [← pow_mul, mul_comm 2 k, pow_mul]
        ring

private theorem lyapTerm_entry_summable {n_x n_w : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (hA : Matrix.spectralNorm A < 1)
    (i j : Fin n_x) :
    Summable (fun k : ℕ ↦ lyapTerm A E Sigmaw k i j) := by
  have hAnn : 0 ≤ Matrix.spectralNorm A := Matrix.spectralNorm_nonneg A
  have hAsq_lt : Matrix.spectralNorm A ^ 2 < 1 := by nlinarith
  have hgeom : Summable (fun k : ℕ ↦
      (Matrix.spectralNorm E ^ 2 * Matrix.spectralNorm Sigmaw) *
        (Matrix.spectralNorm A ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg _) hAsq_lt).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact (matrix_entry_abs_le_spectralNorm (lyapTerm A E Sigmaw k) i j).trans
    (lyapTerm_spectralNorm_le A E Sigmaw k)

private theorem summable_sum_univ {ι : Type*} [Fintype ι]
    {f : ι → ℕ → ℝ} (hf : ∀ i : ι, Summable (f i)) :
    Summable (fun k : ℕ ↦ ∑ i : ι, f i k) := by
  classical
  have h : ∀ S : Finset ι, Summable (fun k : ℕ ↦ ∑ i ∈ S, f i k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [summable_zero]
    | @insert a S ha ih =>
        have heq : (fun k : ℕ ↦ ∑ i ∈ insert a S, f i k) = fun k ↦ f a k + ∑ i ∈ S, f i k := by
          ext k
          rw [Finset.sum_insert ha]
        rw [heq]
        exact (hf a).add ih
  exact h Finset.univ

end Helpers

public section

/-! ### 1. State Evolution and Reachability (`Section III-A`) -/

/-- **Equation `(4)`**: Closed-form state evolution `x_t = A^t x_0 + H_t \bar{w}_t` of the
input-free discrete-time linear stochastic system `x_{t+1} = A x_t + E w_t`. -/
theorem linStateNoInput_eq {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) (w : ℕ → EuclideanSpace ℝ (Fin n_w)) (t : ℕ) :
    linStateNoInput A E x₀ w t =
      (A ^ t).toEuclideanLin x₀ +
        (blockControllabilityMatrix A E t).toEuclideanLin
          (flattenVec fun s : Fin t ↦ w s.1) := by
  induction t with
  | zero =>
      rw [linStateNoInput_zero, pow_zero, toEuclideanLin_one]
      have hH0 : (blockControllabilityMatrix A E 0).toEuclideanLin
          (flattenVec fun s : Fin 0 ↦ w s.1) = 0 := by
        ext i
        rw [toEuclideanLin_coord]
        simp
      rw [hH0, add_zero]
  | succ t ih =>
      rw [linStateNoInput_succ, ih, map_add, ← toEuclideanLin_mul, ← pow_succ', add_assoc]
      refine congrArg ((A ^ (t + 1)).toEuclideanLin x₀ + ·) ?_
      ext i
      rw [PiLp.add_apply, toEuclideanLin_coord, toEuclideanLin_coord, toEuclideanLin_coord]
      have hpair_rhs :
          (∑ p : Fin (t + 1) × Fin n_w,
            blockControllabilityMatrix A E (t + 1) i p *
              (flattenVec fun s : Fin (t + 1) ↦ w s.1).ofLp p) =
          ∑ s : Fin (t + 1), ∑ j : Fin n_w,
            ((A ^ (t - s.1)) * E) i j * (w s.1).ofLp j := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      have hpair_lhs :
          (∑ r : Fin n_x, A i r *
            (∑ p : Fin t × Fin n_w, blockControllabilityMatrix A E t r p *
              (flattenVec fun s : Fin t ↦ w s.1).ofLp p)) =
          ∑ s : Fin t, ∑ j : Fin n_w,
            ((A ^ (t - s.1)) * E) i j * (w s.1).ofLp j := by
        have hmul_in :
            (∑ r : Fin n_x, A i r *
              (∑ p : Fin t × Fin n_w, blockControllabilityMatrix A E t r p *
                (flattenVec fun s : Fin t ↦ w s.1).ofLp p)) =
            ∑ r : Fin n_x, ∑ p : Fin t × Fin n_w,
              A i r * (blockControllabilityMatrix A E t r p *
                (flattenVec fun s : Fin t ↦ w s.1).ofLp p) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
        rw [hmul_in, Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow : t - s.1 = (t - 1 - s.1) + 1 := by omega
        have hmat : ((A ^ (t - s.1)) * E) i j * (w s.1).ofLp j =
            ∑ r : Fin n_x, A i r * ((A ^ (t - 1 - s.1)) * E) r j * (w s.1).ofLp j := by
          rw [hpow, pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
          exact Finset.sum_mul (Finset.univ : Finset (Fin n_x)) _ _
        rw [hmat]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [blockControllabilityMatrix_apply, flattenVec_apply]
        ring
      have hexp_inner :
          (∑ j : Fin n_x, A i j *
            ((blockControllabilityMatrix A E t).toEuclideanLin
              (flattenVec fun s : Fin t ↦ w s.1)).ofLp j) =
          ∑ r : Fin n_x, A i r *
            (∑ p : Fin t × Fin n_w, blockControllabilityMatrix A E t r p *
              (flattenVec fun s : Fin t ↦ w s.1).ofLp p) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [toEuclideanLin_coord]
      rw [hexp_inner, hpair_rhs, hpair_lhs, Fin.sum_univ_castSucc]
      simp

/-- Specialized state expansion for `extendFin w` on a finite `t`-step disturbance tuple `w`. -/
theorem linStateNoInput_extendFin_eq {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n_x)) {t : ℕ}
    (w : Fin t → EuclideanSpace ℝ (Fin n_w)) :
    linStateNoInput A E x₀ (extendFin w) t =
      (A ^ t).toEuclideanLin x₀ +
        (blockControllabilityMatrix A E t).toEuclideanLin (flattenVec w) := by
  rw [linStateNoInput_eq]
  have hw : (fun s : Fin t ↦ extendFin w s.1) = w := by
    ext s i
    rw [extendFin_of_lt _ s.2]
  rw [hw]

/-- Reachability of the pair `(A, E)`: the `n_x`-step block controllability operator
`H_{n_x} = [A^{n_x - 1} E, \dots, E]` is surjective onto `\mathbb{R}^{n_x}` (equivalently has
full row rank `n_x`). -/
def IsReachable {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ) : Prop :=
  Function.Surjective (blockControllabilityMatrix A E n_x).toEuclideanLin

/-- Definitional unfolding lemma for `IsReachable`. -/
theorem IsReachable_def {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ) :
    IsReachable A E ↔
      Function.Surjective (blockControllabilityMatrix A E n_x).toEuclideanLin :=
  Iff.rfl

/-! ### 2. Trace Identity and Discrete-Time Lyapunov Equation (`eq. (10)–(11)`) -/

/-- **Equation `(10a)`**: Trace identity
`\mathrm{Tr}((I_t \otimes \Sigma_w) H_t^\top H_t) =`
`\sum_{k=0}^{t-1} \mathrm{Tr}(A^k E \Sigma_w E^\top (A^\top)^k)`. -/
theorem trace_kronecker_blockControllability {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (t : ℕ) :
    (((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) *
      (blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t).trace =
      ∑ k ∈ Finset.range t, (A ^ k * E * Sigmaw * Eᵀ * (Aᵀ) ^ k).trace := by
  have hlhs :
      (((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) *
        (blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t).trace =
      ∑ s : Fin t, ∑ j₁ : Fin n_w, ∑ j₂ : Fin n_w, ∑ i : Fin n_x,
        Sigmaw j₁ j₂ * ((A ^ (t - 1 - s.1)) * E) i j₂ * ((A ^ (t - 1 - s.1)) * E) i j₁ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      blockControllabilityMatrix_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have h1 : ∀ i : Fin n_x,
        (∑ p₂ : Fin t × Fin n_w,
          ((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) (s₁, j₁) p₂ *
            (∑ r : Fin n_x, (A ^ (t - 1 - p₂.1.1)) i r * E r p₂.2)) *
          (∑ r : Fin n_x, (A ^ (t - 1 - (s₁, j₁).1.1)) i r * E r (s₁, j₁).2) =
        ∑ p₂ : Fin t × Fin n_w,
          ((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) (s₁, j₁) p₂ *
            (∑ r : Fin n_x, (A ^ (t - 1 - p₂.1.1)) i r * E r p₂.2) *
            (∑ r : Fin n_x, (A ^ (t - 1 - s₁.1)) i r * E r j₁) := fun i ↦
      Finset.sum_mul (Finset.univ : Finset (Fin t × Fin n_w)) _ _
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hcollapse : (∑ s₂ : Fin t, ∑ i : Fin n_x,
        (if s₁ = s₂ then Sigmaw j₁ j₂ else 0) *
          (∑ r : Fin n_x, (A ^ (t - 1 - s₂.1)) i r * E r j₂) *
          (∑ r : Fin n_x, (A ^ (t - 1 - s₁.1)) i r * E r j₁)) =
        ∑ i : Fin n_x,
          Sigmaw j₁ j₂ * (∑ r : Fin n_x, (A ^ (t - 1 - s₁.1)) i r * E r j₂) *
            (∑ r : Fin n_x, (A ^ (t - 1 - s₁.1)) i r * E r j₁) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ite_mul, zero_mul]
    have hkron_sub :
        (∑ s₂ : Fin t, ∑ i : Fin n_x,
          ((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) (s₁, j₁) (s₂, j₂) *
            (∑ r : Fin n_x, (A ^ (t - 1 - s₂.1)) i r * E r j₂) *
            (∑ r : Fin n_x, (A ^ (t - 1 - s₁.1)) i r * E r j₁)) =
        ∑ s₂ : Fin t, ∑ i : Fin n_x,
          (if s₁ = s₂ then Sigmaw j₁ j₂ else 0) *
            (∑ r : Fin n_x, (A ^ (t - 1 - s₂.1)) i r * E r j₂) *
            (∑ r : Fin n_x, (A ^ (t - 1 - s₁.1)) i r * E r j₁) := by
      refine Finset.sum_congr rfl fun s₂ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
    exact hkron_sub.trans hcollapse
  have hterm : ∀ k : ℕ,
      (A ^ k * E * Sigmaw * Eᵀ * (Aᵀ) ^ k).trace =
        ∑ j₁ : Fin n_w, ∑ j₂ : Fin n_w, ∑ i : Fin n_x,
          Sigmaw j₁ j₂ * ((A ^ k) * E) i j₂ * ((A ^ k) * E) i j₁ := by
    intro k
    have heq : A ^ k * E * Sigmaw * Eᵀ * (Aᵀ) ^ k = (A ^ k * E) * (Sigmaw * (A ^ k * E)ᵀ) := by
      simp only [Matrix.transpose_mul, transpose_pow_eq, Matrix.mul_assoc]
    rw [heq, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    -- LHS sums over (j₁, i, j₂); swap inner (i, j₂) to (j₂, i)
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hlhs, ← Fin.sum_univ_eq_sum_range]
  have hrev : (∑ s : Fin t, ∑ j₁ : Fin n_w, ∑ j₂ : Fin n_w, ∑ i : Fin n_x,
      Sigmaw j₁ j₂ * ((A ^ (t - 1 - s.1)) * E) i j₂ * ((A ^ (t - 1 - s.1)) * E) i j₁) =
      ∑ s : Fin t, ∑ j₁ : Fin n_w, ∑ j₂ : Fin n_w, ∑ i : Fin n_x,
        Sigmaw j₁ j₂ * ((A ^ s.1) * E) i j₂ * ((A ^ s.1) * E) i j₁ := by
    have hcomp := Equiv.sum_comp (e := Fin.revPerm)
      (g := fun s : Fin t ↦ ∑ j₁ : Fin n_w, ∑ j₂ : Fin n_w, ∑ i : Fin n_x,
        Sigmaw j₁ j₂ * ((A ^ s.1) * E) i j₂ * ((A ^ s.1) * E) i j₁)
    have hval : ∀ s : Fin t, (Fin.revPerm s).1 = t - 1 - s.1 := fun s ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hcomp' : (∑ s : Fin t, ∑ j₁ : Fin n_w, ∑ j₂ : Fin n_w, ∑ i : Fin n_x,
        Sigmaw j₁ j₂ * ((A ^ (t - 1 - s.1)) * E) i j₂ * ((A ^ (t - 1 - s.1)) * E) i j₁) =
        ∑ s : Fin t, ∑ j₁ : Fin n_w, ∑ j₂ : Fin n_w, ∑ i : Fin n_x,
          Sigmaw j₁ j₂ * ((A ^ (Fin.revPerm s).1) * E) i j₂ * ((A ^ (Fin.revPerm s).1) * E) i j₁ :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hval s]
    exact hcomp'.trans hcomp
  rw [hrev]
  refine Finset.sum_congr rfl fun s _ ↦ (hterm s.1).symm

/-- Infinite series solution `P = \sum_{k=0}^\infty A^k E \Sigma_w E^\top (A^\top)^k` to the
discrete-time Lyapunov equation `A P A^\top - P + E \Sigma_w E^\top = 0` (`eq. (10)–(11)`). -/
noncomputable def discreteLyapunovSeries {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦ ∑' k : ℕ, lyapTerm A E Sigmaw k i j

/-- **Equation `(11)`**: For `\|A\| < 1`, `P = discreteLyapunovSeries A E Sigmaw` solves the
discrete-time Lyapunov equation `A P A^\top - P + E \Sigma_w E^\top = 0`. -/
theorem discreteLyapunovSeries_solve {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    (Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ) (hA : Matrix.spectralNorm A < 1) :
    A * discreteLyapunovSeries A E Sigmaw * Aᵀ -
      discreteLyapunovSeries A E Sigmaw + E * Sigmaw * Eᵀ = 0 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
    discreteLyapunovSeries, Matrix.of_apply]
  have hsum : ∀ l r : Fin n_x, Summable (fun k : ℕ ↦ lyapTerm A E Sigmaw k l r) :=
    fun l r ↦ lyapTerm_entry_summable E Sigmaw hA l r
  have hmul_sum :
      (∑ x : Fin n_x, (∑ x_1 : Fin n_x, A i x_1 * ∑' k : ℕ, lyapTerm A E Sigmaw k x_1 x) *
        Aᵀ x j) =
      ∑' k : ℕ, lyapTerm A E Sigmaw (k + 1) i j := by
    have h1 : ∀ x : Fin n_x,
        (∑ x_1 : Fin n_x, A i x_1 * ∑' k : ℕ, lyapTerm A E Sigmaw k x_1 x) * Aᵀ x j =
        ∑' k : ℕ, ∑ x_1 : Fin n_x, A i x_1 * lyapTerm A E Sigmaw k x_1 x * Aᵀ x j := by
      intro x
      rw [Finset.sum_mul]
      have hterm_sum : ∀ x_1 : Fin n_x,
          (A i x_1 * ∑' k : ℕ, lyapTerm A E Sigmaw k x_1 x) * Aᵀ x j =
            ∑' k : ℕ, A i x_1 * lyapTerm A E Sigmaw k x_1 x * Aᵀ x j := by
        intro x_1
        rw [← tsum_mul_left, ← tsum_mul_right]
      rw [Finset.sum_congr rfl fun x_1 _ ↦ hterm_sum x_1, ← Summable.tsum_finsetSum]
      intro x_1 _
      exact ((hsum x_1 x).mul_left _).mul_right _
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Summable.tsum_finsetSum]
    · refine tsum_congr fun k ↦ ?_
      rw [lyapTerm_succ]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    · intro x _
      refine summable_sum_univ fun x_1 ↦ ((hsum x_1 x).mul_left _).mul_right _
  have h0 : lyapTerm A E Sigmaw 0 i j = (E * Sigmaw * Eᵀ) i j := by
    rw [lyapTerm, pow_zero, pow_zero]
    simp
  simp only [Matrix.mul_apply] at h0
  rw [hmul_sum, ← (hsum i j).sum_add_tsum_nat_add 1, Finset.sum_range_one, h0]
  ring

/-- `discreteLyapunovSeries A E Sigmaw` is positive semidefinite whenever `Sigmaw` is positive
semidefinite and `\|A\| < 1`. -/
theorem discreteLyapunovSeries_posSemidef {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) :
    (discreteLyapunovSeries A E Sigmaw).PosSemidef := by
  have hherm : (discreteLyapunovSeries A E Sigmaw).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, discreteLyapunovSeries, Matrix.of_apply, star_trivial]
    refine tsum_congr fun k ↦ ?_
    have hk := (lyapTerm_posSemidef A E hSigma k).1
    have hji := congrFun (congrFun hk i) j
    simpa using hji
  refine ⟨hherm, fun x ↦ ?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hquad_lhs : (∑ i : Fin n_x, x.sum fun j xj ↦
      star (x i) * discreteLyapunovSeries A E Sigmaw i j * xj) =
      ∑ i : Fin n_x, ∑ j : Fin n_x, x i * discreteLyapunovSeries A E Sigmaw i j * x j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial]
  rw [hquad_lhs]
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ ∑ i : Fin n_x, ∑ j : Fin n_x,
      x i * lyapTerm A E Sigmaw k i j * x j := by
    intro k
    have hquad := (lyapTerm_posSemidef A E hSigma k).2 x
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hquad
    have hquad_k : (∑ i : Fin n_x, x.sum fun j xj ↦
        star (x i) * lyapTerm A E Sigmaw k i j * xj) =
        ∑ i : Fin n_x, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial]
    linarith
  have hsummable : Summable (fun k : ℕ ↦ ∑ i : Fin n_x, ∑ j : Fin n_x,
      x i * lyapTerm A E Sigmaw k i j * x j) := by
    refine summable_sum_univ fun i ↦ summable_sum_univ fun j ↦ ?_
    exact ((lyapTerm_entry_summable E Sigmaw hA i j).mul_left _).mul_right _
  have heq : (∑ i : Fin n_x, ∑ j : Fin n_x,
      x i * discreteLyapunovSeries A E Sigmaw i j * x j) =
      ∑' k : ℕ, ∑ i : Fin n_x, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j := by
    simp only [discreteLyapunovSeries, Matrix.of_apply]
    have h1 : ∀ i : Fin n_x,
        (∑ j : Fin n_x, x i * (∑' k : ℕ, lyapTerm A E Sigmaw k i j) * x j) =
        ∑' k : ℕ, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j := by
      intro i
      have h2 : ∀ j : Fin n_x,
          x i * (∑' k : ℕ, lyapTerm A E Sigmaw k i j) * x j =
            ∑' k : ℕ, x i * lyapTerm A E Sigmaw k i j * x j := by
        intro j
        rw [← tsum_mul_left, ← tsum_mul_right]
      rw [Finset.sum_congr rfl fun j _ ↦ h2 j, ← Summable.tsum_finsetSum]
      intro j _
      exact ((lyapTerm_entry_summable E Sigmaw hA i j).mul_left _).mul_right _
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Summable.tsum_finsetSum]
    intro i _
    exact summable_sum_univ fun j ↦
      ((lyapTerm_entry_summable E Sigmaw hA i j).mul_left _).mul_right _
  rw [heq]
  exact tsum_nonneg hterm_nonneg

/-- **Equation `(10b)`**: The finite-horizon trace
`\mathrm{Tr}((I_t \otimes \Sigma_w) H_t^\top H_t)` is bounded above by `\mathrm{Tr}(P)` where
`P = discreteLyapunovSeries A E Sigmaw`. -/
theorem trace_kronecker_blockControllability_le_lyapunov {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) (t : ℕ) :
    (((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ Sigmaw) *
      (blockControllabilityMatrix A E t)ᵀ * blockControllabilityMatrix A E t).trace ≤
      (discreteLyapunovSeries A E Sigmaw).trace := by
  rw [trace_kronecker_blockControllability]
  have htr_eq : (discreteLyapunovSeries A E Sigmaw).trace =
      ∑' k : ℕ, (lyapTerm A E Sigmaw k).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, discreteLyapunovSeries, Matrix.of_apply]
    rw [← Summable.tsum_finsetSum]
    intro i _
    exact lyapTerm_entry_summable E Sigmaw hA i i
  rw [htr_eq]
  have hsummable : Summable (fun k : ℕ ↦ (lyapTerm A E Sigmaw k).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact summable_sum_univ fun i ↦ lyapTerm_entry_summable E Sigmaw hA i i
  exact hsummable.sum_le_tsum (Finset.range t) fun k _ ↦
    (lyapTerm_posSemidef A E hSigma k).trace_nonneg

/-- Nonnegativity of `\mathrm{Tr}(discreteLyapunovSeries A E Sigmaw)` for `Sigmaw.PosSemidef`. -/
theorem discreteLyapunovSeries_trace_nonneg {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosSemidef)
    (hA : Matrix.spectralNorm A < 1) :
    0 ≤ (discreteLyapunovSeries A E Sigmaw).trace :=
  (discreteLyapunovSeries_posSemidef A E hSigma hA).trace_nonneg

/-- Positive definiteness `P \succ 0` of `P = discreteLyapunovSeries A E Sigmaw` when
`Sigmaw \succ 0`, `\|A\| < 1`, and `(A, E)` is reachable. -/
theorem discreteLyapunovSeries_posDef {n_x n_w : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (E : Matrix (Fin n_x) (Fin n_w) ℝ)
    {Sigmaw : Matrix (Fin n_w) (Fin n_w) ℝ} (hSigma : Sigmaw.PosDef)
    (hA : Matrix.spectralNorm A < 1) (hreach : IsReachable A E) :
    (discreteLyapunovSeries A E Sigmaw).PosDef := by
  have hpsd := discreteLyapunovSeries_posSemidef A E hSigma.posSemidef hA
  refine ⟨hpsd.1, fun x hx ↦ ?_⟩
  refine lt_of_le_of_ne (hpsd.2 x) ?_
  intro heq0
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at heq0
  have hquad0 : (∑ i : Fin n_x, x.sum fun j xj ↦
      star (x i) * discreteLyapunovSeries A E Sigmaw i j * xj) =
      ∑ i : Fin n_x, ∑ j : Fin n_x, x i * discreteLyapunovSeries A E Sigmaw i j * x j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [star_trivial]
  rw [hquad0] at heq0
  have hsum_eq0 : (∑' k : ℕ, ∑ i : Fin n_x, ∑ j : Fin n_x,
      x i * lyapTerm A E Sigmaw k i j * x j) = 0 := by
    have heq : (∑ i : Fin n_x, ∑ j : Fin n_x,
        x i * discreteLyapunovSeries A E Sigmaw i j * x j) =
        ∑' k : ℕ, ∑ i : Fin n_x, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j := by
      simp only [discreteLyapunovSeries, Matrix.of_apply]
      have h1 : ∀ i : Fin n_x,
          (∑ j : Fin n_x, x i * (∑' k : ℕ, lyapTerm A E Sigmaw k i j) * x j) =
          ∑' k : ℕ, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j := by
        intro i
        have h2 : ∀ j : Fin n_x,
            x i * (∑' k : ℕ, lyapTerm A E Sigmaw k i j) * x j =
              ∑' k : ℕ, x i * lyapTerm A E Sigmaw k i j * x j := by
          intro j
          rw [← tsum_mul_left, ← tsum_mul_right]
        rw [Finset.sum_congr rfl fun j _ ↦ h2 j, ← Summable.tsum_finsetSum]
        intro j _
        exact ((lyapTerm_entry_summable E Sigmaw hA i j).mul_left _).mul_right _
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Summable.tsum_finsetSum]
      intro i _
      exact summable_sum_univ fun j ↦
        ((lyapTerm_entry_summable E Sigmaw hA i j).mul_left _).mul_right _
    rw [← heq]
    exact heq0.symm
  have hsummable : Summable (fun k : ℕ ↦ ∑ i : Fin n_x, ∑ j : Fin n_x,
      x i * lyapTerm A E Sigmaw k i j * x j) := by
    refine summable_sum_univ fun i ↦ summable_sum_univ fun j ↦ ?_
    exact ((lyapTerm_entry_summable E Sigmaw hA i j).mul_left _).mul_right _
  have hnonneg : ∀ k : ℕ, 0 ≤ ∑ i : Fin n_x, ∑ j : Fin n_x,
      x i * lyapTerm A E Sigmaw k i j * x j := fun k ↦ by
    have hq := (lyapTerm_posSemidef A E hSigma.posSemidef k).2 x
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hq
    have hq_k : (∑ i : Fin n_x, x.sum fun j xj ↦
        star (x i) * lyapTerm A E Sigmaw k i j * xj) =
        ∑ i : Fin n_x, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial]
    linarith
  have hterm0 : ∀ k : ℕ, (∑ i : Fin n_x, ∑ j : Fin n_x,
      x i * lyapTerm A E Sigmaw k i j * x j) = 0 := by
    intro k
    by_contra hk
    have hpos : 0 < ∑ i : Fin n_x, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j :=
      lt_of_le_of_ne (hnonneg k) (Ne.symm hk)
    have hle := hsummable.le_tsum k (fun m _ ↦ hnonneg m)
    linarith
  have hvec0 : ∀ (s : Fin n_x) (r : Fin n_w),
      (∑ i : Fin n_x, blockControllabilityMatrix A E n_x i (s, r) * x i) = 0 := by
    intro s r
    let k : ℕ := n_x - 1 - s.1
    let y : Fin n_w → ℝ := fun a : Fin n_w ↦ ∑ i : Fin n_x, ((A ^ k) * E) i a * x i
    have hy_quad : (∑ a : Fin n_w, ∑ b : Fin n_w, y a * (Sigmaw a b * y b)) = 0 := by
      have hlyap_entry : ∀ i j : Fin n_x, lyapTerm A E Sigmaw k i j =
          ∑ a : Fin n_w, ∑ b : Fin n_w, ((A ^ k) * E) i a * Sigmaw a b * ((A ^ k) * E) j b := by
        intro i j
        have heq : lyapTerm A E Sigmaw k = (A ^ k * E) * Sigmaw * (A ^ k * E)ᵀ := by
          simp only [lyapTerm, Matrix.transpose_mul, transpose_pow_eq, Matrix.mul_assoc]
        rw [heq]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hconv : (∑ a : Fin n_w, ∑ b : Fin n_w, y a * (Sigmaw a b * y b)) =
          ∑ i : Fin n_x, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j := by
        have hlhs_expand :
            (∑ a : Fin n_w, ∑ b : Fin n_w, y a * (Sigmaw a b * y b)) =
            ∑ p : (Fin n_w × Fin n_w) × (Fin n_x × Fin n_x),
              ((A ^ k) * E) p.2.1 p.1.1 * x p.2.1 *
                (Sigmaw p.1.1 p.1.2 * (((A ^ k) * E) p.2.2 p.1.2 * x p.2.2)) := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [y]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        have hrhs_expand :
            (∑ i : Fin n_x, ∑ j : Fin n_x, x i * lyapTerm A E Sigmaw k i j * x j) =
            ∑ q : (Fin n_x × Fin n_x) × (Fin n_w × Fin n_w),
              x q.1.1 * (((A ^ k) * E) q.1.1 q.2.1 * Sigmaw q.2.1 q.2.2 *
                ((A ^ k) * E) q.1.2 q.2.2) * x q.1.2 := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hlyap_entry i j, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hlhs_expand, hrhs_expand,
          ← Equiv.sum_comp (Equiv.prodComm (Fin n_w × Fin n_w) (Fin n_x × Fin n_x))]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        ring
      rw [hconv, hterm0 k]
    have hy0 : y = 0 := by
      by_contra hne
      let yF : Fin n_w →₀ ℝ := Finsupp.equivFunOnFinite.symm y
      have hyF_ne : yF ≠ 0 := by
        intro h0
        apply hne
        ext a
        have ha := congrArg (fun f : Fin n_w →₀ ℝ ↦ f a) h0
        simpa [yF] using ha
      have hpos := hSigma.2 hyF_ne
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hpos
      have hy_pos : (∑ a : Fin n_w, yF.sum fun b yb ↦ star (yF a) * Sigmaw a b * yb) =
          ∑ a : Fin n_w, ∑ b : Fin n_w, y a * (Sigmaw a b * y b) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp only [star_trivial, yF, Finsupp.equivFunOnFinite_symm_apply_apply]
        congr 1; ext b; ring
      linarith
    have hyr := congrFun hy0 r
    dsimp [y, k] at hyr
    exact hyr
  let xEucl : EuclideanSpace ℝ (Fin n_x) := WithLp.toLp 2 (fun i : Fin n_x ↦ x i)
  have hxEucl_ne : xEucl ≠ 0 := by
    intro h0
    apply hx
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n_x) ↦ z.ofLp i) h0
    simpa [xEucl] using hi
  obtain ⟨z, hz⟩ := hreach xEucl
  have hinner0 : inner ℝ xEucl ((blockControllabilityMatrix A E n_x).toEuclideanLin z) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, toEuclideanLin_coord]
    have hmul :
        (∑ i : Fin n_x,
          (∑ p : Fin n_x × Fin n_w, blockControllabilityMatrix A E n_x i p * z.ofLp p) *
            xEucl.ofLp i) =
        ∑ i : Fin n_x, ∑ p : Fin n_x × Fin n_w,
          blockControllabilityMatrix A E n_x i p * z.ofLp p * xEucl.ofLp i := by
      congr 1; ext i; exact Finset.sum_mul (Finset.univ : Finset (Fin n_x × Fin n_w)) _ _
    rw [hmul, Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have heq : (∑ i : Fin n_x,
        blockControllabilityMatrix A E n_x i p * z.ofLp p * xEucl.ofLp i) =
        (∑ i : Fin n_x, blockControllabilityMatrix A E n_x i p * x i) * z.ofLp p := by
      rw [Finset.sum_mul]
      congr 1; ext i
      change blockControllabilityMatrix A E n_x i p * z.ofLp p * x i =
        blockControllabilityMatrix A E n_x i p * x i * z.ofLp p
      ring
    rw [heq, hvec0 p.1 p.2, zero_mul]
  rw [hz] at hinner0
  exact hxEucl_ne (inner_self_eq_zero.mp hinner0)

end

end Papers.arxiv_2204_07329
