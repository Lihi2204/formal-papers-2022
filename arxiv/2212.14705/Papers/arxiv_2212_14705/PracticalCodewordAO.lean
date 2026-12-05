module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2212_14705.NearFieldModel

/-!
# Alternating Optimization for Near-Field Practical Hybrid Codeword Design

This module formalizes Section IV and Algorithm 2 of *Hierarchical Beam Training for Extremely
Large-Scale MIMO: From Far-Field to Near-Field* (`arXiv:2212.14705v1`), covering the hybrid
digital-analog quantized-phase codeword approximation problem `(P2)`, its alternating digital
least-squares (`(P2.1)`, `eq. FBB`) and row-separable quantized-phase analog (`(P2.2)`, `eq. P2_3`)
subproblems, coordinate-wise phase search (`eq. FRF`), monotone objective descent of Algorithm 2,
and exhaustive versus coordinate-wise search complexity bounds.

## Main declarations

- `practicalObjSq`, `practicalCodeword`, `practicalObjSq_eq_norm_sub_practicalCodeword`,
  `practicalCodeword_alternatingCodewordAO_obj_le`: Hybrid codeword approximation objective
  $\|{\bf v} - {\bf F}_{\rm RF}{\bf f}_{\rm BB}\|_2^2$ (`(P2)`), synthesized practical codeword
  ${\bf v}_{\rm p} = {\bf F}_{\rm RF}{\bf f}_{\rm BB}$, and descent bound for Algorithm 2 output.
- `digitalLeastSquaresSol`, `digitalLeastSquares_normal_eq`, `digitalLeastSquares_pythagoras`,
  `digitalLeastSquares_optimal`: Closed-form least-squares digital precoder
  $\hat{\bf f}_{\rm BB} = ({\bf F}_{\rm RF}^H {\bf F}_{\rm RF})^{-1} {\bf F}_{\rm RF}^H {\bf v}$
  (`eq. FBB`), normal equations, Pythagorean decomposition, and global optimality for `(P2.1)`.
- `rowPhaseResidual`, `practicalObjSq_eq_sum_rows`: Row-wise separable decomposition (`eq. P2_3`)
  of the analog phase-shifter subproblem `(P2.2)` into $N$ independent per-antenna subproblems.
- `analogCoordUpdate`, `analogRowSweep`, `analogMatrixSweep`, `alternatingCodewordAO`:
  Coordinate-wise quantized phase search over $\Phi_b$, row and matrix sweeps, and the $T_{\max}$-
  iteration alternating optimization procedure (Algorithm 2), with quantized-phase feasibility
  preservation (`isQuantizedPhaseMatrix_alternatingCodewordAO`) and monotone objective descent
  (`analogCoordUpdate_nonincreasing`, `analogMatrixSweep_nonincreasing`,
  `alternatingCodewordAO_nonincreasing`).
- `exhaustivePhaseSearchCount`, `coordinatePhaseSearchCount`, `exhaustivePhaseSearchCount_eq_pow`,
  `exhaustivePhaseSearchCount_four_thirtytwo`, `coordinatePhaseSearchCount_lt_exhaustive`,
  `coordinatePhaseSearchCount_four_thirtytwo_lt`: Search complexity counts $(2^b)^{N_{\rm RF}} =
  2^{b N_{\rm RF}}$ and $P_{\max} N N_{\rm RF} 2^b$, strict comparison bounds showing
  coordinate-wise search beats exhaustive per-row search across $N$ rows, and the $(b, N_{\rm RF}) =
  (4, 32)$ instantiation $2^{128}$.

## Source correspondence

- Hybrid quantized-phase practical codeword design problem `(P2)`, Section II-C.
- Alternating digital least-squares subproblem `(P2.1)`, analog phase-shifter
  subproblem `(P2.2)`, per-row subproblem, row update,
  Algorithm 2, and search complexity comparison, Section IV.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14705

open scoped BigOperators ComplexConjugate

/-- Synthesized practical hybrid codeword ${\bf v}_{\rm p} = {\bf F}_{\rm RF} {\bf f}_{\rm BB}
\in \mathbb{C}^N$ (`P2`). -/
noncomputable def practicalCodeword {N N_RF : ℕ} (F_RF : Matrix (Fin N) (Fin N_RF) ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (F_RF.mulVec f_BB.ofLp)

theorem practicalCodeword_def {N N_RF : ℕ} (F_RF : Matrix (Fin N) (Fin N_RF) ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) :
    practicalCodeword F_RF f_BB = WithLp.toLp 2 (F_RF.mulVec f_BB.ofLp) := rfl

@[simp]
theorem practicalCodeword_apply {N N_RF : ℕ} (F_RF : Matrix (Fin N) (Fin N_RF) ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (n : Fin N) :
    practicalCodeword F_RF f_BB n = ∑ i : Fin N_RF, F_RF n i * f_BB i := rfl

/-- Squared Euclidean approximation objective $\|{\bf v} - {\bf F}_{\rm RF} {\bf f}_{\rm BB}\|_2^2$
of the practical codeword design problem (`P2`), (`P2.1`), and (`P2.2`). -/
noncomputable def practicalObjSq {N N_RF : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) (f_BB : EuclideanSpace ℂ (Fin N_RF)) : ℝ :=
  ‖v - WithLp.toLp 2 (F_RF.mulVec f_BB.ofLp)‖ ^ 2

theorem practicalObjSq_def {N N_RF : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) (f_BB : EuclideanSpace ℂ (Fin N_RF)) :
    practicalObjSq v F_RF f_BB = ‖v - WithLp.toLp 2 (F_RF.mulVec f_BB.ofLp)‖ ^ 2 := rfl

/-- The squared practical objective equals $\|{\bf v} - {\bf v}_{\rm p}\|_2^2$ for the
synthesized practical codeword ${\bf v}_{\rm p} = {\bf F}_{\rm RF} {\bf f}_{\rm BB}$. -/
theorem practicalObjSq_eq_norm_sub_practicalCodeword {N N_RF : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) (f_BB : EuclideanSpace ℂ (Fin N_RF)) :
    practicalObjSq v F_RF f_BB = ‖v - practicalCodeword F_RF f_BB‖ ^ 2 := rfl

/-- The practical codeword approximation objective is always nonnegative. -/
theorem practicalObjSq_nonneg {N N_RF : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) (f_BB : EuclideanSpace ℂ (Fin N_RF)) :
    0 ≤ practicalObjSq v F_RF f_BB :=
  sq_nonneg _

/-! ### Digital Beamforming Subproblem `(P2.1)` -/

/-- Closed-form least-squares digital beamforming vector
$\hat{\bf f}_{\rm BB} = ({\bf F}_{\rm RF}^H {\bf F}_{\rm RF})^{-1} {\bf F}_{\rm RF}^H {\bf v}$
for `(P2.1)` (`eq. FBB`). -/
noncomputable def digitalLeastSquaresSol {N N_RF : ℕ}
    (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N_RF) :=
  WithLp.toLp 2 ((F_RF.conjTranspose * F_RF)⁻¹.mulVec (F_RF.conjTranspose.mulVec v.ofLp))

theorem digitalLeastSquaresSol_def {N N_RF : ℕ}
    (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    digitalLeastSquaresSol F_RF v =
      WithLp.toLp 2
        ((F_RF.conjTranspose * F_RF)⁻¹.mulVec (F_RF.conjTranspose.mulVec v.ofLp)) := rfl

/-- Normal equations for the digital least-squares precoder (`eq. FBB`): whenever the Gram matrix
${\bf F}_{\rm RF}^H {\bf F}_{\rm RF}$ is invertible, the residual
${\bf v} - {\bf F}_{\rm RF}\hat{\bf f}_{\rm BB}$ is orthogonal to the columns of
${\bf F}_{\rm RF}$. -/
theorem digitalLeastSquares_normal_eq {N N_RF : ℕ}
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hG : IsUnit (F_RF.conjTranspose * F_RF))
    (v : EuclideanSpace ℂ (Fin N)) :
    F_RF.conjTranspose.mulVec (v.ofLp - F_RF.mulVec (digitalLeastSquaresSol F_RF v).ofLp) = 0 := by
  have hdet : IsUnit (F_RF.conjTranspose * F_RF).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hmul :
      F_RF.conjTranspose.mulVec (F_RF.mulVec (digitalLeastSquaresSol F_RF v).ofLp) =
        F_RF.conjTranspose.mulVec v.ofLp := by
    rw [digitalLeastSquaresSol_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub, hmul, sub_self]

/-- Pythagorean decomposition for `(P2.1)`: when ${\bf F}_{\rm RF}^H {\bf F}_{\rm RF}$ is
invertible, any digital precoder ${\bf f}_{\rm BB}$ satisfies
$\|{\bf v} - {\bf F}_{\rm RF}{\bf f}_{\rm BB}\|_2^2 =
\|{\bf v} - {\bf F}_{\rm RF}\hat{\bf f}_{\rm BB}\|_2^2 +
\|{\bf F}_{\rm RF}({\bf f}_{\rm BB} - \hat{\bf f}_{\rm BB})\|_2^2$. -/
theorem digitalLeastSquares_pythagoras {N N_RF : ℕ}
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hG : IsUnit (F_RF.conjTranspose * F_RF))
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF)) :
    practicalObjSq v F_RF f_BB =
      practicalObjSq v F_RF (digitalLeastSquaresSol F_RF v) +
        ‖WithLp.toLp 2 (F_RF.mulVec (f_BB.ofLp - (digitalLeastSquaresSol F_RF v).ofLp))‖ ^ 2 := by
  set f_hat := digitalLeastSquaresSol F_RF v
  set res : EuclideanSpace ℂ (Fin N) := v - WithLp.toLp 2 (F_RF.mulVec f_hat.ofLp)
  set diff : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 (F_RF.mulVec (f_BB.ofLp - f_hat.ofLp))
  have hsplit : v - WithLp.toLp 2 (F_RF.mulVec f_BB.ofLp) = res - diff := by
    ext n
    simp only [res, diff, PiLp.sub_apply, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have horth_left : inner ℂ diff res = 0 := by
    rw [PiLp.inner_apply]
    have hterm :
        ∀ n : Fin N, inner ℂ (diff n) (res n) =
          ∑ i : Fin N_RF,
            starRingEnd ℂ (f_BB i - f_hat i) * (starRingEnd ℂ (F_RF n i) * res n) := by
      intro n
      have hdiff_n :
          starRingEnd ℂ (diff n) =
            ∑ i : Fin N_RF, starRingEnd ℂ (F_RF n i) * starRingEnd ℂ (f_BB i - f_hat i) := by
        simp only [diff, Matrix.mulVec, dotProduct, Pi.sub_apply, map_sum, map_mul]
      rw [RCLike.inner_apply, hdiff_n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hnorm_i := congr_fun (digitalLeastSquares_normal_eq hG v) i
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
      Pi.zero_apply] at hnorm_i
    have hsum_eq :
        (∑ n : Fin N, starRingEnd ℂ (F_RF n i) * res n) =
          ∑ n : Fin N, starRingEnd ℂ (F_RF n i) * (v.ofLp - F_RF.mulVec f_hat.ofLp) n := rfl
    rw [hsum_eq, hnorm_i, mul_zero]
  have horth_real : inner ℝ res diff = 0 := by
    rw [PiLp.inner_apply]
    have hre :
        (∑ n : Fin N, inner ℝ (res n) (diff n)) =
          RCLike.re (inner ℂ res diff) := by
      rw [PiLp.inner_apply, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [real_inner_eq_re_inner (𝕜 := ℂ)]
    have hconj : inner ℂ res diff = starRingEnd ℂ (inner ℂ diff res) :=
      (inner_conj_symm res diff).symm
    rw [hre, hconj, horth_left, map_zero, map_zero]
  rw [practicalObjSq_def, practicalObjSq_def, hsplit, norm_sub_sq_real, horth_real]
  dsimp [res, diff]
  ring

/-- Global optimality of $\hat{\bf f}_{\rm BB}$ (`eq. FBB`) for the digital beamforming subproblem
`(P2.1)` whenever ${\bf F}_{\rm RF}^H {\bf F}_{\rm RF}$ is invertible. -/
theorem digitalLeastSquares_optimal {N N_RF : ℕ}
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hG : IsUnit (F_RF.conjTranspose * F_RF))
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF)) :
    practicalObjSq v F_RF (digitalLeastSquaresSol F_RF v) ≤ practicalObjSq v F_RF f_BB := by
  have hpyth := digitalLeastSquares_pythagoras hG v f_BB
  have hnonneg :
      0 ≤ ‖WithLp.toLp 2 (F_RF.mulVec (f_BB.ofLp - (digitalLeastSquaresSol F_RF v).ofLp))‖ ^ 2 :=
    sq_nonneg _
  linarith

/-! ### Row-Wise Separable Analog Phase-Shifter Subproblem `(P2.2)` -/

/-- Squared residual $\bigl|[{\bf v}]_n - \sum_{i=1}^{N_{\rm RF}} [{\bf F}_{\rm RF}]_{n,i}
[{\bf f}_{\rm BB}]_i\bigr|^2$ of the $n$-th row subproblem (`eq. P2_3`). -/
noncomputable def rowPhaseResidual {N_RF : ℕ} (v_n : ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (row : Fin N_RF → ℂ) : ℝ :=
  ‖v_n - ∑ i : Fin N_RF, row i * f_BB i‖ ^ 2

theorem rowPhaseResidual_def {N_RF : ℕ} (v_n : ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (row : Fin N_RF → ℂ) :
    rowPhaseResidual v_n f_BB row = ‖v_n - ∑ i : Fin N_RF, row i * f_BB i‖ ^ 2 := rfl

@[simp]
theorem rowPhaseResidual_apply {N_RF : ℕ} (v_n : ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (row : Fin N_RF → ℂ) :
    rowPhaseResidual v_n f_BB row = ‖v_n - ∑ i : Fin N_RF, row i * f_BB i‖ ^ 2 := rfl

/-- Row-wise separability of `(P2.2)` (`eq. P2_3`): the squared hybrid codeword error decomposes
as the sum of the $N$ independent per-antenna residuals. -/
theorem practicalObjSq_eq_sum_rows {N N_RF : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) (f_BB : EuclideanSpace ℂ (Fin N_RF)) :
    practicalObjSq v F_RF f_BB =
      ∑ n : Fin N, rowPhaseResidual (v n) f_BB (fun i ↦ F_RF n i) := by
  rw [practicalObjSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [PiLp.sub_apply, Matrix.mulVec, dotProduct, rowPhaseResidual_apply]

/-! ### Coordinate-Wise Phase Search and Algorithm 2 Monotone Descent -/

/-- Constructive minimizer index over a nonempty `Fin m` for a real-valued objective. -/
noncomputable def argminFin : ∀ {m : ℕ}, 0 < m → (Fin m → ℝ) → Fin m
  | 0, hm, _ => False.elim (Nat.lt_irrefl 0 hm)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 2, _, f =>
    let prev := argminFin (Nat.zero_lt_succ k) (fun i : Fin (k + 1) ↦ f i.castSucc)
    let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    if f last ≤ f prev.castSucc then last else prev.castSucc

private theorem argminFin_spec : ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (j : Fin m),
    f (argminFin hm f) ≤ f j
  | 0, hm, _, _ => False.elim (Nat.lt_irrefl 0 hm)
  | 1, _, f, j => by
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [argminFin, hj]
  | k + 2, _, f, j => by
    simp only [argminFin]
    have hprev := argminFin_spec (Nat.zero_lt_succ k) (fun i : Fin (k + 1) ↦ f i.castSucc)
    split_ifs with hle
    · refine Fin.lastCases le_rfl (fun i ↦ le_trans hle (hprev i)) j
    · refine Fin.lastCases (le_of_not_ge hle) (fun i ↦ hprev i) j

/-- Optimal $b$-bit quantized phase index minimizing the $n$-th row residual with respect to
coordinate $i$ (`Algorithm 2`, Step 6). -/
noncomputable def bestPhaseIndex {N_RF : ℕ} (b : ℕ) (v_n : ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (row : Fin N_RF → ℂ) (i : Fin N_RF) : Fin (2 ^ b) :=
  argminFin (Nat.two_pow_pos b) fun k : Fin (2 ^ b) ↦
    rowPhaseResidual v_n f_BB
      (fun j ↦ if j = i then Complex.exp (Complex.I * (quantizedPhase b k : ℂ)) else row j)

theorem bestPhaseIndex_def {N_RF : ℕ} (b : ℕ) (v_n : ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (row : Fin N_RF → ℂ) (i : Fin N_RF) :
    bestPhaseIndex b v_n f_BB row i =
      argminFin (Nat.two_pow_pos b) fun k : Fin (2 ^ b) ↦
        rowPhaseResidual v_n f_BB
          (fun j ↦
            if j = i then Complex.exp (Complex.I * (quantizedPhase b k : ℂ)) else row j) := rfl

private theorem bestPhaseIndex_le {N_RF : ℕ} (b : ℕ) (v_n : ℂ)
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (row : Fin N_RF → ℂ) (i : Fin N_RF)
    (k : Fin (2 ^ b)) :
    rowPhaseResidual v_n f_BB
      (fun j ↦
        if j = i then
          Complex.exp (Complex.I * (quantizedPhase b (bestPhaseIndex b v_n f_BB row i) : ℂ))
        else row j) ≤
      rowPhaseResidual v_n f_BB
        (fun j ↦ if j = i then Complex.exp (Complex.I * (quantizedPhase b k : ℂ)) else row j) :=
  argminFin_spec (Nat.two_pow_pos b)
    (fun k' : Fin (2 ^ b) ↦
      rowPhaseResidual v_n f_BB
        (fun j ↦ if j = i then Complex.exp (Complex.I * (quantizedPhase b k' : ℂ)) else row j))
    k

/-- Single coordinate update of entry $(n, i)$ of ${\bf F}_{\rm RF}$ over the $b$-bit quantized
phase alphabet $\Phi_b$ (`Algorithm 2`, Step 6; `eq. FRF`). -/
noncomputable def analogCoordUpdate {N N_RF : ℕ} (b : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ)
    (n : Fin N) (i : Fin N_RF) : Matrix (Fin N) (Fin N_RF) ℂ :=
  let k := bestPhaseIndex b (v n) f_BB (fun j ↦ F_RF n j) i
  Matrix.of fun n' i' ↦
    if n' = n ∧ i' = i then Complex.exp (Complex.I * (quantizedPhase b k : ℂ))
    else F_RF n' i'

theorem analogCoordUpdate_def {N N_RF : ℕ} (b : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ)
    (n : Fin N) (i : Fin N_RF) :
    analogCoordUpdate b v f_BB F_RF n i =
      let k := bestPhaseIndex b (v n) f_BB (fun j ↦ F_RF n j) i
      Matrix.of fun n' i' ↦
        if n' = n ∧ i' = i then Complex.exp (Complex.I * (quantizedPhase b k : ℂ))
        else F_RF n' i' := rfl

/-- Single coordinate phase update preserves the $b$-bit quantized-phase constraint on
${\bf F}_{\rm RF}$. -/
theorem isQuantizedPhaseMatrix_analogCoordUpdate {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF)
    (n : Fin N) (i : Fin N_RF) :
    IsQuantizedPhaseMatrix b (analogCoordUpdate b v f_BB F_RF n i) := by
  intro n' i'
  rw [analogCoordUpdate_def, Matrix.of_apply]
  split_ifs with h
  · exact ⟨bestPhaseIndex b (v n) f_BB (fun j ↦ F_RF n j) i, rfl⟩
  · exact hF n' i'

/-- Single coordinate phase update never increases `practicalObjSq` when ${\bf F}_{\rm RF}$
satisfies the $b$-bit quantized-phase constraint. -/
theorem analogCoordUpdate_nonincreasing {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF)
    (n : Fin N) (i : Fin N_RF) :
    practicalObjSq v (analogCoordUpdate b v f_BB F_RF n i) f_BB ≤ practicalObjSq v F_RF f_BB := by
  rw [practicalObjSq_eq_sum_rows, practicalObjSq_eq_sum_rows]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [analogCoordUpdate_def]
  simp only [Matrix.of_apply]
  set kBest := bestPhaseIndex b (v n) f_BB (fun j ↦ F_RF n j) i
  by_cases hm : m = n
  · subst hm
    have hrow :
        (fun i' : Fin N_RF ↦
          if m = m ∧ i' = i then Complex.exp (Complex.I * (quantizedPhase b kBest : ℂ))
          else F_RF m i') =
        (fun i' : Fin N_RF ↦
          if i' = i then Complex.exp (Complex.I * (quantizedPhase b kBest : ℂ))
          else F_RF m i') := by
      ext i'
      simp
    rw [hrow]
    obtain ⟨k₀, hk₀⟩ := hF m i
    have hopt := bestPhaseIndex_le b (v m) f_BB (fun j ↦ F_RF m j) i k₀
    have hself :
        (fun j : Fin N_RF ↦
          if j = i then Complex.exp (Complex.I * (quantizedPhase b k₀ : ℂ)) else F_RF m j) =
        (fun j : Fin N_RF ↦ F_RF m j) := by
      ext j
      split_ifs with hj
      · subst hj
        exact hk₀.symm
      · rfl
    rw [hself] at hopt
    exact hopt
  · have hrow :
        (fun i' : Fin N_RF ↦
          if m = n ∧ i' = i then Complex.exp (Complex.I * (quantizedPhase b kBest : ℂ))
          else F_RF m i') =
        (fun i' : Fin N_RF ↦ F_RF m i') := by
      ext i'
      simp [hm]
    rw [hrow]

private theorem foldl_step_invariant_and_le {α β : Type*} (l : List β) (step : α → β → α)
    (P : α → Prop) (obj : α → ℝ)
    (hstep : ∀ a x, P a → P (step a x) ∧ obj (step a x) ≤ obj a)
    {a₀ : α} (ha₀ : P a₀) :
    P (l.foldl step a₀) ∧ obj (l.foldl step a₀) ≤ obj a₀ := by
  induction l generalizing a₀ with
  | nil => exact ⟨ha₀, le_rfl⟩
  | cons x xs ih =>
    obtain ⟨hP1, hle1⟩ := hstep a₀ x ha₀
    obtain ⟨hP2, hle2⟩ := ih hP1
    exact ⟨hP2, le_trans hle2 hle1⟩

/-- Sequential coordinate sweep across all RF chains $i = 1, \dots, N_{\rm RF}$ in row $n$
(`Algorithm 2`, Steps 5–7; `eq. FRF`). -/
noncomputable def analogRowSweep {N N_RF : ℕ} (b : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ)
    (n : Fin N) : Matrix (Fin N) (Fin N_RF) ℂ :=
  (List.finRange N_RF).foldl (fun F i ↦ analogCoordUpdate b v f_BB F n i) F_RF

theorem analogRowSweep_def {N N_RF : ℕ} (b : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ)
    (n : Fin N) :
    analogRowSweep b v f_BB F_RF n =
      (List.finRange N_RF).foldl (fun F i ↦ analogCoordUpdate b v f_BB F n i) F_RF := rfl

private theorem analogRowSweep_invariant_and_le {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF)
    (n : Fin N) :
    IsQuantizedPhaseMatrix b (analogRowSweep b v f_BB F_RF n) ∧
      practicalObjSq v (analogRowSweep b v f_BB F_RF n) f_BB ≤ practicalObjSq v F_RF f_BB :=
  foldl_step_invariant_and_le (List.finRange N_RF)
    (fun F i ↦ analogCoordUpdate b v f_BB F n i)
    (IsQuantizedPhaseMatrix b) (fun F ↦ practicalObjSq v F f_BB)
    (fun _ i h ↦
      ⟨isQuantizedPhaseMatrix_analogCoordUpdate v f_BB h n i,
        analogCoordUpdate_nonincreasing v f_BB h n i⟩)
    hF

/-- Row sweep across $i = 1, \dots, N_{\rm RF}$ preserves `IsQuantizedPhaseMatrix`. -/
theorem isQuantizedPhaseMatrix_analogRowSweep {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF)
    (n : Fin N) :
    IsQuantizedPhaseMatrix b (analogRowSweep b v f_BB F_RF n) :=
  (analogRowSweep_invariant_and_le v f_BB hF n).1

/-- Row sweep across $i = 1, \dots, N_{\rm RF}$ never increases `practicalObjSq`. -/
theorem analogRowSweep_nonincreasing {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF)
    (n : Fin N) :
    practicalObjSq v (analogRowSweep b v f_BB F_RF n) f_BB ≤ practicalObjSq v F_RF f_BB :=
  (analogRowSweep_invariant_and_le v f_BB hF n).2

/-- Full matrix coordinate sweep across all antennas $n = 1, \dots, N$ and RF chains
$i = 1, \dots, N_{\rm RF}$ (`Algorithm 2`, Steps 4–8). -/
noncomputable def analogMatrixSweep {N N_RF : ℕ} (b : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) :
    Matrix (Fin N) (Fin N_RF) ℂ :=
  (List.finRange N).foldl (fun F n ↦ analogRowSweep b v f_BB F n) F_RF

theorem analogMatrixSweep_def {N N_RF : ℕ} (b : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) :
    analogMatrixSweep b v f_BB F_RF =
      (List.finRange N).foldl (fun F n ↦ analogRowSweep b v f_BB F n) F_RF := rfl

private theorem analogMatrixSweep_invariant_and_le {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF) :
    IsQuantizedPhaseMatrix b (analogMatrixSweep b v f_BB F_RF) ∧
      practicalObjSq v (analogMatrixSweep b v f_BB F_RF) f_BB ≤ practicalObjSq v F_RF f_BB :=
  foldl_step_invariant_and_le (List.finRange N)
    (fun F n ↦ analogRowSweep b v f_BB F n)
    (IsQuantizedPhaseMatrix b) (fun F ↦ practicalObjSq v F f_BB)
    (fun _ n h ↦ analogRowSweep_invariant_and_le v f_BB h n)
    hF

/-- Full matrix coordinate sweep preserves `IsQuantizedPhaseMatrix`. -/
theorem isQuantizedPhaseMatrix_analogMatrixSweep {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF) :
    IsQuantizedPhaseMatrix b (analogMatrixSweep b v f_BB F_RF) :=
  (analogMatrixSweep_invariant_and_le v f_BB hF).1

/-- Full matrix coordinate sweep never increases `practicalObjSq` (unconditionally in
${\bf f}_{\rm BB}$). -/
theorem analogMatrixSweep_nonincreasing {N N_RF b : ℕ}
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF) :
    practicalObjSq v (analogMatrixSweep b v f_BB F_RF) f_BB ≤ practicalObjSq v F_RF f_BB :=
  (analogMatrixSweep_invariant_and_le v f_BB hF).2

/-- Inner analog loop executing up to $P_{\max}$ matrix coordinate sweeps with fixed-point early
stopping (`Algorithm 2`, Steps 3–13). -/
noncomputable def analogInnerLoop {N N_RF : ℕ} (b P_max : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) :
    Matrix (Fin N) (Fin N_RF) ℂ :=
  Nat.recOn P_max F_RF fun _ F_curr ↦
    let F_next := analogMatrixSweep b v f_BB F_curr
    if F_next = F_curr then F_curr else F_next

theorem analogInnerLoop_zero {N N_RF : ℕ} (b : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) :
    analogInnerLoop b 0 v f_BB F_RF = F_RF := rfl

theorem analogInnerLoop_succ {N N_RF : ℕ} (b P_max : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (f_BB : EuclideanSpace ℂ (Fin N_RF)) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) :
    analogInnerLoop b (P_max + 1) v f_BB F_RF =
      let F_curr := analogInnerLoop b P_max v f_BB F_RF
      let F_next := analogMatrixSweep b v f_BB F_curr
      if F_next = F_curr then F_curr else F_next := rfl

private theorem analogInnerLoop_invariant_and_le {N N_RF b : ℕ} (P_max : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) (f_BB : EuclideanSpace ℂ (Fin N_RF))
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF) :
    IsQuantizedPhaseMatrix b (analogInnerLoop b P_max v f_BB F_RF) ∧
      practicalObjSq v (analogInnerLoop b P_max v f_BB F_RF) f_BB ≤ practicalObjSq v F_RF f_BB := by
  induction P_max with
  | zero => exact ⟨hF, le_rfl⟩
  | succ p ih =>
    obtain ⟨hFp, hlep⟩ := ih
    rw [analogInnerLoop_succ]
    dsimp only
    split_ifs with heq
    · exact ⟨hFp, hlep⟩
    · obtain ⟨hFnext, hlenext⟩ := analogMatrixSweep_invariant_and_le v f_BB hFp
      exact ⟨hFnext, le_trans hlenext hlep⟩

/-- One outer iteration of Algorithm 2: digital least-squares update (`(P2.1)`, Step 2) followed
by $P_{\max}$ inner analog coordinate sweeps (`(P2.2)`, Steps 3–13). -/
noncomputable def aoOuterStep {N N_RF : ℕ} (b P_max : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (state : Matrix (Fin N) (Fin N_RF) ℂ × EuclideanSpace ℂ (Fin N_RF)) :
    Matrix (Fin N) (Fin N_RF) ℂ × EuclideanSpace ℂ (Fin N_RF) :=
  let f_next := digitalLeastSquaresSol state.1 v
  let F_next := analogInnerLoop b P_max v f_next state.1
  (F_next, f_next)

theorem aoOuterStep_def {N N_RF : ℕ} (b P_max : ℕ) (v : EuclideanSpace ℂ (Fin N))
    (state : Matrix (Fin N) (Fin N_RF) ℂ × EuclideanSpace ℂ (Fin N_RF)) :
    aoOuterStep b P_max v state =
      let f_next := digitalLeastSquaresSol state.1 v
      let F_next := analogInnerLoop b P_max v f_next state.1
      (F_next, f_next) := rfl

/-- State after $t$ outer iterations of Algorithm 2 starting from `(F_0, f_0)`. -/
noncomputable def alternatingCodewordAO {N N_RF : ℕ} (b T_max P_max : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) (F_0 : Matrix (Fin N) (Fin N_RF) ℂ)
    (f_0 : EuclideanSpace ℂ (Fin N_RF)) :
    Matrix (Fin N) (Fin N_RF) ℂ × EuclideanSpace ℂ (Fin N_RF) :=
  (aoOuterStep b P_max v)^[T_max] (F_0, f_0)

theorem alternatingCodewordAO_zero {N N_RF : ℕ} (b P_max : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) (F_0 : Matrix (Fin N) (Fin N_RF) ℂ)
    (f_0 : EuclideanSpace ℂ (Fin N_RF)) :
    alternatingCodewordAO b 0 P_max v F_0 f_0 = (F_0, f_0) := rfl

theorem alternatingCodewordAO_succ {N N_RF : ℕ} (b T_max P_max : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) (F_0 : Matrix (Fin N) (Fin N_RF) ℂ)
    (f_0 : EuclideanSpace ℂ (Fin N_RF)) :
    alternatingCodewordAO b (T_max + 1) P_max v F_0 f_0 =
      aoOuterStep b P_max v (alternatingCodewordAO b T_max P_max v F_0 f_0) :=
  Function.iterate_succ_apply' (aoOuterStep b P_max v) T_max (F_0, f_0)

/-- Algorithm 2 preserves the $b$-bit quantized-phase hardware constraint on ${\bf F}_{\rm RF}^t$
for every outer iteration $t \ge 0$ whenever initialized with a quantized-phase matrix
${\bf F}_{\rm RF}^0$. -/
theorem isQuantizedPhaseMatrix_alternatingCodewordAO {N N_RF b : ℕ} (T_max P_max : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) {F_0 : Matrix (Fin N) (Fin N_RF) ℂ}
    (hF₀ : IsQuantizedPhaseMatrix b F_0) (f_0 : EuclideanSpace ℂ (Fin N_RF)) :
    IsQuantizedPhaseMatrix b (alternatingCodewordAO b T_max P_max v F_0 f_0).1 := by
  induction T_max with
  | zero => exact hF₀
  | succ t ih =>
    rw [alternatingCodewordAO_succ, aoOuterStep_def]
    exact (analogInnerLoop_invariant_and_le P_max v _ ih).1

/-- Monotone descent of Algorithm 2: whenever the initial analog precoder ${\bf F}_{\rm RF}^0$
has $b$-bit quantized phases and the Gram matrix $({\bf F}_{\rm RF}^t)^H {\bf F}_{\rm RF}^t$ is
invertible at each outer iteration $t < T_{\max}$, the hybrid codeword approximation objective
$\|{\bf v} - {\bf F}_{\rm RF}^{T_{\max}}{\bf f}_{\rm BB}^{T_{\max}}\|_2^2$ is bounded above by
the initial objective $\|{\bf v} - {\bf F}_{\rm RF}^0 {\bf f}_{\rm BB}^0\|_2^2$. -/
theorem alternatingCodewordAO_nonincreasing {N N_RF b : ℕ} (T_max P_max : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) {F_0 : Matrix (Fin N) (Fin N_RF) ℂ}
    (hF₀ : IsQuantizedPhaseMatrix b F_0) (f_0 : EuclideanSpace ℂ (Fin N_RF))
    (hunit : ∀ t < T_max,
      IsUnit ((alternatingCodewordAO b t P_max v F_0 f_0).1.conjTranspose *
        (alternatingCodewordAO b t P_max v F_0 f_0).1)) :
    practicalObjSq v (alternatingCodewordAO b T_max P_max v F_0 f_0).1
        (alternatingCodewordAO b T_max P_max v F_0 f_0).2 ≤
      practicalObjSq v F_0 f_0 := by
  induction T_max with
  | zero => exact le_rfl
  | succ t ih =>
    have hunit_prev : ∀ s < t,
        IsUnit ((alternatingCodewordAO b s P_max v F_0 f_0).1.conjTranspose *
          (alternatingCodewordAO b s P_max v F_0 f_0).1) :=
      fun s hs ↦ hunit s (Nat.lt_succ_of_lt hs)
    have hle_prev := ih hunit_prev
    have hFt := isQuantizedPhaseMatrix_alternatingCodewordAO t P_max v hF₀ f_0
    have hGt := hunit t (Nat.lt_succ_self t)
    set st := alternatingCodewordAO b t P_max v F_0 f_0
    rw [alternatingCodewordAO_succ, aoOuterStep_def]
    dsimp only
    have hdig :
        practicalObjSq v st.1 (digitalLeastSquaresSol st.1 v) ≤ practicalObjSq v st.1 st.2 :=
      digitalLeastSquares_optimal hGt v st.2
    have hana :
        practicalObjSq v (analogInnerLoop b P_max v (digitalLeastSquaresSol st.1 v) st.1)
            (digitalLeastSquaresSol st.1 v) ≤
          practicalObjSq v st.1 (digitalLeastSquaresSol st.1 v) :=
      (analogInnerLoop_invariant_and_le P_max v (digitalLeastSquaresSol st.1 v) hFt).2
    exact le_trans hana (le_trans hdig hle_prev)

/-- Synthesized practical codeword ${\bf v}_{\rm p} = {\bf F}_{\rm RF}^{T_{\max}}
{\bf f}_{\rm BB}^{T_{\max}}$ returned by Algorithm 2 achieves squared distance to ${\bf v}$ at
most that of the initial hybrid pair $({\bf F}_{\rm RF}^0, {\bf f}_{\rm BB}^0)$. -/
theorem practicalCodeword_alternatingCodewordAO_obj_le {N N_RF b : ℕ} (T_max P_max : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) {F_0 : Matrix (Fin N) (Fin N_RF) ℂ}
    (hF₀ : IsQuantizedPhaseMatrix b F_0) (f_0 : EuclideanSpace ℂ (Fin N_RF))
    (hunit : ∀ t < T_max,
      IsUnit ((alternatingCodewordAO b t P_max v F_0 f_0).1.conjTranspose *
        (alternatingCodewordAO b t P_max v F_0 f_0).1)) :
    let res := alternatingCodewordAO b T_max P_max v F_0 f_0
    ‖v - practicalCodeword res.1 res.2‖ ^ 2 ≤ ‖v - practicalCodeword F_0 f_0‖ ^ 2 :=
  alternatingCodewordAO_nonincreasing T_max P_max v hF₀ f_0 hunit

/-! ### Search Complexity Comparison -/

/-- Number of candidate phase combinations $(2^b)^{N_{\rm RF}}$ tested by exhaustive search for
a single row subproblem (`eq. P2_3`, Section IV). -/
def exhaustivePhaseSearchCount (b N_RF : ℕ) : ℕ :=
  (2 ^ b) ^ N_RF

theorem exhaustivePhaseSearchCount_def (b N_RF : ℕ) :
    exhaustivePhaseSearchCount b N_RF = (2 ^ b) ^ N_RF := rfl

@[simp]
theorem exhaustivePhaseSearchCount_apply (b N_RF : ℕ) :
    exhaustivePhaseSearchCount b N_RF = (2 ^ b) ^ N_RF := rfl

/-- Total number of scalar phase evaluations $P_{\max} N N_{\rm RF} 2^b$ executed by one inner
analog optimization loop of Algorithm 2 (`Section IV`). -/
def coordinatePhaseSearchCount (P_max N N_RF b : ℕ) : ℕ :=
  P_max * N * N_RF * 2 ^ b

theorem coordinatePhaseSearchCount_def (P_max N N_RF b : ℕ) :
    coordinatePhaseSearchCount P_max N N_RF b = P_max * N * N_RF * 2 ^ b := rfl

@[simp]
theorem coordinatePhaseSearchCount_apply (P_max N N_RF b : ℕ) :
    coordinatePhaseSearchCount P_max N N_RF b = P_max * N * N_RF * 2 ^ b := rfl

/-- Exhaustive per-row search complexity equals $2^{b N_{\rm RF}}$ (`Section IV`). -/
theorem exhaustivePhaseSearchCount_eq_pow (b N_RF : ℕ) :
    exhaustivePhaseSearchCount b N_RF = 2 ^ (b * N_RF) := by
  rw [exhaustivePhaseSearchCount_apply, ← pow_mul]

/-- For $b = 4$ phase-shifter bits and $N_{\rm RF} = 32$ RF chains, exhaustive per-row search
requires $2^{128}$ evaluations (`Section IV`). -/
theorem exhaustivePhaseSearchCount_four_thirtytwo :
    exhaustivePhaseSearchCount 4 32 = 2 ^ 128 := by
  rw [exhaustivePhaseSearchCount_eq_pow]

/-- Whenever $N \ge 1$, $N_{\rm RF} \ge 1$, and $P_{\max} N_{\rm RF} < 2^{b(N_{\rm RF} - 1)}$,
one inner coordinate-wise analog optimization loop requires strictly fewer phase evaluations than
exhaustive per-row search summed over all $N$ rows (`Section IV`). -/
theorem coordinatePhaseSearchCount_lt_exhaustive {P_max N N_RF b : ℕ}
    (hN : 0 < N) (hNRF : 1 ≤ N_RF) (hlt : P_max * N_RF < 2 ^ (b * (N_RF - 1))) :
    coordinatePhaseSearchCount P_max N N_RF b < N * exhaustivePhaseSearchCount b N_RF := by
  rw [coordinatePhaseSearchCount_apply, exhaustivePhaseSearchCount_eq_pow]
  have hmul : coordinatePhaseSearchCount P_max N N_RF b = N * (P_max * N_RF * 2 ^ b) := by
    rw [coordinatePhaseSearchCount_apply]
    ring
  rw [← coordinatePhaseSearchCount_apply, hmul]
  have hexp : 2 ^ (b * N_RF) = 2 ^ (b * (N_RF - 1)) * 2 ^ b := by
    conv_lhs => rw [← Nat.sub_add_cancel hNRF]
    rw [mul_add, mul_one, pow_add]
  rw [hexp]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos b)) hN

/-- At $b = 4$ and $N_{\rm RF} = 32$, for any antenna count $N \ge 1$ and inner iteration limit
$P_{\max} < 2^{119}$, coordinate-wise phase search requires strictly fewer evaluations than
exhaustive per-row search summed over all $N$ antennas (`Section IV`). -/
theorem coordinatePhaseSearchCount_four_thirtytwo_lt {P_max N : ℕ}
    (hN : 0 < N) (hP : P_max < 2 ^ 119) :
    coordinatePhaseSearchCount P_max N 32 4 < N * exhaustivePhaseSearchCount 4 32 := by
  refine coordinatePhaseSearchCount_lt_exhaustive hN (by decide) ?_
  have h32 : (32 : ℕ) = 2 ^ 5 := by decide
  rw [show 4 * (32 - 1) = 119 + 5 by decide, pow_add, ← h32]
  exact Nat.mul_lt_mul_of_pos_right hP (by decide)

end Papers.arxiv_2212_14705

end
