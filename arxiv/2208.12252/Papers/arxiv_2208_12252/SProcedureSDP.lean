module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaskaran Singh Grover, Changliu Liu, Katia
   Sycara, "Control Barrier Functions-based Semi-Definite Programs (CBF-SDPs): Robust Safe
   Control For Dynamic Systems with Relative Degree Two Safety Indices", arXiv:2208.12252v1,
   https://arxiv.org/abs/2208.12252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12252.BarrierDynamics
public import Papers.arxiv_2208_12252.WeakDualitySDP

import PaperLib.Optimization.Conic.YakubovichSLemma
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lossless $\mathcal{S}$-Procedure CBF-SDPs, Strong Duality, and Closed-Loop Safety

Formalization under standard Lean axioms of the lossless $\mathcal{S}$-procedure derivation of
control barrier function semidefinite programs (CBF-SDPs), exact feasibility and optimality
equivalence with the semi-infinite robust CBF quadratic program, zero duality gap for the inner
unit-ball quadratically constrained quadratic program, end-to-end closed-loop safe control
synthesis on $[0, \infty)$, and concrete relative-degree-two planar dynamics counterexamples and
active optimal-control witnesses.

## Main declarations

* `Papers.arxiv_2208_12252.homogVec`, `Papers.arxiv_2208_12252.sProcMatP`,
  `Papers.arxiv_2208_12252.isSymm_sProcMatP`,
  `Papers.arxiv_2208_12252.exists_dotProduct_sProcMatP_pos`,
  `Papers.arxiv_2208_12252.homogVec_dotProduct_sProcMatP_eq`,
  `Papers.arxiv_2208_12252.norm_le_one_iff_homogVec_sProcMatP`:
  homogenized vector $\tilde{\boldsymbol{z}} = (\boldsymbol{z}^\top, 1)^\top$, unit-ball block
  matrix $P = \mathrm{diag}(-I, 1)$, unconditional Slater strict feasibility at
  $\tilde{\boldsymbol{0}}$, and unit-ball quadratic equivalence.
* `Papers.arxiv_2208_12252.sProcMatQ`, `Papers.arxiv_2208_12252.isSymm_sProcMatQ`,
  `Papers.arxiv_2208_12252.homogVec_dotProduct_sProcMatQ_eq_innerObjective`,
  `Papers.arxiv_2208_12252.normalizedConstraint_iff_homogVec_sProcMatQ`,
  `Papers.arxiv_2208_12252.isNormalizedQPFeasible_iff_forall_sProcMatP_imp_sProcMatQ`:
  homogenized CBF constraint matrix $Q$ and exact homogenization of normalized CBF-QP feasibility
  to the cone implication $\boldsymbol{w}^\top P \boldsymbol{w} \ge 0 \implies
  \boldsymbol{w}^\top Q \boldsymbol{w} \ge 0$ for all parameter dimensions $p \in \mathbb{N}$.
* `Papers.arxiv_2208_12252.sLemma_posSemidef_iff`,
  `Papers.arxiv_2208_12252.sLemma_loewner_iff`:
  homogeneous $\mathcal{S}$-lemma in positive-semidefinite and Loewner-order forms.
* `Papers.arxiv_2208_12252.sProcMatQ_sub_smul_sProcMatP`,
  `Papers.arxiv_2208_12252.sProcMatP_smul_le_sProcMatQ_iff_posSemidef_cbfLmiMatrix`,
  `Papers.arxiv_2208_12252.isNormalizedQPFeasible_iff_exists_isPreFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.isRobustQPFeasible_iff_exists_isPreFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.isRobustQPFeasible_iff_exists_isFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.exists_nonneg_innerLagrangeDual_eq_innerOptimalValue`,
  `Papers.arxiv_2208_12252.isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal`,
  `Papers.arxiv_2208_12252.isRobustQPOptimal_iff_exists_isFinalSDPOptimal`,
  `Papers.arxiv_2208_12252.eq_of_isFinalSDPOptimal`,
  `Papers.arxiv_2208_12252.exists_isFinalSDPOptimal_of_exists_isRobustQPFeasible`:
  lossless $\mathcal{S}$-procedure equivalence with the weak-duality LMI, strong duality for the
  inner QCQP, and exact equivalence and control uniqueness between the robust CBF-QP and CBF-SDP.
* `Papers.arxiv_2208_12252.mem_safeSet_of_closedLoop_finalSDPFeasible`,
  `Papers.arxiv_2208_12252.mem_safeSet_of_closedLoop_finalSDPFeasible_contDiff`,
  `Papers.arxiv_2208_12252.finalSDPFeasible_and_optimal_norm_of_antitoneOn`,
  `Papers.arxiv_2208_12252.mem_safeSet_of_closedLoop_aPrioriSDP_of_antitoneOn`:
  end-to-end forward invariance of `safeSet h` along closed-loop trajectories under online or
  monotone parameter uncertainty bounds.
* `Papers.arxiv_2208_12252.unsymmetrized_cbfMatH_counterexample`,
  `Papers.arxiv_2208_12252.exists_coupled_planar_cbfSDP_witness`,
  `Papers.arxiv_2208_12252.exists_closedLoop_antitone_cbfSDP_trajectory_witness`:
  smooth relative-degree-two planar disk-avoidance counterexample to the unsymmetrized normalized
  CBF coefficients, active closed-loop CBF-SDP optimality witness, and dynamic closed-loop
  trajectory witness under antitone parameter uncertainty.

## Source correspondence

* `main.tex`, Subsubsection 1.2.2 (eqs. (25)–(29), lines 308–360): `homogVec`, `sProcMatP`,
  `norm_le_one_iff_homogVec_sProcMatP`, `sProcMatQ`,
  `normalizedConstraint_iff_homogVec_sProcMatQ`,
  `isNormalizedQPFeasible_iff_forall_sProcMatP_imp_sProcMatQ`.
* `main.tex`, Subsubsection 1.2.2 (Lemma 1, lines 361–364): `sLemma_posSemidef_iff`,
  `sLemma_loewner_iff`.
* `main.tex`, Subsubsection 1.2.2 (eqs. (30)–(32), lines 365–411): `sProcMatQ_sub_smul_sProcMatP`,
  `sProcMatP_smul_le_sProcMatQ_iff_posSemidef_cbfLmiMatrix`,
  `isNormalizedQPFeasible_iff_exists_isPreFinalSDPFeasible`,
  `isRobustQPFeasible_iff_exists_isPreFinalSDPFeasible`,
  `isRobustQPFeasible_iff_exists_isFinalSDPFeasible`,
  `exists_nonneg_innerLagrangeDual_eq_innerOptimalValue`,
  `isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal`,
  `isRobustQPOptimal_iff_exists_isFinalSDPOptimal`,
  `exists_isFinalSDPOptimal_of_exists_isRobustQPFeasible`.
* `main.tex`, Subsections 1.1–1.2 (lines 110–175, 166, 395–411):
  `mem_safeSet_of_closedLoop_finalSDPFeasible`,
  `mem_safeSet_of_closedLoop_finalSDPFeasible_contDiff`,
  `finalSDPFeasible_and_optimal_norm_of_antitoneOn`,
  `mem_safeSet_of_closedLoop_aPrioriSDP_of_antitoneOn`.

## Formalization Notes

* In Subsection 1.1 (eq. (8), line 148; eq. (14), lines 194–195), lines 254–274, and lines
  345–358 of `arXiv:2208.12252v1`, `H = (∂w / ∂x_A) G(x_A, x_R)` need not be symmetric when `G`
  depends on `x_A`: `unsymmetrized_cbfMatH_counterexample` exhibits smooth planar dynamics and a
  safe state satisfying all standing assumptions of Section 1 for which
  `¬ (cbfMatH G h x_A x_R).IsSymm`, the raw unsymmetrized block matrix `Q` violates `IsSymm`, and
  the literal unsymmetrized linear coefficient `f̃ = η f + 2 η H θ̂` fails to match the robust QP
  (eq. (11), line 167), whereas the symmetrized formulation in `normMatH`, `normVecF`,
  `sProcMatQ`, and `cbfLmiMatrix` is symmetric and exact.
* Lemma 1 (`main.tex`, lines 362–364) omits the `≥ 0` sign on the consequent `uᵀ N u`;
  `sLemma_posSemidef_iff` and `sLemma_loewner_iff` supply `0 ≤ u ⬝ᵥ N *ᵥ u`, matching lines 360
  and 365.
* The robust-QP/SDP equivalences explicitly assume `0 ≤ η` (`main.tex`, lines 166, 173, 178–179),
  and the closed-loop forward-invariance theorems explicitly state `4 * β ≤ α ^ 2` and the initial
  barrier-rate condition (`main.tex`, line 136).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12252

open Matrix Metric Set WithLp
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Elementwise MatrixOrder Topology

/-! ## 1. Homogenized Unit-Ball and CBF Constraint Matrices $\tilde{\boldsymbol{z}}, P, Q$ -/

section Homogenization

/-- Homogenized coordinate vector $\tilde{\boldsymbol{z}} \coloneqq (\boldsymbol{z}^\top, 1)^\top$
on `Fin p ⊕ Unit` associated with a perturbation vector `z : EuclideanSpace ℝ (Fin p)`. -/
def homogVec {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) : Fin p ⊕ Unit → ℝ :=
  Sum.elim z.ofLp (fun _ ↦ 1)

/-- Definitional expansion of `homogVec`. -/
theorem homogVec_def {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    homogVec z = Sum.elim z.ofLp (fun _ ↦ 1) := by rfl

/-- Left (`Fin p`) coordinate evaluation of `homogVec`. -/
@[simp, grind =]
theorem homogVec_inl {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    homogVec z (Sum.inl i) = z i := by rfl

/-- Right (`Unit`) homogenizing coordinate evaluation of `homogVec`. -/
@[simp, grind =]
theorem homogVec_inr {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) (u : Unit) :
    homogVec z (Sum.inr u) = 1 := by rfl

/-- The `(p + 1) × (p + 1)` symmetric homogenized unit-ball matrix `P = [[-I, 0], [0, 1]]` on
`Fin p ⊕ Unit`. -/
def sProcMatP (p : ℕ) : Matrix (Fin p ⊕ Unit) (Fin p ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-1) 0 0 1

/-- Definitional expansion of `sProcMatP`. -/
theorem sProcMatP_def (p : ℕ) :
    sProcMatP p = Matrix.fromBlocks (-1) 0 0 1 := by rfl

/-- Upper-left `(Fin p × Fin p)` block entry of `sProcMatP`. -/
@[simp, grind =]
theorem sProcMatP_inl_inl (p : ℕ) (i j : Fin p) :
    sProcMatP p (Sum.inl i) (Sum.inl j) = -(1 : Matrix (Fin p) (Fin p) ℝ) i j := by rfl

/-- Upper-right `(Fin p × Unit)` block entry of `sProcMatP`. -/
@[simp, grind =]
theorem sProcMatP_inl_inr (p : ℕ) (i : Fin p) (u : Unit) :
    sProcMatP p (Sum.inl i) (Sum.inr u) = 0 := by rfl

/-- Lower-left `(Unit × Fin p)` block entry of `sProcMatP`. -/
@[simp, grind =]
theorem sProcMatP_inr_inl (p : ℕ) (u : Unit) (j : Fin p) :
    sProcMatP p (Sum.inr u) (Sum.inl j) = 0 := by rfl

/-- Lower-right `(Unit × Unit)` scalar block entry of `sProcMatP`. -/
@[simp, grind =]
theorem sProcMatP_inr_inr (p : ℕ) (u v : Unit) :
    sProcMatP p (Sum.inr u) (Sum.inr v) = 1 := by
  cases u; cases v; rfl

/-- `sProcMatP p` is symmetric for every parameter dimension `p : ℕ`. -/
theorem isSymm_sProcMatP (p : ℕ) : (sProcMatP p).IsSymm := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp [Matrix.one_apply, eq_comm]
  · rfl
  · rfl
  · rfl

/-- Quadratic form of `sProcMatP p` on an arbitrary vector `w : Fin p ⊕ Unit → ℝ`:
`w ⬝ᵥ sProcMatP p *ᵥ w = (w (Sum.inr ())) ^ 2 - ∑ i : Fin p, (w (Sum.inl i)) ^ 2`. -/
theorem dotProduct_sProcMatP_mulVec {p : ℕ} (w : Fin p ⊕ Unit → ℝ) :
    w ⬝ᵥ sProcMatP p *ᵥ w = (w (Sum.inr ())) ^ 2 - ∑ i : Fin p, (w (Sum.inl i)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    sProcMatP_inl_inl, sProcMatP_inl_inr, sProcMatP_inr_inl, sProcMatP_inr_inr,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_mul, Matrix.one_apply,
    neg_ite, neg_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Exact algebraic identity `homogVec z ⬝ᵥ sProcMatP p *ᵥ homogVec z = 1 - ‖z‖ ^ 2`. -/
theorem homogVec_dotProduct_sProcMatP_eq {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    homogVec z ⬝ᵥ sProcMatP p *ᵥ homogVec z = 1 - ‖z‖ ^ 2 := by
  rw [dotProduct_sProcMatP_mulVec, homogVec_inr, one_pow, ← real_inner_self_eq_norm_sq]
  simp only [homogVec_inl, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]

/-- Unconditional Slater strict feasibility for `sProcMatP p`: for every `p : ℕ` (including
`p = 0`), `homogVec 0` achieves quadratic value `1 > 0`. -/
theorem exists_dotProduct_sProcMatP_pos (p : ℕ) :
    ∃ u0 : Fin p ⊕ Unit → ℝ, 0 < u0 ⬝ᵥ sProcMatP p *ᵥ u0 := by
  refine ⟨homogVec (0 : EuclideanSpace ℝ (Fin p)), ?_⟩
  rw [homogVec_dotProduct_sProcMatP_eq, norm_zero]
  norm_num

/-- Homogenized unit-ball characterization: `‖z‖ ≤ 1` holds if and only if
`0 ≤ homogVec z ⬝ᵥ sProcMatP p *ᵥ homogVec z`. -/
theorem norm_le_one_iff_homogVec_sProcMatP {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    ‖z‖ ≤ 1 ↔ 0 ≤ homogVec z ⬝ᵥ sProcMatP p *ᵥ homogVec z := by
  rw [homogVec_dotProduct_sProcMatP_eq, sub_nonneg, sq_le_one_iff₀ (norm_nonneg z)]

/-- The `(p + 1) × (p + 1)` symmetric homogenized CBF constraint matrix
`Q = [[H̃, (1 / 2)(f̃ - C̃ uR)], [(1 / 2)(f̃ - C̃ uR)ᵀ, g̃ - ⟪d̃, uR⟫_ℝ]]` on `Fin p ⊕ Unit`. -/
def sProcMatQ {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) : Matrix (Fin p ⊕ Unit) (Fin p ⊕ Unit) ℝ :=
  Matrix.fromBlocks (normMatH η H)
    (Matrix.of fun i _ ↦
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) i)
    (Matrix.of fun _ j ↦
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) j)
    (Matrix.of fun _ _ ↦ normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ)

/-- Definitional expansion of `sProcMatQ`. -/
theorem sProcMatQ_def {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) :
    sProcMatQ C d H f θHat g η uR =
      Matrix.fromBlocks (normMatH η H)
        (Matrix.of fun i _ ↦
          (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) i)
        (Matrix.of fun _ j ↦
          (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) j)
        (Matrix.of fun _ _ ↦ normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ) := by rfl

/-- Upper-left `(Fin p × Fin p)` block entry of `sProcMatQ`. -/
@[simp, grind =]
theorem sProcMatQ_inl_inl {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (i j : Fin p) :
    sProcMatQ C d H f θHat g η uR (Sum.inl i) (Sum.inl j) = normMatH η H i j := by rfl

/-- Upper-right `(Fin p × Unit)` block entry of `sProcMatQ`. -/
@[simp, grind =]
theorem sProcMatQ_inl_inr {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (i : Fin p) (u : Unit) :
    sProcMatQ C d H f θHat g η uR (Sum.inl i) (Sum.inr u) =
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) i := by rfl

/-- Lower-left `(Unit × Fin p)` block entry of `sProcMatQ`. -/
@[simp, grind =]
theorem sProcMatQ_inr_inl {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (u : Unit) (j : Fin p) :
    sProcMatQ C d H f θHat g η uR (Sum.inr u) (Sum.inl j) =
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) j := by rfl

/-- Lower-right `(Unit × Unit)` scalar block entry of `sProcMatQ`. -/
@[simp, grind =]
theorem sProcMatQ_inr_inr {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (u v : Unit) :
    sProcMatQ C d H f θHat g η uR (Sum.inr u) (Sum.inr v) =
      normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ := by rfl

/-- `sProcMatQ` is always symmetric, regardless of whether the underlying matrix `H` is symmetric.
-/
theorem isSymm_sProcMatQ {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) :
    (sProcMatQ C d H f θHat g η uR).IsSymm := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · exact (isSymm_normMatH η H).apply i j
  · rfl
  · rfl
  · rfl

/-- Evaluating the quadratic form of `sProcMatQ` at `homogVec z` recovers `innerObjective`. -/
theorem homogVec_dotProduct_sProcMatQ_eq_innerObjective {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    homogVec z ⬝ᵥ sProcMatQ C d H f θHat g η uR *ᵥ homogVec z =
      innerObjective C d H f g θHat η uR z := by
  set b : EuclideanSpace ℝ (Fin p) := normVecF η H f θHat - (normMatC η C).toEuclideanLin uR
  set c : ℝ := normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ
  rw [homogVec_def, sProcMatQ_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  have h1 : (Matrix.of fun i (_ : Unit) ↦ (1 / 2 : ℝ) * b i) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) =
      fun i ↦ (1 / 2 : ℝ) * b i := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have h2 : (Matrix.of fun (_ : Unit) j ↦ (1 / 2 : ℝ) * b j) *ᵥ z.ofLp =
      fun _ : Unit ↦ ∑ j : Fin p, (1 / 2 : ℝ) * b j * z j := by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
  have h3 : (Matrix.of fun (_ _ : Unit) ↦ c) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) =
      fun _ : Unit ↦ c := by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
  change z.ofLp ⬝ᵥ (normMatH η H *ᵥ z.ofLp +
        (Matrix.of fun i (_ : Unit) ↦ (1 / 2 : ℝ) * b i) *ᵥ (fun _ : Unit ↦ (1 : ℝ))) +
      (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        ((Matrix.of fun (_ : Unit) j ↦ (1 / 2 : ℝ) * b j) *ᵥ z.ofLp +
          (Matrix.of fun (_ _ : Unit) ↦ c) *ᵥ (fun _ : Unit ↦ (1 : ℝ))) = _
  rw [h1, h2, h3, dotProduct_add, innerObjective_apply]
  have hquad : z.ofLp ⬝ᵥ (normMatH η H *ᵥ z.ofLp) = ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  have hlin1 : z.ofLp ⬝ᵥ (fun i ↦ (1 / 2 : ℝ) * b i) = (1 / 2 : ℝ) * ⟪b, z⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin2 : (∑ j : Fin p, (1 / 2 : ℝ) * b j * z j) = (1 / 2 : ℝ) * ⟪b, z⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, hlin1]
  simp only [dotProduct, Pi.add_apply, Fintype.sum_unique, one_mul, hlin2, b, c]
  ring

/-- Pointwise equivalence between the normalized CBF inequality at perturbation `z` and
nonnegativity of the homogenized quadratic form `homogVec z ⬝ᵥ sProcMatQ ... *ᵥ homogVec z`. -/
theorem normalizedConstraint_iff_homogVec_sProcMatQ {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin p)) :
    ⟪(normMatC η C)ᵀ.toEuclideanLin z + normVecD C d θHat, uR⟫_ℝ ≤
        ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ + ⟪normVecF η H f θHat, z⟫_ℝ +
          normScalarG H f g θHat ↔
      0 ≤ homogVec z ⬝ᵥ sProcMatQ C d H f θHat g η uR *ᵥ homogVec z := by
  rw [homogVec_dotProduct_sProcMatQ_eq_innerObjective, zero_le_innerObjective_iff]

/-- Homogenized-cone characterization of `IsNormalizedQPFeasible`: for every `p, m : ℕ` (including
`p = 0`), normalized CBF-QP feasibility over `‖z‖ ≤ 1` is equivalent to the homogeneous quadratic
implication `0 ≤ w ⬝ᵥ sProcMatP p *ᵥ w → 0 ≤ w ⬝ᵥ sProcMatQ ... *ᵥ w` across all
`w : Fin p ⊕ Unit → ℝ`. -/
theorem isNormalizedQPFeasible_iff_forall_sProcMatP_imp_sProcMatQ {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) :
    IsNormalizedQPFeasible C d H f g θHat η uR ↔
      ∀ w : Fin p ⊕ Unit → ℝ,
        0 ≤ w ⬝ᵥ sProcMatP p *ᵥ w → 0 ≤ w ⬝ᵥ sProcMatQ C d H f θHat g η uR *ᵥ w := by
  rw [isNormalizedQPFeasible_iff]
  refine ⟨fun hfeas w hwP ↦ ?_, fun hcone z hz ↦ ?_⟩
  · let t : ℝ := w (Sum.inr ())
    by_cases ht : t = 0
    · have hwP_sum : ∑ i : Fin p, (w (Sum.inl i)) ^ 2 ≤ 0 := by
        have h := hwP
        rw [dotProduct_sProcMatP_mulVec, show w (Sum.inr ()) = 0 from ht] at h
        linarith
      have hsum_zero : ∑ i : Fin p, (w (Sum.inl i)) ^ 2 = 0 :=
        le_antisymm hwP_sum (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hcoord_zero : ∀ i : Fin p, w (Sum.inl i) = 0 := fun i ↦ by
        have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (w (Sum.inl j)))).mp
          hsum_zero i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq
      have hw_zero : w = 0 := by
        ext (i | ⟨⟩)
        · exact hcoord_zero i
        · exact ht
      rw [hw_zero, zero_dotProduct]
    · let z : EuclideanSpace ℝ (Fin p) := toLp 2 (fun i ↦ t⁻¹ * w (Sum.inl i))
      have hw_scale : w = t • homogVec z := by
        ext (i | ⟨⟩)
        · simp only [Pi.smul_apply, smul_eq_mul, homogVec_inl]
          change w (Sum.inl i) = t * (t⁻¹ * w (Sum.inl i))
          rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
        · simp only [Pi.smul_apply, smul_eq_mul, homogVec_inr, mul_one, t]
      have htsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hzP : 0 ≤ homogVec z ⬝ᵥ sProcMatP p *ᵥ homogVec z := by
        rw [hw_scale] at hwP
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hwP
        have hwP' : 0 ≤ t ^ 2 * (homogVec z ⬝ᵥ sProcMatP p *ᵥ homogVec z) := by linarith
        exact nonneg_of_mul_nonneg_right hwP' htsq_pos
      have hz_norm : ‖z‖ ≤ 1 := (norm_le_one_iff_homogVec_sProcMatP z).mpr hzP
      have hzQ : 0 ≤ homogVec z ⬝ᵥ sProcMatQ C d H f θHat g η uR *ᵥ homogVec z :=
        (normalizedConstraint_iff_homogVec_sProcMatQ C d H f θHat g η uR z).mp (hfeas z hz_norm)
      rw [hw_scale]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      nlinarith
  · rw [normalizedConstraint_iff_homogVec_sProcMatQ]
    exact hcone (homogVec z) ((norm_le_one_iff_homogVec_sProcMatP z).mp hz)

end Homogenization

/-! ## 2. Homogeneous $\mathcal{S}$-Lemma in Positive-Semidefinite and Loewner Form -/

section HomogeneousSLemma

/-- **Homogeneous $\mathcal{S}$-lemma (positive-semidefinite form)**: for symmetric real matrices
`M, N : Matrix n n ℝ` on a finite index type `n` satisfying Slater strict feasibility
`∃ u0, 0 < u0 ⬝ᵥ M *ᵥ u0`, the quadratic implication
`∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u → 0 ≤ u ⬝ᵥ N *ᵥ u` holds if and only if there exists `lam ≥ 0` such that
`(N - lam • M).PosSemidef`. -/
theorem sLemma_posSemidef_iff {n : Type*} [Fintype n] {M N : Matrix n n ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ u0 : n → ℝ, 0 < u0 ⬝ᵥ M *ᵥ u0) :
    (∀ u : n → ℝ, 0 ≤ u ⬝ᵥ M *ᵥ u → 0 ≤ u ⬝ᵥ N *ᵥ u) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (N - lam • M).PosSemidef := by
  obtain ⟨u0, hu0⟩ := hSlater
  have hSlater_neg : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ (-M) *ᵥ x₀ < 0 :=
    ⟨u0, by simp only [Matrix.neg_mulVec, dotProduct_neg]; linarith⟩
  have hlhs : (∀ u : n → ℝ, 0 ≤ u ⬝ᵥ M *ᵥ u → 0 ≤ u ⬝ᵥ N *ᵥ u) ↔
      ∀ u : n → ℝ, u ⬝ᵥ (-M) *ᵥ u ≤ 0 → u ⬝ᵥ (-N) *ᵥ u ≤ 0 := by
    refine forall_congr' fun u ↦ ?_
    simp only [Matrix.neg_mulVec, dotProduct_neg, neg_nonpos]
  rw [hlhs, Matrix.sLemma_homog_iff hN.neg hM.neg hSlater_neg]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.le_iff]
  have hmat : (0 : Matrix n n ℝ) - (-N - lam • -M) = N - lam • M := by
    ext i j; simp; ring
  rw [hmat]

/-- **Homogeneous $\mathcal{S}$-lemma (Loewner order form)**: under symmetry of `M, N` and Slater
strict feasibility `∃ u0, 0 < u0 ⬝ᵥ M *ᵥ u0`, `∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u → 0 ≤ u ⬝ᵥ N *ᵥ u` holds if
and only if `∃ lam ≥ 0, lam • M ≤ N` in the Loewner order. -/
theorem sLemma_loewner_iff {n : Type*} [Fintype n] {M N : Matrix n n ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm)
    (hSlater : ∃ u0 : n → ℝ, 0 < u0 ⬝ᵥ M *ᵥ u0) :
    (∀ u : n → ℝ, 0 ≤ u ⬝ᵥ M *ᵥ u → 0 ≤ u ⬝ᵥ N *ᵥ u) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam • M ≤ N := by
  rw [sLemma_posSemidef_iff hM hN hSlater]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.le_iff]

end HomogeneousSLemma

/-! ## 3. Lossless $\mathcal{S}$-Procedure Equivalence, Strong Duality, and SDP Optimality -/

section SProcedureSDPEquivalence

/-- Exact matrix identity `Q - λ P = cbfLmiMatrix` identifying the $\mathcal{S}$-procedure block
matrix pencil with the Schur-complement LMI matrix of the weak-duality derivation. -/
theorem sProcMatQ_sub_smul_sProcMatP {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    sProcMatQ C d H f θHat g η uR - lam • sProcMatP p =
      cbfLmiMatrix C d H f g θHat η uR lam := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sProcMatQ_inl_inl,
      sProcMatP_inl_inl, cbfLmiMatrix_inl_inl, Matrix.add_apply]
    ring
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sProcMatQ_inl_inr,
      sProcMatP_inl_inr, cbfLmiMatrix_inl_inr, mul_zero, sub_zero]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sProcMatQ_inr_inl,
      sProcMatP_inr_inl, cbfLmiMatrix_inr_inl, mul_zero, sub_zero]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sProcMatQ_inr_inr,
      sProcMatP_inr_inr, cbfLmiMatrix_inr_inr, mul_one]

/-- Loewner inequality `lam • sProcMatP p ≤ sProcMatQ ...` holds if and only if
`(cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef`. -/
theorem sProcMatP_smul_le_sProcMatQ_iff_posSemidef_cbfLmiMatrix {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f θHat : EuclideanSpace ℝ (Fin p)) (g η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    lam • sProcMatP p ≤ sProcMatQ C d H f θHat g η uR ↔
      (cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef := by
  rw [Matrix.le_iff, sProcMatQ_sub_smul_sProcMatP]

/-- **Lossless $\mathcal{S}$-procedure characterization of normalized CBF-QP feasibility**: for
every parameter dimension `p`, control dimension `m`, uncertainty radius `η : ℝ`, and arbitrary
matrix `H`, a control `uR` is feasible for the normalized unit-ball CBF-QP if and only if there
exists a multiplier `lam` such that `(uR, lam)` is feasible for the pre-final CBF-SDP. -/
theorem isNormalizedQPFeasible_iff_exists_isPreFinalSDPFeasible {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) (uR : EuclideanSpace ℝ (Fin m)) :
    IsNormalizedQPFeasible C d H f g θHat η uR ↔
      ∃ lam : ℝ, IsPreFinalSDPFeasible C d H f g θHat η uR lam := by
  rw [isNormalizedQPFeasible_iff_forall_sProcMatP_imp_sProcMatQ,
    sLemma_posSemidef_iff (isSymm_sProcMatP p) (isSymm_sProcMatQ C d H f θHat g η uR)
      (exists_dotProduct_sProcMatP_pos p)]
  refine exists_congr fun lam ↦ ?_
  rw [sProcMatQ_sub_smul_sProcMatP, isPreFinalSDPFeasible_iff, and_comm]

/-- **Lossless $\mathcal{S}$-procedure characterization of robust CBF-QP feasibility (pre-final
SDP)**: for `0 ≤ η` and arbitrary `H`, `uR` is feasible for the semi-infinite robust CBF-QP over
`‖θTilde - θHat‖ ≤ η` if and only if `∃ lam, IsPreFinalSDPFeasible C d H f g θHat η uR lam`. -/
theorem isRobustQPFeasible_iff_exists_isPreFinalSDPFeasible {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) {η : ℝ} (hη : 0 ≤ η)
    (uR : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPFeasible C d H f g θHat η uR ↔
      ∃ lam : ℝ, IsPreFinalSDPFeasible C d H f g θHat η uR lam := by
  rw [isRobustQPFeasible_iff_isNormalizedQPFeasible C d H f g θHat hη uR,
    isNormalizedQPFeasible_iff_exists_isPreFinalSDPFeasible]

/-- **Lossless $\mathcal{S}$-procedure characterization of robust CBF-QP feasibility (final epigraph
SDP)**: for `0 ≤ η` and arbitrary `H`, `uR` is feasible for the robust CBF-QP if and only if there
exist `lam, t : ℝ` such that `(uR, lam, t)` is feasible for the final epigraph CBF-SDP. -/
theorem isRobustQPFeasible_iff_exists_isFinalSDPFeasible {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) {η : ℝ} (hη : 0 ≤ η)
    (uR : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPFeasible C d H f g θHat η uR ↔
      ∃ lam t : ℝ, IsFinalSDPFeasible C d H f g θHat η uR lam t := by
  rw [isRobustQPFeasible_iff_exists_isPreFinalSDPFeasible C d H f g θHat hη uR]
  refine ⟨fun ⟨lam, hpre⟩ ↦ ⟨lam, ‖uR‖ ^ 2, isFinalSDPFeasible_iff.mpr ⟨hpre, le_rfl⟩⟩,
    fun ⟨lam, _, hfin⟩ ↦ ⟨lam, (isFinalSDPFeasible_iff.mp hfin).1⟩⟩

/-- **Strong duality (zero duality gap) for the inner unit-ball QCQP**: although the inner objective
`innerObjective` may be non-convex when `normMatH η H` is indefinite, there always exists a dual
multiplier `lam ≥ 0` attaining `(innerOptimalValue : EReal)`. -/
theorem exists_nonneg_innerLagrangeDual_eq_innerOptimalValue {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) (uR : EuclideanSpace ℝ (Fin m)) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      innerLagrangeDual C d H f g θHat η uR lam =
        (innerOptimalValue C d H f g θHat η uR : EReal) := by
  set v : ℝ := innerOptimalValue C d H f g θHat η uR
  obtain ⟨zStar, _, hLeast, hEq⟩ :=
    exists_isLeast_innerObjective_closedBall C d H f g θHat η uR
  have hshift_obj : ∀ z : EuclideanSpace ℝ (Fin p),
      innerObjective C d H f (g - v) θHat η uR z =
        innerObjective C d H f g θHat η uR z - v := fun z ↦ by
    rw [innerObjective_apply, innerObjective_apply, normScalarG_def, normScalarG_def]
    ring
  have hnorm_shift : IsNormalizedQPFeasible C d H f (g - v) θHat η uR := by
    rw [isNormalizedQPFeasible_iff]
    intro z hz
    rw [← zero_le_innerObjective_iff, hshift_obj, sub_nonneg]
    dsimp only [v]
    rw [← hEq]
    exact hLeast.2 ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩
  obtain ⟨lam, hpre⟩ :=
    (isNormalizedQPFeasible_iff_exists_isPreFinalSDPFeasible C d H f (g - v) θHat η uR).mp
      hnorm_shift
  obtain ⟨hlmi, hlam⟩ := isPreFinalSDPFeasible_iff.mp hpre
  have hdual_shift : (0 : EReal) ≤ innerLagrangeDual C d H f (g - v) θHat η uR lam :=
    (posSemidef_cbfLmiMatrix_iff_zero_le_innerLagrangeDual C d H f (g - v) θHat η uR lam).mp hlmi
  have hge : (v : EReal) ≤ innerLagrangeDual C d H f g θHat η uR lam := by
    rw [innerLagrangeDual_apply]
    refine le_iInf fun z ↦ EReal.coe_le_coe_iff.mpr ?_
    have hz_ereal : (0 : EReal) ≤ (innerLagrangian C d H f (g - v) θHat η uR z lam : EReal) := by
      rw [innerLagrangeDual_apply] at hdual_shift
      exact hdual_shift.trans (iInf_le _ z)
    have hz_real : 0 ≤ innerLagrangian C d H f (g - v) θHat η uR z lam :=
      EReal.coe_nonneg.mp hz_ereal
    rw [innerLagrangian_apply, hshift_obj] at hz_real
    rw [innerLagrangian_apply]
    linarith
  exact ⟨lam, hlam, le_antisymm
    (innerLagrangeDual_le_innerOptimalValue C d H f g θHat η uR hlam) hge⟩

/-- Supremum strong-duality identity for the inner unit-ball QCQP:
`⨆ lam ≥ 0, innerLagrangeDual ... lam = (innerOptimalValue ... : EReal)`. -/
theorem iSup_nonneg_innerLagrangeDual_eq_innerOptimalValue {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) (uR : EuclideanSpace ℝ (Fin m)) :
    (⨆ (lam : ℝ) (_ : 0 ≤ lam), innerLagrangeDual C d H f g θHat η uR lam) =
      (innerOptimalValue C d H f g θHat η uR : EReal) := by
  refine le_antisymm (iSup₂_le fun lam hlam ↦
    innerLagrangeDual_le_innerOptimalValue C d H f g θHat η uR hlam) ?_
  obtain ⟨lamStar, hlamStar, hEq⟩ :=
    exists_nonneg_innerLagrangeDual_eq_innerOptimalValue C d H f g θHat η uR
  rw [← hEq]
  exact le_iSup₂ (f := fun (lam : ℝ) (_ : 0 ≤ lam) ↦
    innerLagrangeDual C d H f g θHat η uR lam) lamStar hlamStar

/-- Exact equivalence between normalized CBF-QP optimality and pre-final CBF-SDP optimality (valid
for arbitrary `η : ℝ` and arbitrary `H`). -/
theorem isNormalizedQPOptimal_iff_exists_isPreFinalSDPOptimal {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) (uStar : EuclideanSpace ℝ (Fin m)) :
    IsNormalizedQPOptimal C d H f g θHat η uStar ↔
      ∃ lamStar : ℝ, IsPreFinalSDPOptimal C d H f g θHat η uStar lamStar := by
  rw [isNormalizedQPOptimal_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨lamStar, hopt⟩ ↦ ?_⟩
  · obtain ⟨lamStar, hpre⟩ :=
      (isNormalizedQPFeasible_iff_exists_isPreFinalSDPFeasible C d H f g θHat η uStar).mp hfeas
    refine ⟨lamStar, isPreFinalSDPOptimal_iff.mpr ⟨hpre, fun uR lam hpre_uR ↦ ?_⟩⟩
    exact hmin uR (isNormalizedQPFeasible_of_isPreFinalSDPFeasible hpre_uR)
  · obtain ⟨hpre, hmin⟩ := isPreFinalSDPOptimal_iff.mp hopt
    refine ⟨isNormalizedQPFeasible_of_isPreFinalSDPFeasible hpre, fun uR huR ↦ ?_⟩
    obtain ⟨lam, hpre_uR⟩ :=
      (isNormalizedQPFeasible_iff_exists_isPreFinalSDPFeasible C d H f g θHat η uR).mp huR
    exact hmin uR lam hpre_uR

/-- **Exact optimality equivalence (Robust CBF-QP vs. Pre-Final CBF-SDP)**: for `0 ≤ η`, `uStar` is
optimal for the robust CBF-QP if and only if there exists `lamStar` such that `(uStar, lamStar)` is
optimal for the pre-final CBF-SDP. -/
theorem isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) {η : ℝ} (hη : 0 ≤ η)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPOptimal C d H f g θHat η uStar ↔
      ∃ lamStar : ℝ, IsPreFinalSDPOptimal C d H f g θHat η uStar lamStar := by
  rw [isRobustQPOptimal_iff_isNormalizedQPOptimal C d H f g θHat hη uStar,
    isNormalizedQPOptimal_iff_exists_isPreFinalSDPOptimal]

/-- **Exact optimality equivalence (Robust CBF-QP vs. Final Epigraph CBF-SDP)**: for `0 ≤ η`,
`uStar` is optimal for the robust CBF-QP if and only if there exists `lamStar` such that
`(uStar, lamStar, ‖uStar‖ ^ 2)` is optimal for the final epigraph CBF-SDP. -/
theorem isRobustQPOptimal_iff_exists_isFinalSDPOptimal {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) {η : ℝ} (hη : 0 ≤ η)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPOptimal C d H f g θHat η uStar ↔
      ∃ lamStar : ℝ, IsFinalSDPOptimal C d H f g θHat η uStar lamStar (‖uStar‖ ^ 2) := by
  rw [isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal C d H f g θHat hη uStar]
  refine exists_congr fun lamStar ↦ ?_
  rw [isFinalSDPOptimal_iff_isPreFinalSDPOptimal]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- Uniqueness of the optimal control `uStar` and optimal epigraph value `tStar` of the final
CBF-SDP for `0 ≤ η`: any two optimal triples `(u₁, lam₁, t₁)` and `(u₂, lam₂, t₂)` satisfy
`u₁ = u₂` and `t₁ = t₂`. -/
theorem eq_of_isFinalSDPOptimal {p m : ℕ}
    {C : Matrix (Fin p) (Fin m) ℝ} {d : EuclideanSpace ℝ (Fin m)}
    {H : Matrix (Fin p) (Fin p) ℝ} {f : EuclideanSpace ℝ (Fin p)} {g : ℝ}
    {θHat : EuclideanSpace ℝ (Fin p)} {η : ℝ} (hη : 0 ≤ η)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} {lam₁ t₁ lam₂ t₂ : ℝ}
    (h₁ : IsFinalSDPOptimal C d H f g θHat η u₁ lam₁ t₁)
    (h₂ : IsFinalSDPOptimal C d H f g θHat η u₂ lam₂ t₂) :
    u₁ = u₂ ∧ t₁ = t₂ := by
  obtain ⟨hpre₁, ht₁⟩ :=
    (isFinalSDPOptimal_iff_isPreFinalSDPOptimal C d H f g θHat η u₁ lam₁ t₁).mp h₁
  obtain ⟨hpre₂, ht₂⟩ :=
    (isFinalSDPOptimal_iff_isPreFinalSDPOptimal C d H f g θHat η u₂ lam₂ t₂).mp h₂
  have hrob₁ : IsRobustQPOptimal C d H f g θHat η u₁ :=
    (isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal C d H f g θHat hη u₁).mpr ⟨lam₁, hpre₁⟩
  have hrob₂ : IsRobustQPOptimal C d H f g θHat η u₂ :=
    (isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal C d H f g θHat hη u₂).mpr ⟨lam₂, hpre₂⟩
  obtain ⟨uStar, _, huniq⟩ := existsUnique_isRobustQPOptimal C d H f g θHat η
    ⟨u₁, (isRobustQPOptimal_iff.mp hrob₁).1⟩
  have hu : u₁ = u₂ := (huniq u₁ hrob₁).trans (huniq u₂ hrob₂).symm
  exact ⟨hu, by rw [ht₁, ht₂, hu]⟩

/-- Existence and control/value uniqueness for the final epigraph CBF-SDP whenever the robust
CBF-QP is feasible (`0 ≤ η`). -/
theorem exists_isFinalSDPOptimal_of_exists_isRobustQPFeasible {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) {η : ℝ} (hη : 0 ≤ η)
    (hfeas : ∃ uR, IsRobustQPFeasible C d H f g θHat η uR) :
    (∃ uStar lamStar tStar, IsFinalSDPOptimal C d H f g θHat η uStar lamStar tStar) ∧
      ∀ u₁ lam₁ t₁ u₂ lam₂ t₂,
        IsFinalSDPOptimal C d H f g θHat η u₁ lam₁ t₁ →
        IsFinalSDPOptimal C d H f g θHat η u₂ lam₂ t₂ →
        u₁ = u₂ ∧ t₁ = t₂ := by
  obtain ⟨uStar, huStar, _⟩ := existsUnique_isRobustQPOptimal C d H f g θHat η hfeas
  obtain ⟨lamStar, hfin⟩ :=
    (isRobustQPOptimal_iff_exists_isFinalSDPOptimal C d H f g θHat hη uStar).mp huStar
  exact ⟨⟨uStar, lamStar, ‖uStar‖ ^ 2, hfin⟩,
    fun _ _ _ _ _ _ h₁ h₂ ↦ eq_of_isFinalSDPOptimal hη h₁ h₂⟩

end SProcedureSDPEquivalence

/-! ## 4. End-to-End Closed-Loop Safe Control Synthesis on $[0, \infty)$ -/

section ClosedLoopSafety

/-- **End-to-end closed-loop safe control synthesis (general differentiability form)**: along any
coupled human-robot trajectory `(xA, xR)` on `[0, ∞)` with true unknown parameter `θ`, online
parameter estimate `θHat : ℝ → EuclideanSpace ℝ (Fin p)`, and uncertainty radius `η : ℝ → ℝ`
satisfying `0 ≤ η s ∧ ‖θ - θHat s‖ ≤ η s` for all `s ≥ 0`, if at every `s ≥ 0` the robot control
`uR s` admits `(lam s, tEpi s)` feasible for the state-dependent final CBF-SDP, then under real-root
CBF gains (`4 * β ≤ α ^ 2`) and initial safe state/rate conditions, `xA t ∈ safeSet h` for all
`t ≥ 0`. -/
theorem mem_safeSet_of_closedLoop_finalSDPFeasible {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {θHat : ℝ → EuclideanSpace ℝ (Fin p)} {η : ℝ → ℝ} {α β : ℝ}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)} {lam tEpi : ℝ → ℝ}
    (htraj : IsCoupledTrajectoryOn G f θ uR (Set.Ici 0) xA xR)
    (hh : ∀ s ∈ Set.Ici 0, DifferentiableAt ℝ h (xA s))
    (hW : ∀ s ∈ Set.Ici 0, DifferentiableAt ℝ (Function.uncurry (barrierW G h)) (xA s, xR s))
    (hV : ∀ s ∈ Set.Ici 0, DifferentiableAt ℝ (Function.uncurry (barrierV f h)) (xA s, xR s))
    (hdisc : 4 * β ≤ α ^ 2)
    (h0 : xA 0 ∈ safeSet h)
    (hd0 : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) +
      ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * h (xA 0))
    (hunc : ∀ s ∈ Set.Ici 0, 0 ≤ η s ∧ ‖θ - θHat s‖ ≤ η s)
    (hsdp : ∀ s ∈ Set.Ici 0,
      IsFinalSDPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
        (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h α (xA s) (xR s))
        (cbfScalarG f h α β (xA s) (xR s)) (θHat s) (η s) (uR s) (lam s) (tEpi s))
    {t : ℝ} (ht : 0 ≤ t) :
    xA t ∈ safeSet h := by
  refine mem_safeSet_of_coupledTrajectory_affine_ineq htraj hh hW hV hdisc h0 hd0
    (fun s hs ↦ ?_) ht
  have hrob : IsRobustQPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
      (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h α (xA s) (xR s))
      (cbfScalarG f h α β (xA s) (xR s)) (θHat s) (η s) (uR s) :=
    (isRobustQPFeasible_iff_exists_isFinalSDPFeasible _ _ _ _ _ (θHat s) (hunc s hs).1
      (uR s)).mpr ⟨lam s, tEpi s, hsdp s hs⟩
  exact isNominalQPFeasible_iff.mp ((isRobustQPFeasible_iff.mp hrob) θ (hunc s hs).2)

/-- **End-to-end closed-loop safe control synthesis ($C^2$ barrier / $C^1$ dynamics)**: smoothness-
discharged specialization of `mem_safeSet_of_closedLoop_finalSDPFeasible` for `ContDiff ℝ 2 h`,
`ContDiff ℝ 1 (Function.uncurry G)`, and `ContDiff ℝ 1 (Function.uncurry f)`. -/
theorem mem_safeSet_of_closedLoop_finalSDPFeasible_contDiff {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {θHat : ℝ → EuclideanSpace ℝ (Fin p)} {η : ℝ → ℝ} {α β : ℝ}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)} {lam tEpi : ℝ → ℝ}
    (htraj : IsCoupledTrajectoryOn G f θ uR (Set.Ici 0) xA xR)
    (hh : ContDiff ℝ 2 h) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hdisc : 4 * β ≤ α ^ 2)
    (h0 : xA 0 ∈ safeSet h)
    (hd0 : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) +
      ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * h (xA 0))
    (hunc : ∀ s ∈ Set.Ici 0, 0 ≤ η s ∧ ‖θ - θHat s‖ ≤ η s)
    (hsdp : ∀ s ∈ Set.Ici 0,
      IsFinalSDPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
        (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h α (xA s) (xR s))
        (cbfScalarG f h α β (xA s) (xR s)) (θHat s) (η s) (uR s) (lam s) (tEpi s))
    {t : ℝ} (ht : 0 ≤ t) :
    xA t ∈ safeSet h :=
  mem_safeSet_of_closedLoop_finalSDPFeasible htraj
    (fun s _ ↦ differentiable_of_contDiff_two hh (xA s))
    (fun s _ ↦ differentiable_uncurry_barrierW hh hG (xA s, xR s))
    (fun s _ ↦ differentiable_uncurry_barrierV hh hf (xA s, xR s))
    hdisc h0 hd0 hunc hsdp ht

/-- Under a non-increasing parameter-uncertainty adaptation schedule `AntitoneOn η (Set.Ici 0)`,
for any `0 ≤ s₁ ≤ s₂` with `0 ≤ η s₂`, final CBF-SDP feasibility at radius `η s₁` implies final
CBF-SDP feasibility at the shrunk radius `η s₂`, and the optimal control effort `t` does not
increase (`t₂ ≤ t₁`). -/
theorem finalSDPFeasible_and_optimal_norm_of_antitoneOn {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) {η : ℝ → ℝ} (hanti : AntitoneOn η (Set.Ici 0))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hη₂ : 0 ≤ η s₂) :
    (∀ uR lam₁ t₁, IsFinalSDPFeasible C d H f g θHat (η s₁) uR lam₁ t₁ →
      ∃ lam₂ t₂, IsFinalSDPFeasible C d H f g θHat (η s₂) uR lam₂ t₂) ∧
    (∀ u₁ lam₁ t₁ u₂ lam₂ t₂,
      IsFinalSDPOptimal C d H f g θHat (η s₁) u₁ lam₁ t₁ →
      IsFinalSDPOptimal C d H f g θHat (η s₂) u₂ lam₂ t₂ →
      t₂ ≤ t₁) := by
  have hle : η s₂ ≤ η s₁ := hanti hs₁ (hs₁.trans hs₁₂) hs₁₂
  have hη₁ : 0 ≤ η s₁ := hη₂.trans hle
  have hrob_mono : ∀ uR,
      IsRobustQPFeasible C d H f g θHat (η s₁) uR →
      IsRobustQPFeasible C d H f g θHat (η s₂) uR := fun uR hrob₁ ↦ by
    rw [isRobustQPFeasible_iff] at hrob₁ ⊢
    exact fun θTilde hθ ↦ hrob₁ θTilde (hθ.trans hle)
  refine ⟨fun uR lam₁ t₁ hfin₁ ↦ ?_, fun u₁ lam₁ t₁ u₂ lam₂ t₂ hopt₁ hopt₂ ↦ ?_⟩
  · have hrob₁ := (isRobustQPFeasible_iff_exists_isFinalSDPFeasible C d H f g θHat hη₁ uR).mpr
      ⟨lam₁, t₁, hfin₁⟩
    exact (isRobustQPFeasible_iff_exists_isFinalSDPFeasible C d H f g θHat hη₂ uR).mp
      (hrob_mono uR hrob₁)
  · obtain ⟨hpre₁, ht₁⟩ :=
      (isFinalSDPOptimal_iff_isPreFinalSDPOptimal C d H f g θHat (η s₁) u₁ lam₁ t₁).mp hopt₁
    obtain ⟨hpre₂, ht₂⟩ :=
      (isFinalSDPOptimal_iff_isPreFinalSDPOptimal C d H f g θHat (η s₂) u₂ lam₂ t₂).mp hopt₂
    have hrob₁ : IsRobustQPOptimal C d H f g θHat (η s₁) u₁ :=
      (isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal C d H f g θHat hη₁ u₁).mpr ⟨lam₁, hpre₁⟩
    have hrob₂ : IsRobustQPOptimal C d H f g θHat (η s₂) u₂ :=
      (isRobustQPOptimal_iff_exists_isPreFinalSDPOptimal C d H f g θHat hη₂ u₂).mpr ⟨lam₂, hpre₂⟩
    rw [ht₁, ht₂]
    exact (isRobustQPOptimal_iff.mp hrob₂).2 u₁ (hrob_mono u₁ (isRobustQPOptimal_iff.mp hrob₁).1)

/-- Closed-loop forward invariance under a non-increasing online uncertainty law
`AntitoneOn η (Set.Ici 0)`: if online estimation satisfies `‖θ - θHat s‖ ≤ η s` for all `s ≥ 0` and
the robot synthesizes a final CBF-SDP feasible control using either the current online radius or any
conservative earlier bound `η (τ s)` (`τ s ∈ Set.Icc 0 s`, including the initial bound `τ s = 0` or
instantaneous adaptation `τ s = s`), then `xA t ∈ safeSet h` for all `t ≥ 0`. -/
theorem mem_safeSet_of_closedLoop_aPrioriSDP_of_antitoneOn {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {θHat : ℝ → EuclideanSpace ℝ (Fin p)} {η τ : ℝ → ℝ} {α β : ℝ}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)} {lam tEpi : ℝ → ℝ}
    (htraj : IsCoupledTrajectoryOn G f θ uR (Set.Ici 0) xA xR)
    (hh : ContDiff ℝ 2 h) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hdisc : 4 * β ≤ α ^ 2)
    (h0 : xA 0 ∈ safeSet h)
    (hd0 : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) +
      ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * h (xA 0))
    (hanti : AntitoneOn η (Set.Ici 0))
    (hτ : ∀ s ∈ Set.Ici 0, τ s ∈ Set.Icc 0 s)
    (herr : ∀ s ∈ Set.Ici 0, ‖θ - θHat s‖ ≤ η s)
    (hsdp : ∀ s ∈ Set.Ici 0,
      IsFinalSDPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
        (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h α (xA s) (xR s))
        (cbfScalarG f h α β (xA s) (xR s)) (θHat s) (η (τ s)) (uR s) (lam s) (tEpi s))
    {t : ℝ} (ht : 0 ≤ t) :
    xA t ∈ safeSet h := by
  refine mem_safeSet_of_closedLoop_finalSDPFeasible_contDiff (η := fun s ↦ η (τ s))
    htraj hh hG hf hdisc h0 hd0 (fun s hs ↦ ?_) hsdp ht
  have hle : η s ≤ η (τ s) := hanti (hτ s hs).1 hs (hτ s hs).2
  have hbound : ‖θ - θHat s‖ ≤ η (τ s) := (herr s hs).trans hle
  exact ⟨(norm_nonneg _).trans hbound, hbound⟩

end ClosedLoopSafety

/-! ## 5. Discrepancy Counterexample and Active Planar Dynamics-to-SDP Witness -/

section PlanarCounterexampleAndWitness

/-- State-dependent smooth planar basis matrix `G(xA, xR) = [[0, 1], [xA 0, 0]]` used in the
compiled-source asymmetry counterexample and active closed-loop CBF-SDP witness. -/
private def asymmPlanarG (xA _xR : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then xA 0 else 0

private lemma contDiff_uncurry_asymmPlanarG :
    ContDiff ℝ 1 (Function.uncurry asymmPlanarG) := by
  have hpi : ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        fun i j : Fin 2 ↦ asymmPlanarG q.1 q.2 i j) := by
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [asymmPlanarG] using (contDiff_const : ContDiff ℝ 1 fun _ ↦ (0 : ℝ))
    · simpa [asymmPlanarG] using (contDiff_const : ContDiff ℝ 1 fun _ ↦ (1 : ℝ))
    · have hproj : ContDiff ℝ 1
          (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
      simpa [asymmPlanarG] using hproj
    · simpa [asymmPlanarG] using (contDiff_const : ContDiff ℝ 1 fun _ ↦ (0 : ℝ))
  exact hpi

private lemma barrierW_asymmPlanarG_eq (y xR : EuclideanSpace ℝ (Fin 2)) :
    barrierW asymmPlanarG (planarDiskBarrier 1) y xR =
      ((2 * y 0) * y 1) • EuclideanSpace.single 0 1 +
        (2 * y 0) • EuclideanSpace.single 1 1 := by
  ext k
  rw [barrierW_apply, gradient_planarDiskBarrier]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  fin_cases k
  · simp [asymmPlanarG]; ring
  · simp [asymmPlanarG]

private lemma cbfMatC_asymmPlanarG_eq_zero (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfMatC asymmPlanarG (planarDiskBarrier 1) xA xR = 0 := by
  have hconst : (fun z ↦ barrierW asymmPlanarG (planarDiskBarrier 1) xA z) =
      fun _ ↦ barrierW asymmPlanarG (planarDiskBarrier 1) xA xR := by
    ext z k
    rw [barrierW_asymmPlanarG_eq, barrierW_asymmPlanarG_eq]
  have hfd : fderiv ℝ (fun z ↦ barrierW asymmPlanarG (planarDiskBarrier 1) xA z) xR = 0 := by
    rw [hconst]
    exact (hasFDerivAt_const _ xR).fderiv
  rw [cbfMatC_apply, jacobianWR_apply, hfd, ContinuousLinearMap.toLinearMap_zero, map_zero,
    neg_zero]

private lemma toEuclideanLin_symm_apply {p q : ℕ}
    (L : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) (i : Fin p) (j : Fin q) :
    Matrix.toEuclideanLin.symm L i j = L (EuclideanSpace.single j 1) i := by
  have hmat (A : Matrix (Fin p) (Fin q) ℝ) :
      (A.toEuclideanLin (EuclideanSpace.single j 1)) i = A i j := by
    simp [Matrix.toLpLin_apply]
  rw [← hmat (Matrix.toEuclideanLin.symm L), LinearEquiv.apply_symm_apply]

private lemma jacobianWA_asymmPlanarG_entries (xA xR : EuclideanSpace ℝ (Fin 2)) :
    let J := jacobianWA asymmPlanarG (planarDiskBarrier 1) xA xR
    J 0 0 = 2 * xA 1 ∧ J 0 1 = 2 * xA 0 ∧ J 1 0 = 2 ∧ J 1 1 = 0 := by
  intro J
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hp₀ : ∀ y, p₀ y = y 0 := fun _ ↦ rfl
  have hp₁ : ∀ y, p₁ y = y 1 := fun _ ↦ rfl
  have hfun : (fun y ↦ barrierW asymmPlanarG (planarDiskBarrier 1) y xR) =
      fun y ↦ ((2 * p₀ y) * p₁ y) • e₀ + (2 * p₀ y) • e₁ := by
    ext y k
    rw [barrierW_asymmPlanarG_eq, hp₀, hp₁]
  have hd_prod : HasFDerivAt (fun y ↦ (2 * p₀ y) * p₁ y)
      ((2 * p₀ xA) • p₁ + p₁ xA • ((2 : ℝ) • p₀)) xA :=
    (p₀.hasFDerivAt.const_mul (2 : ℝ)).mul p₁.hasFDerivAt
  have hd_all : HasFDerivAt (fun y ↦ ((2 * p₀ y) * p₁ y) • e₀ + (2 * p₀ y) • e₁)
      (((2 * p₀ xA) • p₁ + p₁ xA • ((2 : ℝ) • p₀)).smulRight e₀ +
        ((2 : ℝ) • p₀).smulRight e₁) xA :=
    (hd_prod.smul_const e₀).add ((p₀.hasFDerivAt.const_mul (2 : ℝ)).smul_const e₁)
  have hfd : fderiv ℝ (fun y ↦ barrierW asymmPlanarG (planarDiskBarrier 1) y xR) xA =
      (((2 * p₀ xA) • p₁ + p₁ xA • ((2 : ℝ) • p₀)).smulRight e₀ +
        ((2 : ℝ) • p₀).smulRight e₁) := by
    rw [hfun, hd_all.fderiv]
  have hJ : ∀ i j, J i j =
      ((((2 * p₀ xA) • p₁ + p₁ xA • ((2 : ℝ) • p₀)).smulRight e₀ +
        ((2 : ℝ) • p₀).smulRight e₁) (EuclideanSpace.single j 1)) i := fun i j ↦ by
    dsimp only [J]
    rw [jacobianWA_apply, toEuclideanLin_symm_apply, hfd]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJ]; simp [p₀, p₁, e₀, e₁]; ring
  · rw [hJ]; simp [p₀, p₁, e₀, e₁]
  · rw [hJ]; simp [p₀, p₁, e₀, e₁]
  · rw [hJ]; simp [p₀, p₁, e₀, e₁]

private lemma cbfMatH_asymmPlanarG_entries (xA xR : EuclideanSpace ℝ (Fin 2)) :
    let H := cbfMatH asymmPlanarG (planarDiskBarrier 1) xA xR
    H 0 0 = 2 * xA 0 ^ 2 ∧ H 0 1 = 2 * xA 1 ∧ H 1 0 = 0 ∧ H 1 1 = 2 := by
  intro H
  obtain ⟨h00, h01, h10, h11⟩ := jacobianWA_asymmPlanarG_entries xA xR
  dsimp only [H]
  rw [cbfMatH_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
    simp [asymmPlanarG]; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
    simp [asymmPlanarG]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
    simp [asymmPlanarG]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
    simp [asymmPlanarG]

private lemma benchmark_planar_eval :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := planarDiskBarrier 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y z ↦ y - z
    let xA : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + (1 : ℝ) • e₁
    let θHat : EuclideanSpace ℝ (Fin 2) := (-1 : ℝ) • e₀ + (-2 : ℝ) • e₁
    let H_cbf := cbfMatH asymmPlanarG h xA xA
    let f_cbf := cbfVecF asymmPlanarG f h 2 xA xA
    let g_cbf := cbfScalarG f h 2 1 xA xA
    xA ∈ safeSet h ∧
    cbfVecD f h xA xA = (4 : ℝ) • e₀ + (2 : ℝ) • e₁ ∧
    ¬ H_cbf.IsSymm ∧
    (∀ z : EuclideanSpace ℝ (Fin 2),
      ⟪z, (normMatH 1 H_cbf).toEuclideanLin z⟫_ℝ +
          ⟪normVecF 1 H_cbf f_cbf θHat, z⟫_ℝ +
          normScalarG H_cbf f_cbf g_cbf θHat =
        (15 / 2 : ℝ) * (z 0 - 3 / 5) ^ 2 +
          2 * (z 1 + (1 / 2) * z 0 + 1 / 2) ^ 2 - 76 / 5) ∧
    (⟪e₀, ((1 : ℝ) ^ 2 • H_cbf).toEuclideanLin e₀⟫_ℝ +
        ⟪(1 : ℝ) • f_cbf + (2 * (1 : ℝ)) • H_cbf.toEuclideanLin θHat, e₀⟫_ℝ +
        normScalarG H_cbf f_cbf g_cbf θHat = -16) := by
  intro e₀ e₁ h f xA θHat H_cbf f_cbf g_cbf
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have hxA0 : xA 0 = 2 := by simp [xA, e₀, e₁]
  have hxA1 : xA 1 = 1 := by simp [xA, e₀, e₁]
  have hθ0 : θHat 0 = -1 := by simp [θHat, e₀, e₁]
  have hθ1 : θHat 1 = -2 := by simp [θHat, e₀, e₁]
  obtain ⟨hH00, hH01, hH10, hH11⟩ := cbfMatH_asymmPlanarG_entries xA xA
  rw [hxA0] at hH00
  rw [hxA1] at hH01
  have hH00' : H_cbf 0 0 = 8 := by dsimp [H_cbf, h]; linarith
  have hH01' : H_cbf 0 1 = 2 := by dsimp [H_cbf, h]; linarith
  have hH10' : H_cbf 1 0 = 0 := hH10
  have hH11' : H_cbf 1 1 = 2 := hH11
  have hsafe : xA ∈ safeSet h := by
    dsimp only [h]
    rw [mem_safeSet_iff, planarDiskBarrier_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hxA0, hxA1]
    norm_num
  have hd_eq : cbfVecD f h xA xA = (4 : ℝ) • e₀ + (2 : ℝ) • e₁ := by
    dsimp only [f, h]
    rw [cbfVecD_planarDiskBarrier_repulsive]
    ext k; fin_cases k <;> simp [xA, e₀, e₁]; norm_num
  have hnot_symm : ¬ H_cbf.IsSymm := by
    intro hsym
    have h01 := hsym.apply 0 1
    rw [hH10', hH01'] at h01
    norm_num at h01
  have hf_cbf0 : f_cbf 0 = 12 := by
    dsimp only [f_cbf, f, h]
    rw [cbfVecF_apply, sub_self, map_zero, zero_add, gradVA_planarDiskBarrier_repulsive,
      barrierW_asymmPlanarG_eq]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, asymmPlanarG, hxA0, hxA1]
    norm_num
  have hf_cbf1 : f_cbf 1 = 12 := by
    dsimp only [f_cbf, f, h]
    rw [cbfVecF_apply, sub_self, map_zero, zero_add, gradVA_planarDiskBarrier_repulsive,
      barrierW_asymmPlanarG_eq]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, asymmPlanarG, hxA0, hxA1]
    norm_num
  have hg_cbf : g_cbf = 4 := by
    dsimp only [g_cbf, f, h]
    rw [cbfScalarG_apply, barrierV_apply, sub_self, inner_zero_right, inner_zero_left,
      planarDiskBarrier_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hxA0, hxA1]
    norm_num
  have hnormG : normScalarG H_cbf f_cbf g_cbf θHat = -12 := by
    rw [normScalarG_def, hg_cbf]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hθ0, hθ1, hH00', hH01', hH10', hH11',
      hf_cbf0, hf_cbf1]
    norm_num
  refine ⟨hsafe, hd_eq, hnot_symm, fun z ↦ ?_, ?_⟩
  · rw [hnormG]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, normMatH_apply, normVecF_apply, symmPart_apply,
      hθ0, hθ1, hH00', hH01', hH10', hH11', hf_cbf0, hf_cbf1]
    ring
  · rw [hnormG]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, he₀0, he₀1, hθ0, hθ1, hH00', hH01', hH10', hH11',
      hf_cbf0, hf_cbf1]
    norm_num

/-- **Compiled-source discrepancy counterexample**: on smooth ($C^2$/$C^1$) planar dynamics with
safety index `h = planarDiskBarrier 1` and repulsive drift `f xA xR = xA - xR`, there exist a
smooth basis matrix `G`, a safe state `(xA, xR)` (`xA ∈ safeSet h`) with genuine relative-degree-two
actuation (`cbfVecD f h xA xR ≠ 0`), parameter estimate `θHat`, positive uncertainty radius `η > 0`,
real-root gains `α > 0, β > 0` (`4 * β ≤ α ^ 2`), and robot control `uR` such that:
1. `cbfMatH G h xA xR` is not symmetric, and the raw block matrix `Q_raw` with `(η ^ 2) • H` in its
   upper-left block is not symmetric (violating the symmetry hypothesis of the $\mathcal{S}$-lemma);
2. `uR` satisfies `IsRobustQPFeasible`, `IsNormalizedQPFeasible`, and `IsFinalSDPFeasible` under
   the symmetrized formulation;
3. `uR` violates the literal unsymmetrized normalized inequality using `(η ^ 2) • H` and
   `η • f + (2 * η) • H θHat`. -/
theorem unsymmetrized_cbfMatH_counterexample :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := planarDiskBarrier 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun xA xR ↦ xA - xR
    ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (xA xR θHat uR : EuclideanSpace ℝ (Fin 2)) (η α β : ℝ),
      ContDiff ℝ 2 h ∧
      ContDiff ℝ 1 (Function.uncurry G) ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      0 < η ∧ 0 < α ∧ 0 < β ∧ 4 * β ≤ α ^ 2 ∧
      xA ∈ safeSet h ∧
      cbfVecD f h xA xR ≠ 0 ∧
      ¬ (cbfMatH G h xA xR).IsSymm ∧
      ¬ (Matrix.fromBlocks ((η ^ 2) • cbfMatH G h xA xR)
          (Matrix.of fun i (_ : Unit) ↦
            (1 / 2 : ℝ) * (η • cbfVecF G f h α xA xR +
              (2 * η) • (cbfMatH G h xA xR).toEuclideanLin θHat -
              (η • cbfMatC G h xA xR).toEuclideanLin uR) i)
          (Matrix.of fun (_ : Unit) j ↦
            (1 / 2 : ℝ) * (η • cbfVecF G f h α xA xR +
              (2 * η) • (cbfMatH G h xA xR).toEuclideanLin θHat -
              (η • cbfMatC G h xA xR).toEuclideanLin uR) j)
          (Matrix.of fun (_ _ : Unit) ↦
            normScalarG (cbfMatH G h xA xR) (cbfVecF G f h α xA xR)
              (cbfScalarG f h α β xA xR) θHat -
              ⟪(cbfMatC G h xA xR)ᵀ.toEuclideanLin θHat +
                cbfVecD f h xA xR, uR⟫_ℝ)).IsSymm ∧
      IsRobustQPFeasible (cbfMatC G h xA xR) (cbfVecD f h xA xR) (cbfMatH G h xA xR)
        (cbfVecF G f h α xA xR) (cbfScalarG f h α β xA xR) θHat η uR ∧
      IsNormalizedQPFeasible (cbfMatC G h xA xR) (cbfVecD f h xA xR) (cbfMatH G h xA xR)
        (cbfVecF G f h α xA xR) (cbfScalarG f h α β xA xR) θHat η uR ∧
      (∃ lam t : ℝ,
        IsFinalSDPFeasible (cbfMatC G h xA xR) (cbfVecD f h xA xR) (cbfMatH G h xA xR)
          (cbfVecF G f h α xA xR) (cbfScalarG f h α β xA xR) θHat η uR lam t) ∧
      ¬ ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 1 →
        ⟪(η • cbfMatC G h xA xR)ᵀ.toEuclideanLin z +
            ((cbfMatC G h xA xR)ᵀ.toEuclideanLin θHat + cbfVecD f h xA xR), uR⟫_ℝ ≤
          ⟪z, ((η ^ 2) • cbfMatH G h xA xR).toEuclideanLin z⟫_ℝ +
            ⟪η • cbfVecF G f h α xA xR +
                (2 * η) • (cbfMatH G h xA xR).toEuclideanLin θHat, z⟫_ℝ +
            normScalarG (cbfMatH G h xA xR) (cbfVecF G f h α xA xR)
              (cbfScalarG f h α β xA xR) θHat := by
  intro h f
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let xA : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + (1 : ℝ) • e₁
  let θHat : EuclideanSpace ℝ (Fin 2) := (-1 : ℝ) • e₀ + (-2 : ℝ) • e₁
  let uR : EuclideanSpace ℝ (Fin 2) := (-(31 / 4 : ℝ)) • e₁
  obtain ⟨hsafe, hd_eq, hnot_symm, hquad_true, hquad_raw⟩ := benchmark_planar_eval
  have hC0 : cbfMatC asymmPlanarG h xA xA = 0 := cbfMatC_asymmPlanarG_eq_zero xA xA
  have hd_ne : cbfVecD f h xA xA ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hd_eq.symm.trans h0)
    simp at hcoord
  have hlhs_uR : ⟪cbfVecD f h xA xA, uR⟫_ℝ = -31 / 2 := by
    rw [hd_eq]
    simp [uR, e₁, PiLp.inner_apply]
    norm_num
  have hnorm_feas : IsNormalizedQPFeasible (cbfMatC asymmPlanarG h xA xA) (cbfVecD f h xA xA)
      (cbfMatH asymmPlanarG h xA xA) (cbfVecF asymmPlanarG f h 2 xA xA)
      (cbfScalarG f h 2 1 xA xA) θHat 1 uR := by
    rw [isNormalizedQPFeasible_iff]
    intro z _
    have hnormC : normMatC 1 (cbfMatC asymmPlanarG h xA xA) = 0 := by
      rw [normMatC_def, hC0, smul_zero]
    have hnormD : normVecD (cbfMatC asymmPlanarG h xA xA) (cbfVecD f h xA xA) θHat =
        cbfVecD f h xA xA := by
      rw [normVecD_def, hC0, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, zero_add]
    rw [hnormC, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, zero_add, hnormD, hlhs_uR,
      hquad_true z]
    nlinarith [sq_nonneg (z 0 - 3 / 5), sq_nonneg (z 1 + (1 / 2) * z 0 + 1 / 2)]
  have hrob_feas : IsRobustQPFeasible (cbfMatC asymmPlanarG h xA xA) (cbfVecD f h xA xA)
      (cbfMatH asymmPlanarG h xA xA) (cbfVecF asymmPlanarG f h 2 xA xA)
      (cbfScalarG f h 2 1 xA xA) θHat 1 uR :=
    (isRobustQPFeasible_iff_isNormalizedQPFeasible _ _ _ _ _ θHat zero_le_one uR).mpr hnorm_feas
  have hsdp_feas :=
    (isRobustQPFeasible_iff_exists_isFinalSDPFeasible _ _ _ _ _ θHat zero_le_one uR).mp hrob_feas
  refine ⟨asymmPlanarG, xA, xA, θHat, uR, 1, 2, 1,
    contDiff_planarDiskBarrier 1, contDiff_uncurry_asymmPlanarG, contDiff_fst.sub contDiff_snd,
    one_pos, by norm_num, by norm_num, by norm_num, hsafe, hd_ne, hnot_symm, ?_,
    hrob_feas, hnorm_feas, hsdp_feas, ?_⟩
  · intro hQsym
    change ¬ (cbfMatH asymmPlanarG h xA xA).IsSymm at hnot_symm
    apply hnot_symm
    ext i j
    rw [Matrix.transpose_apply]
    have hij := hQsym.apply (Sum.inl i) (Sum.inl j)
    simpa only [Matrix.fromBlocks_apply₁₁, one_pow, one_smul] using hij
  · intro hraw
    have he₀_norm : ‖e₀‖ ≤ 1 := by simp [e₀]
    have heval := hraw e₀ he₀_norm
    rw [hC0, smul_zero, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, zero_add,
      LinearMap.zero_apply, zero_add, hlhs_uR, hquad_raw] at heval
    norm_num at heval

/-- **Joint intended-domain non-vacuity witness**: on the coupled relative-degree-two planar system
(`h = planarDiskBarrier 1`, repulsive drift `f xA xR = xA - xR`, state-dependent basis matrix `G`
with asymmetric `cbfMatH`), at a safe state `xA ∈ safeSet h` with `η > 0`, there exists an active
optimal robot control `uStar ≠ 0` (`uStar = (-76 / 25, -38 / 25)`) and dual multiplier `lamStar ≥ 0`
simultaneously solving both `IsRobustQPOptimal` and `IsFinalSDPOptimal` with unique optimal control
and epigraph value. -/
theorem exists_coupled_planar_cbfSDP_witness :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := planarDiskBarrier 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun xA xR ↦ xA - xR
    ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (xA xR θHat uStar : EuclideanSpace ℝ (Fin 2)) (η α β lamStar : ℝ),
      ContDiff ℝ 2 h ∧
      ContDiff ℝ 1 (Function.uncurry G) ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      0 < η ∧ 0 < α ∧ 0 < β ∧ 4 * β ≤ α ^ 2 ∧
      xA ∈ safeSet h ∧
      cbfVecD f h xA xR ≠ 0 ∧
      ¬ (cbfMatH G h xA xR).IsSymm ∧
      uStar ≠ 0 ∧
      IsRobustQPOptimal (cbfMatC G h xA xR) (cbfVecD f h xA xR) (cbfMatH G h xA xR)
        (cbfVecF G f h α xA xR) (cbfScalarG f h α β xA xR) θHat η uStar ∧
      IsFinalSDPOptimal (cbfMatC G h xA xR) (cbfVecD f h xA xR) (cbfMatH G h xA xR)
        (cbfVecF G f h α xA xR) (cbfScalarG f h α β xA xR) θHat η uStar lamStar (‖uStar‖ ^ 2) ∧
      ∀ u' lam' t',
        IsFinalSDPOptimal (cbfMatC G h xA xR) (cbfVecD f h xA xR) (cbfMatH G h xA xR)
          (cbfVecF G f h α xA xR) (cbfScalarG f h α β xA xR) θHat η u' lam' t' →
        u' = uStar ∧ t' = ‖uStar‖ ^ 2 := by
  intro h f
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  have he₁1 : e₁ 1 = 1 := by simp [e₁]
  let xA : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + (1 : ℝ) • e₁
  let θHat : EuclideanSpace ℝ (Fin 2) := (-1 : ℝ) • e₀ + (-2 : ℝ) • e₁
  let uStar : EuclideanSpace ℝ (Fin 2) := (-76 / 25 : ℝ) • e₀ + (-38 / 25 : ℝ) • e₁
  obtain ⟨hsafe, hd_eq, hnot_symm, hquad_true, _⟩ := benchmark_planar_eval
  have hC0 : cbfMatC asymmPlanarG h xA xA = 0 := cbfMatC_asymmPlanarG_eq_zero xA xA
  have hnormC : normMatC 1 (cbfMatC asymmPlanarG h xA xA) = 0 := by
    rw [normMatC_def, hC0, smul_zero]
  have hnormD : normVecD (cbfMatC asymmPlanarG h xA xA) (cbfVecD f h xA xA) θHat =
      cbfVecD f h xA xA := by
    rw [normVecD_def, hC0, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, zero_add]
  have hd_ne : cbfVecD f h xA xA ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hd_eq.symm.trans h0)
    simp at hcoord
  have huStar_ne : uStar ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [uStar, e₀, e₁] at hcoord
  have huStar_sq : ‖uStar‖ ^ 2 = 1444 / 125 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [uStar, e₀, e₁]
    norm_num
  have hlhs_uStar : ⟪cbfVecD f h xA xA, uStar⟫_ℝ = -76 / 5 := by
    rw [hd_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      uStar, he₀0, he₀1, he₁0, he₁1]
    norm_num
  have hnorm_feas : IsNormalizedQPFeasible (cbfMatC asymmPlanarG h xA xA) (cbfVecD f h xA xA)
      (cbfMatH asymmPlanarG h xA xA) (cbfVecF asymmPlanarG f h 2 xA xA)
      (cbfScalarG f h 2 1 xA xA) θHat 1 uStar := by
    rw [isNormalizedQPFeasible_iff]
    intro z _
    rw [hnormC, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, zero_add, hnormD,
      hlhs_uStar, hquad_true z]
    nlinarith [sq_nonneg (z 0 - 3 / 5), sq_nonneg (z 1 + (1 / 2) * z 0 + 1 / 2)]
  have hnorm_opt : IsNormalizedQPOptimal (cbfMatC asymmPlanarG h xA xA) (cbfVecD f h xA xA)
      (cbfMatH asymmPlanarG h xA xA) (cbfVecF asymmPlanarG f h 2 xA xA)
      (cbfScalarG f h 2 1 xA xA) θHat 1 uStar := by
    rw [isNormalizedQPOptimal_iff]
    refine ⟨hnorm_feas, fun uR huR ↦ ?_⟩
    let zStar : EuclideanSpace ℝ (Fin 2) := (3 / 5 : ℝ) • e₀ + (-4 / 5 : ℝ) • e₁
    have hzStar_norm : ‖zStar‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg zStar), ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [zStar, e₀, e₁]
      norm_num
    have hzStar0 : zStar 0 = 3 / 5 := by simp [zStar, e₀, e₁]
    have hzStar1 : zStar 1 = -4 / 5 := by simp [zStar, e₀, e₁]
    have hduR := (isNormalizedQPFeasible_iff.mp huR) zStar hzStar_norm
    rw [hnormC, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, zero_add, hnormD,
      hquad_true zStar, hzStar0, hzStar1] at hduR
    have hlin : 4 * uR 0 + 2 * uR 1 ≤ -76 / 5 := by
      rw [hd_eq] at hduR
      simp [PiLp.inner_apply, Fin.sum_univ_two] at hduR
      linarith
    have hnorm_uR : ‖uR‖ ^ 2 = uR 0 ^ 2 + uR 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [huStar_sq, hnorm_uR]
    nlinarith [sq_nonneg (2 * uR 0 - 4 * uR 1)]
  have hrob_opt : IsRobustQPOptimal (cbfMatC asymmPlanarG h xA xA) (cbfVecD f h xA xA)
      (cbfMatH asymmPlanarG h xA xA) (cbfVecF asymmPlanarG f h 2 xA xA)
      (cbfScalarG f h 2 1 xA xA) θHat 1 uStar :=
    (isRobustQPOptimal_iff_isNormalizedQPOptimal _ _ _ _ _ θHat zero_le_one uStar).mpr hnorm_opt
  obtain ⟨lamStar, hfin_opt⟩ :=
    (isRobustQPOptimal_iff_exists_isFinalSDPOptimal _ _ _ _ _ θHat zero_le_one uStar).mp hrob_opt
  refine ⟨asymmPlanarG, xA, xA, θHat, uStar, 1, 2, 1, lamStar,
    contDiff_planarDiskBarrier 1, contDiff_uncurry_asymmPlanarG, contDiff_fst.sub contDiff_snd,
    one_pos, by norm_num, by norm_num, by norm_num, hsafe, hd_ne, hnot_symm, huStar_ne,
    hrob_opt, hfin_opt, fun u' lam' t' hfin' ↦ ?_⟩
  exact eq_of_isFinalSDPOptimal zero_le_one hfin' hfin_opt

/-- **Dynamic closed-loop trajectory witness**: instantiates
`mem_safeSet_of_closedLoop_aPrioriSDP_of_antitoneOn` on a genuinely active, time-varying closed-loop
planar system (`h = planarDiskBarrier 1`, repulsive drift `f xA xR = xA - xR`, identity basis matrix
`G _ _ = 1`, nonzero parameter `θ = e₀`, decaying estimate `θHat s`, strictly positive antitone
uncertainty bound `η s = exp (-s)`, delayed schedule `τ s = s / 2`, active control `uR s = e₀`, and
moving trajectory `xA s = xR s = (3 + s) • e₀`), certifying online `IsFinalSDPFeasible` and forward
invariance `xA t ∈ safeSet h` for all `t ≥ 0`. -/
theorem exists_closedLoop_antitone_cbfSDP_trajectory_witness :
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := planarDiskBarrier 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun xA xR ↦ xA - xR
    ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (θ : EuclideanSpace ℝ (Fin 2)) (θHat : ℝ → EuclideanSpace ℝ (Fin 2))
      (η τ : ℝ → ℝ) (α β : ℝ) (xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2))
      (lam tEpi : ℝ → ℝ),
      ContDiff ℝ 2 h ∧
      ContDiff ℝ 1 (Function.uncurry G) ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      θ ≠ 0 ∧ (∀ s ∈ Set.Ici 0, uR s ≠ 0) ∧
      0 < α ∧ 0 < β ∧ 4 * β ≤ α ^ 2 ∧
      IsCoupledTrajectoryOn G f θ uR (Set.Ici 0) xA xR ∧
      xA 0 ∈ safeSet h ∧
      0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) +
        ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * h (xA 0) ∧
      AntitoneOn η (Set.Ici 0) ∧
      (∀ s ∈ Set.Ici 0, 0 < η s) ∧
      (∀ s ∈ Set.Ici 0, τ s ∈ Set.Icc 0 s) ∧
      (∀ s ∈ Set.Ici 0, ‖θ - θHat s‖ ≤ η s) ∧
      (∀ s ∈ Set.Ici 0,
        IsFinalSDPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
          (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h α (xA s) (xR s))
          (cbfScalarG f h α β (xA s) (xR s)) (θHat s) (η (τ s)) (uR s) (lam s) (tEpi s)) ∧
      (∀ t ∈ Set.Ici 0, xA t ∈ safeSet h) := by
  intro h f
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ ↦ 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let θ : EuclideanSpace ℝ (Fin 2) := e₀
  let θHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (1 + (1 / 2 : ℝ) * Real.exp (-s)) • e₀
  let η : ℝ → ℝ := fun s ↦ Real.exp (-s)
  let τ : ℝ → ℝ := fun s ↦ s / 2
  let xA : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (3 + s) • e₀
  let xR : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (3 + s) • e₀
  let uR : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [e₀] at hcoord
  have h1_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i
    simp
  have hderiv_x : ∀ s : ℝ, HasDerivAt xA e₀ s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 3 + r) 1 s := (hasDerivAt_id s).const_add (3 : ℝ)
    simpa only [one_smul, xA] using hlin.smul_const e₀
  have htraj : IsCoupledTrajectoryOn G f θ uR (Set.Ici 0) xA xR := by
    refine isCoupledTrajectoryOn_of_hasDerivAt (fun s _ ↦ ?_) (fun s _ ↦ hderiv_x s)
    have hvel : humanVelocity G f θ (xA s) (xR s) = e₀ := by
      rw [humanVelocity_apply]
      dsimp only [G, f, θ, xA, xR]
      rw [h1_apply, sub_self, add_zero]
    rw [hvel]
    exact hderiv_x s
  have hW : ∀ y z, barrierW G h y z = (2 : ℝ) • y := fun y z ↦ by
    rw [barrierW_apply]
    dsimp only [G, h]
    rw [Matrix.transpose_one, gradient_planarDiskBarrier, h1_apply]
  have hC0 : ∀ y z, cbfMatC G h y z = 0 := fun y z ↦ by
    have hconst : (fun w ↦ barrierW G h y w) = fun _ ↦ (2 : ℝ) • y := funext fun w ↦ hW y w
    have hfd : fderiv ℝ (fun w ↦ barrierW G h y w) z = 0 := by
      rw [hconst]
      exact (hasFDerivAt_const _ z).fderiv
    rw [cbfMatC_apply, jacobianWR_apply, hfd, ContinuousLinearMap.toLinearMap_zero, map_zero,
      neg_zero]
  have hJA : ∀ y z, jacobianWA G h y z = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun y z ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have hfun : (fun w ↦ barrierW G h w z) = ⇑L := by
      ext w k
      rw [hW w z]
      rfl
    have hfd : fderiv ℝ (fun w ↦ barrierW G h w z) y = L := by
      rw [hfun]
      exact L.hasFDerivAt.fderiv
    ext i j
    rw [jacobianWA_apply, toEuclideanLin_symm_apply, hfd]
    fin_cases i <;> fin_cases j <;> simp [L]
  have hH : ∀ y z, cbfMatH G h y z = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun y z ↦ by
    rw [cbfMatH_apply, hJA y z]
    dsimp only [G]
    rw [Matrix.mul_one]
  have hF : ∀ y, cbfVecF G f h 2 y y = (6 : ℝ) • y := fun y ↦ by
    dsimp only [f, h]
    rw [cbfVecF_apply, sub_self, map_zero, zero_add, gradVA_planarDiskBarrier_repulsive, hW y y]
    dsimp only [G]
    rw [Matrix.transpose_one, h1_apply]
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hg : ∀ s, cbfScalarG f h 2 1 (xA s) (xR s) = (3 + s) ^ 2 - 1 := fun s ↦ by
    dsimp only [f, h, xA, xR]
    rw [cbfScalarG_apply, barrierV_apply, sub_self, inner_zero_right, inner_zero_left,
      planarDiskBarrier_apply, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have h0 : xA 0 ∈ safeSet h := by
    rw [mem_safeSet_iff]
    dsimp only [h, xA]
    rw [planarDiskBarrier_apply, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hd0 : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) +
      ((2 - Real.sqrt ((2 : ℝ) ^ 2 - 4 * 1)) / 2) * h (xA 0) := by
    have hsqrt : Real.sqrt ((2 : ℝ) ^ 2 - 4 * 1) = 0 := by norm_num
    rw [barrierFirstDeriv_apply, hW, barrierV_apply, hsqrt]
    dsimp only [f, h, θ, xA, xR]
    rw [sub_self, inner_zero_left, add_zero, planarDiskBarrier_apply, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs, inner_smul_left, inner_smul_left, he₀_inner]
    norm_num
  have hanti : AntitoneOn η (Set.Ici 0) := fun _ _ _ _ hab ↦
    Real.exp_le_exp.mpr (neg_le_neg hab)
  have hη_pos : ∀ s ∈ Set.Ici 0, 0 < η s := fun s _ ↦ Real.exp_pos (-s)
  have hτ : ∀ s ∈ Set.Ici 0, τ s ∈ Set.Icc 0 s := fun s hs ↦ by
    rw [Set.mem_Ici] at hs
    exact ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; linarith⟩
  have herr : ∀ s ∈ Set.Ici 0, ‖θ - θHat s‖ ≤ η s := fun s _ ↦ by
    have hdiff : θ - θHat s = (-(1 / 2 : ℝ) * Real.exp (-s)) • e₀ := by
      dsimp only [θ, θHat]
      ext k
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
    rw [abs_of_neg (by linarith)]
    dsimp only [η]
    linarith
  have hrob : ∀ s ∈ Set.Ici 0,
      IsRobustQPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
        (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h 2 (xA s) (xR s))
        (cbfScalarG f h 2 1 (xA s) (xR s)) (θHat s) (η (τ s)) (uR s) := fun s hs ↦ by
    rw [Set.mem_Ici] at hs
    rw [isRobustQPFeasible_iff]
    intro θTilde hθ
    rw [isNominalQPFeasible_iff]
    have hτ_nonneg : 0 ≤ τ s := by dsimp only [τ]; linarith
    have hητ_le_one : η (τ s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ_nonneg)
    have hcoord : |θTilde 0 - θHat s 0| ≤ ‖θTilde - θHat s‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (θTilde - θHat s) (0 : Fin 2)
    have hθHat0 : θHat s 0 = 1 + (1 / 2 : ℝ) * Real.exp (-s) := by simp [θHat, e₀]
    have hθ0_nonneg : 0 ≤ θTilde 0 := by
      have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
      have habs := (abs_le.mp (hcoord.trans (hθ.trans hητ_le_one))).1
      linarith
    have hD : cbfVecD f h (xA s) (xR s) = (2 : ℝ) • xA s :=
      cbfVecD_planarDiskBarrier_repulsive 1 (xA s) (xR s)
    have hF_s : cbfVecF G f h 2 (xA s) (xR s) = (6 : ℝ) • xA s := hF (xA s)
    rw [hC0, Matrix.transpose_zero, map_zero, LinearMap.zero_apply, zero_add, hD, hH, hF_s, hg]
    have hlhs : ⟪(2 : ℝ) • xA s, uR s⟫_ℝ = 2 * (3 + s) := by
      dsimp only [xA, uR]
      rw [inner_smul_left, inner_smul_left, he₀_inner]
      simp only [RCLike.conj_to_real, mul_one]
    have hquad : ⟪θTilde, ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin θTilde⟫_ℝ =
        2 * ‖θTilde‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, h1_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    have hlin : ⟪(6 : ℝ) • xA s, θTilde⟫_ℝ = 6 * (3 + s) * θTilde 0 := by
      dsimp only [xA]
      rw [inner_smul_left, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, he₀0, he₀1]
      ring
    rw [hlhs, hquad, hlin]
    nlinarith [sq_nonneg ‖θTilde‖, sq_nonneg s]
  have hEx : ∀ s : ℝ, ∃ p : ℝ × ℝ, s ∈ Set.Ici 0 →
      IsFinalSDPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
        (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h 2 (xA s) (xR s))
        (cbfScalarG f h 2 1 (xA s) (xR s)) (θHat s) (η (τ s)) (uR s) p.1 p.2 := fun s ↦ by
    by_cases hs : s ∈ Set.Ici 0
    · obtain ⟨l, t, hlt⟩ :=
        (isRobustQPFeasible_iff_exists_isFinalSDPFeasible _ _ _ _ _ (θHat s)
          (Real.exp_pos _).le (uR s)).mp (hrob s hs)
      exact ⟨(l, t), fun _ ↦ hlt⟩
    · exact ⟨(0, 0), fun hmem ↦ absurd hmem hs⟩
  let lam : ℝ → ℝ := fun s ↦ (Classical.choose (hEx s)).1
  let tEpi : ℝ → ℝ := fun s ↦ (Classical.choose (hEx s)).2
  have hsdp : ∀ s ∈ Set.Ici 0,
      IsFinalSDPFeasible (cbfMatC G h (xA s) (xR s)) (cbfVecD f h (xA s) (xR s))
        (cbfMatH G h (xA s) (xR s)) (cbfVecF G f h 2 (xA s) (xR s))
        (cbfScalarG f h 2 1 (xA s) (xR s)) (θHat s) (η (τ s)) (uR s) (lam s) (tEpi s) :=
    fun s hs ↦ Classical.choose_spec (hEx s) hs
  have hsafe_all : ∀ t ∈ Set.Ici 0, xA t ∈ safeSet h := fun t ht ↦
    mem_safeSet_of_closedLoop_aPrioriSDP_of_antitoneOn htraj (contDiff_planarDiskBarrier 1)
      contDiff_const (contDiff_fst.sub contDiff_snd) (by norm_num) h0 hd0 hanti hτ herr hsdp ht
  exact ⟨G, θ, θHat, η, τ, 2, 1, xA, xR, uR, lam, tEpi,
    contDiff_planarDiskBarrier 1, contDiff_const, contDiff_fst.sub contDiff_snd,
    he₀_ne, fun _ _ ↦ he₀_ne, by norm_num, by norm_num, by norm_num,
    htraj, h0, hd0, hanti, hη_pos, hτ, herr, hsdp, hsafe_all⟩

end PlanarCounterexampleAndWitness

end Papers.arxiv_2208_12252

end

end
