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

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Robust Control Barrier Function Quadratic Programs and Weak-Duality Semidefinite Programs

Formalization under standard Lean axioms of the optimization and duality theory for robust
relative-degree-two control barrier function synthesis under bounded `ℓ₂` parameter uncertainty.

Given nominal quadratic-in-parameter barrier constraint data `(C, d, H, f, g)` with parameter
dimension `p` and robot control dimension `m`, we formulate:
* the nominal minimum-norm quadratic program (`IsNominalQPFeasible`, `IsNominalQPOptimal`);
* the semi-infinite robust quadratic program over the uncertainty ball `‖θ̃ - θ̂‖ ≤ η`
  (`IsRobustQPFeasible`, `IsRobustQPOptimal`), its convexity, closedness, and unique solvability by
  Hilbert-space metric projection (`existsUnique_isRobustQPOptimal`);
* the unit-ball reparameterization `θ̃ = θ̂ + η • z` (`IsNormalizedQPFeasible`,
  `IsNormalizedQPOptimal`) using symmetrized curvature `symmPart H = (1 / 2) • (H + Hᵀ)` so that
  equivalence holds unconditionally for arbitrary matrices `H` while recovering the source
  normalized coefficients verbatim whenever `H.IsSymm`;
* the inner quadratically constrained quadratic program on the closed unit ball (`innerObjective`,
  `innerOptimalValue`), Weierstrass attainment (`exists_isLeast_innerObjective_closedBall`), the
  Lagrangian (`innerLagrangian`), the extended-real Lagrange dual (`innerLagrangeDual`), weak
  duality (`innerLagrangeDual_le_innerOptimalValue`), and the three-branch Moore–Penrose
  pseudoinverse closed form (`innerLagrangeDual_eq_piecewise`);
* the generalized Schur complement linear matrix inequality (`cbfLmiMatrix`), pre-final SDP
  (`IsPreFinalSDPFeasible`, `IsPreFinalSDPOptimal`), weak-duality robust safety soundness
  (`isRobustQPFeasible_of_isPreFinalSDPFeasible`), epigraph block LMI (`epigraphLmiMatrix`), and
  final SDP (`IsFinalSDPFeasible`, `IsFinalSDPOptimal`,
  `isFinalSDPOptimal_iff_isPreFinalSDPOptimal`).

## Main declarations

* `Papers.arxiv_2208_12252.symmPart`, `Papers.arxiv_2208_12252.isSymm_symmPart`,
  `Papers.arxiv_2208_12252.symmPart_of_isSymm`,
  `Papers.arxiv_2208_12252.inner_symmPart_toEuclideanLin_self`:
  symmetric part `(1 / 2) • (H + Hᵀ)` preserving `⟪x, H x⟫_ℝ`.
* `Papers.arxiv_2208_12252.IsNominalQPFeasible`, `Papers.arxiv_2208_12252.IsNominalQPOptimal`,
  `Papers.arxiv_2208_12252.IsRobustQPFeasible`, `Papers.arxiv_2208_12252.IsRobustQPOptimal`,
  `Papers.arxiv_2208_12252.IsNormalizedQPFeasible`,
  `Papers.arxiv_2208_12252.IsNormalizedQPOptimal`:
  feasibility and minimum-norm optimality for the nominal, robust, and normalized CBF-QPs.
* `Papers.arxiv_2208_12252.normMatC`, `Papers.arxiv_2208_12252.normVecD`,
  `Papers.arxiv_2208_12252.normMatH`, `Papers.arxiv_2208_12252.normVecF`,
  `Papers.arxiv_2208_12252.normScalarG`: normalized unit-ball coefficients `(C̃, d̃, H̃, f̃, g̃)`.
* `Papers.arxiv_2208_12252.isRobustQPFeasible_iff_isNormalizedQPFeasible`,
  `Papers.arxiv_2208_12252.isRobustQPOptimal_iff_isNormalizedQPOptimal`,
  `Papers.arxiv_2208_12252.convex_setOf_isRobustQPFeasible`,
  `Papers.arxiv_2208_12252.isClosed_setOf_isRobustQPFeasible`,
  `Papers.arxiv_2208_12252.existsUnique_isRobustQPOptimal`:
  equivalence under `0 ≤ η`, closed-convex geometry, and unique optimal control existence.
* `Papers.arxiv_2208_12252.innerObjective`,
  `Papers.arxiv_2208_12252.norm_le_one_iff_inner_self_le_one`,
  `Papers.arxiv_2208_12252.innerOptimalValue`,
  `Papers.arxiv_2208_12252.exists_isLeast_innerObjective_closedBall`,
  `Papers.arxiv_2208_12252.isNormalizedQPFeasible_iff_zero_le_innerOptimalValue`:
  inner QCQP objective, unit-ball reformulation, Weierstrass attainment, and worst-case margin.
* `Papers.arxiv_2208_12252.innerLagrangian`,
  `Papers.arxiv_2208_12252.innerLagrangian_eq_expanded`,
  `Papers.arxiv_2208_12252.innerLagrangeDual`,
  `Papers.arxiv_2208_12252.innerLagrangeDual_le_innerOptimalValue`,
  `Papers.arxiv_2208_12252.innerLagrangeDual_eq_bot_of_not_posSemidef`,
  `Papers.arxiv_2208_12252.innerLagrangeDual_eq_bot_of_not_mem_range`,
  `Papers.arxiv_2208_12252.innerLagrangeDual_eq_coe_of_posSemidef_of_mem_range`,
  `Papers.arxiv_2208_12252.innerLagrangeDual_eq_piecewise`,
  `Papers.arxiv_2208_12252.zero_le_innerLagrangeDual_iff`:
  Lagrangian, weak duality, and three-branch pseudoinverse dual evaluation in `EReal`.
* `Papers.arxiv_2208_12252.cbfLmiMatrix`,
  `Papers.arxiv_2208_12252.posSemidef_cbfLmiMatrix_iff_three_conditions`,
  `Papers.arxiv_2208_12252.posSemidef_cbfLmiMatrix_iff_zero_le_innerLagrangeDual`,
  `Papers.arxiv_2208_12252.IsPreFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.IsPreFinalSDPOptimal`,
  `Papers.arxiv_2208_12252.isNormalizedQPFeasible_of_isPreFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.isRobustQPFeasible_of_isPreFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.epigraphLmiMatrix`,
  `Papers.arxiv_2208_12252.posSemidef_epigraphLmiMatrix_iff`,
  `Papers.arxiv_2208_12252.IsFinalSDPFeasible`, `Papers.arxiv_2208_12252.IsFinalSDPOptimal`,
  `Papers.arxiv_2208_12252.isFinalSDPFeasible_iff`,
  `Papers.arxiv_2208_12252.isFinalSDPOptimal_iff_isPreFinalSDPOptimal`,
  `Papers.arxiv_2208_12252.convex_setOf_isPreFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.convex_setOf_isFinalSDPFeasible`,
  `Papers.arxiv_2208_12252.exists_active_planar_finalSDPOptimal_witness`:
  Albert Schur complement LMI, weak-duality soundness, epigraph SDP, SDP feasible-set convexity,
  and active planar witness.

## Source correspondence

* `main.tex`, Subsection 1.1 (eqs. (10)–(14), lines 156–198) and Subsubsection 1.2.1
  (eqs. (15)–(24), lines 200–307).

## Formalization Notes

* In eq. (8) (`main.tex`, line 148), `H = (∂w / ∂x_A) G(x_A, x_R)` is not symmetric in general,
  whereas `f̃ = η f + 2 η H θ̂` in eq. (14) (`main.tex`, line 195), `(H̃ + λ I)⁺` (eq. (21),
  line 258), and the block LMI (eq. (22), line 270) treat `H` as symmetric: expanding
  `(θ̂ + η z)ᵀ H (θ̂ + η z)` yields `η (H + Hᵀ) θ̂ · z` rather than `2 η H θ̂ · z`. Defining
  `normMatH` and `normVecF` via `symmPart H = (1 / 2) • (H + Hᵀ)` preserves exact equivalence
  with the robust QP (eq. (11), line 167) for arbitrary `H` while recovering lines 194–195
  verbatim whenever `H.IsSymm`.
* The equivalence theorems `isRobustQPFeasible_iff_isNormalizedQPFeasible`,
  `isRobustQPOptimal_iff_isNormalizedQPOptimal`, and `isRobustQPFeasible_of_isPreFinalSDPFeasible`
  explicitly assume `0 ≤ η`, matching the norm-bound interpretation in `main.tex` (lines 166, 173,
  178–179) so that the uncertainty ball `{θ̃ | ‖θ̃ - θ̂‖ ≤ η}` is nonempty.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12252

open Matrix Metric Set WithLp
open scoped InnerProductSpace MatrixOrder Topology

/-! ### Section 1: Symmetric part, nominal QP, robust QP, and normalized QP -/

private lemma inner_transpose_toEuclideanLin {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪Mᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_one_apply {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin z = z := by
  ext i; simp

private lemma isSymmetric_toEuclideanLin_of_isSymm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) : M.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hM)

private lemma inner_toEuclideanLin_comm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← isSymmetric_toEuclideanLin_of_isSymm hM x y, real_inner_comm]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, star_trivial, mul_comm]

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (u : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ⟪u, M.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  exact hM.dotProduct_mulVec_nonneg u.ofLp

/-- Symmetric part `(1 / 2) • (H + Hᵀ)` of a real `p × p` matrix `H`. -/
def symmPart {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (H + Hᵀ)

/-- Definitional expansion of `symmPart`. -/
theorem symmPart_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) :
    symmPart H = (1 / 2 : ℝ) • (H + Hᵀ) := by rfl

/-- Entrywise formula for `symmPart`. -/
@[simp, grind =]
theorem symmPart_apply {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    symmPart H i j = (1 / 2 : ℝ) * (H i j + H j i) := by
  simp [symmPart, mul_add]

/-- The symmetric part of every square matrix is symmetric. -/
theorem isSymm_symmPart {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) : (symmPart H).IsSymm := by
  ext i j; simp [add_comm]

/-- A symmetric matrix equals its own symmetric part. -/
theorem symmPart_of_isSymm {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm) :
    symmPart H = H := by
  rw [symmPart_def, hH.eq, ← two_smul ℝ H, smul_smul]; norm_num

/-- Replacing `H` by `symmPart H` preserves the associated quadratic form everywhere. -/
@[simp, grind =]
theorem inner_symmPart_toEuclideanLin_self {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ⟪x, (symmPart H).toEuclideanLin x⟫_ℝ = ⟪x, H.toEuclideanLin x⟫_ℝ := by
  rw [symmPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, real_inner_comm (Hᵀ.toEuclideanLin x) x,
    inner_transpose_toEuclideanLin]
  ring

/-- Normalized control coupling matrix `C̃ = η • C`. -/
def normMatC {p m : ℕ} (η : ℝ) (C : Matrix (Fin p) (Fin m) ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  η • C

/-- Definitional expansion of `normMatC`. -/
theorem normMatC_def {p m : ℕ} (η : ℝ) (C : Matrix (Fin p) (Fin m) ℝ) :
    normMatC η C = η • C := by rfl

/-- Entrywise formula for `normMatC`. -/
@[simp, grind =]
theorem normMatC_apply {p m : ℕ} (η : ℝ) (C : Matrix (Fin p) (Fin m) ℝ)
    (i : Fin p) (j : Fin m) :
    normMatC η C i j = η * C i j := by simp [normMatC]

/-- Normalized nominal control vector `d̃ = Cᵀ θ̂ + d`. -/
def normVecD {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (θHat : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin m) :=
  Cᵀ.toEuclideanLin θHat + d

/-- Definitional expansion of `normVecD`. -/
theorem normVecD_def {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (θHat : EuclideanSpace ℝ (Fin p)) :
    normVecD C d θHat = Cᵀ.toEuclideanLin θHat + d := by rfl

/-- Coordinatewise formula for `normVecD`. -/
@[simp, grind =]
theorem normVecD_apply {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (θHat : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    normVecD C d θHat j = (Cᵀ.toEuclideanLin θHat) j + d j := by rfl

/-- Normalized symmetrized quadratic curvature matrix `H̃ = η² • symmPart H`. -/
def normMatH {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (η ^ 2) • symmPart H

/-- Definitional expansion of `normMatH`. -/
theorem normMatH_def {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    normMatH η H = (η ^ 2) • symmPart H := by rfl

/-- Entrywise formula for `normMatH`. -/
@[simp, grind =]
theorem normMatH_apply {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    normMatH η H i j = η ^ 2 * ((1 / 2 : ℝ) * (H i j + H j i)) := by simp [normMatH]

/-- `normMatH η H` is always symmetric, regardless of whether `H` is symmetric. -/
theorem isSymm_normMatH {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    (normMatH η H).IsSymm := (isSymm_symmPart H).smul (η ^ 2)

/-- When `H` is symmetric, `normMatH η H` reduces to `(η ^ 2) • H`. -/
theorem normMatH_of_isSymm {p : ℕ} (η : ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm) :
    normMatH η H = (η ^ 2) • H := by rw [normMatH_def, symmPart_of_isSymm hH]

/-- Normalized linear parameter vector `f̃ = η • f + (2 * η) • (symmPart H) θ̂`. -/
def normVecF {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (f θHat : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  η • f + (2 * η) • (symmPart H).toEuclideanLin θHat

/-- Definitional expansion of `normVecF`. -/
theorem normVecF_def {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (f θHat : EuclideanSpace ℝ (Fin p)) :
    normVecF η H f θHat = η • f + (2 * η) • (symmPart H).toEuclideanLin θHat := by rfl

/-- Coordinatewise formula for `normVecF`. -/
@[simp, grind =]
theorem normVecF_apply {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (f θHat : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    normVecF η H f θHat i = η * f i + 2 * η * ((symmPart H).toEuclideanLin θHat) i := by rfl

/-- Expansion of `normVecF` in terms of `H` and `Hᵀ` without requiring `H.IsSymm`. -/
theorem normVecF_eq_add_transpose {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (f θHat : EuclideanSpace ℝ (Fin p)) :
    normVecF η H f θHat = η • f + η • (H.toEuclideanLin θHat + Hᵀ.toEuclideanLin θHat) := by
  rw [normVecF_def, symmPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    smul_smul]
  congr 2; ring

/-- When `H` is symmetric, `normVecF η H f θHat` reduces to `η • f + (2 * η) • H θ̂`. -/
theorem normVecF_of_isSymm {p : ℕ} (η : ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    (f θHat : EuclideanSpace ℝ (Fin p)) :
    normVecF η H f θHat = η • f + (2 * η) • H.toEuclideanLin θHat := by
  rw [normVecF_def, symmPart_of_isSymm hH]

/-- Normalized scalar offset `g̃ = ⟪θ̂, H θ̂⟫_ℝ + ⟪f, θ̂⟫_ℝ + g`. -/
def normScalarG {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p))
    (g : ℝ) (θHat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪θHat, H.toEuclideanLin θHat⟫_ℝ + ⟪f, θHat⟫_ℝ + g

/-- Definitional expansion of `normScalarG`. -/
@[grind =]
theorem normScalarG_def {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p))
    (g : ℝ) (θHat : EuclideanSpace ℝ (Fin p)) :
    normScalarG H f g θHat = ⟪θHat, H.toEuclideanLin θHat⟫_ℝ + ⟪f, θHat⟫_ℝ + g := by rfl

section QPDefs

variable {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
  (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)

/-- Feasibility of control `uR` for the nominal CBF-QP at parameter `θ`. -/
def IsNominalQPFeasible (θ : EuclideanSpace ℝ (Fin p)) (uR : EuclideanSpace ℝ (Fin m)) : Prop :=
  ⟪Cᵀ.toEuclideanLin θ + d, uR⟫_ℝ ≤ ⟪θ, H.toEuclideanLin θ⟫_ℝ + ⟪f, θ⟫_ℝ + g

/-- Definitional expansion of `IsNominalQPFeasible`. -/
theorem isNominalQPFeasible_def (θ : EuclideanSpace ℝ (Fin p)) (uR : EuclideanSpace ℝ (Fin m)) :
    IsNominalQPFeasible C d H f g θ uR =
      (⟪Cᵀ.toEuclideanLin θ + d, uR⟫_ℝ ≤ ⟪θ, H.toEuclideanLin θ⟫_ℝ + ⟪f, θ⟫_ℝ + g) := by rfl

/-- Minimum-norm optimality of `uStar` for the nominal CBF-QP at parameter `θ`. -/
def IsNominalQPOptimal (θ : EuclideanSpace ℝ (Fin p)) (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsNominalQPFeasible C d H f g θ uStar ∧
    ∀ uR, IsNominalQPFeasible C d H f g θ uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2

/-- Definitional expansion of `IsNominalQPOptimal`. -/
theorem isNominalQPOptimal_def (θ : EuclideanSpace ℝ (Fin p))
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsNominalQPOptimal C d H f g θ uStar =
      (IsNominalQPFeasible C d H f g θ uStar ∧
        ∀ uR, IsNominalQPFeasible C d H f g θ uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2) := by rfl

/-- Feasibility of `uR` for the robust CBF-QP over `{θTilde | ‖θTilde - θHat‖ ≤ η}`. -/
def IsRobustQPFeasible (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ θTilde : EuclideanSpace ℝ (Fin p),
    ‖θTilde - θHat‖ ≤ η → IsNominalQPFeasible C d H f g θTilde uR

/-- Definitional expansion of `IsRobustQPFeasible`. -/
theorem isRobustQPFeasible_def (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPFeasible C d H f g θHat η uR =
      (∀ θTilde : EuclideanSpace ℝ (Fin p),
        ‖θTilde - θHat‖ ≤ η → IsNominalQPFeasible C d H f g θTilde uR) := by rfl

/-- Minimum-norm optimality of `uStar` for the robust CBF-QP. -/
def IsRobustQPOptimal (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsRobustQPFeasible C d H f g θHat η uStar ∧
    ∀ uR, IsRobustQPFeasible C d H f g θHat η uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2

/-- Definitional expansion of `IsRobustQPOptimal`. -/
theorem isRobustQPOptimal_def (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPOptimal C d H f g θHat η uStar =
      (IsRobustQPFeasible C d H f g θHat η uStar ∧
        ∀ uR, IsRobustQPFeasible C d H f g θHat η uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2) := by rfl

/-- Feasibility of `uR` for the normalized unit-ball semi-infinite CBF-QP. -/
def IsNormalizedQPFeasible (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin p), ‖z‖ ≤ 1 →
    ⟪(normMatC η C)ᵀ.toEuclideanLin z + normVecD C d θHat, uR⟫_ℝ ≤
      ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ + ⟪normVecF η H f θHat, z⟫_ℝ +
        normScalarG H f g θHat

/-- Definitional expansion of `IsNormalizedQPFeasible`. -/
theorem isNormalizedQPFeasible_def (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uR : EuclideanSpace ℝ (Fin m)) :
    IsNormalizedQPFeasible C d H f g θHat η uR =
      (∀ z : EuclideanSpace ℝ (Fin p), ‖z‖ ≤ 1 →
        ⟪(normMatC η C)ᵀ.toEuclideanLin z + normVecD C d θHat, uR⟫_ℝ ≤
          ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ + ⟪normVecF η H f θHat, z⟫_ℝ +
            normScalarG H f g θHat) := by rfl

/-- Minimum-norm optimality of `uStar` for the normalized unit-ball CBF-QP. -/
def IsNormalizedQPOptimal (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsNormalizedQPFeasible C d H f g θHat η uStar ∧
    ∀ uR, IsNormalizedQPFeasible C d H f g θHat η uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2

/-- Definitional expansion of `IsNormalizedQPOptimal`. -/
theorem isNormalizedQPOptimal_def (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsNormalizedQPOptimal C d H f g θHat η uStar =
      (IsNormalizedQPFeasible C d H f g θHat η uStar ∧
        ∀ uR, IsNormalizedQPFeasible C d H f g θHat η uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2) := by rfl

end QPDefs

section QPIffs

variable {p m : ℕ} {C : Matrix (Fin p) (Fin m) ℝ} {d : EuclideanSpace ℝ (Fin m)}
  {H : Matrix (Fin p) (Fin p) ℝ} {f : EuclideanSpace ℝ (Fin p)} {g : ℝ}

/-- Characterization of `IsNominalQPFeasible`. -/
@[simp, grind =]
theorem isNominalQPFeasible_iff {θ : EuclideanSpace ℝ (Fin p)} {uR : EuclideanSpace ℝ (Fin m)} :
    IsNominalQPFeasible C d H f g θ uR ↔
      ⟪Cᵀ.toEuclideanLin θ + d, uR⟫_ℝ ≤ ⟪θ, H.toEuclideanLin θ⟫_ℝ + ⟪f, θ⟫_ℝ + g := by rfl

/-- Characterization of `IsNominalQPOptimal`. -/
@[simp, grind =]
theorem isNominalQPOptimal_iff {θ : EuclideanSpace ℝ (Fin p)} {uStar : EuclideanSpace ℝ (Fin m)} :
    IsNominalQPOptimal C d H f g θ uStar ↔
      IsNominalQPFeasible C d H f g θ uStar ∧
        ∀ uR, IsNominalQPFeasible C d H f g θ uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2 := by rfl

/-- Characterization of `IsRobustQPFeasible`. -/
@[simp, grind =]
theorem isRobustQPFeasible_iff {θHat : EuclideanSpace ℝ (Fin p)} {η : ℝ}
    {uR : EuclideanSpace ℝ (Fin m)} :
    IsRobustQPFeasible C d H f g θHat η uR ↔
      ∀ θTilde : EuclideanSpace ℝ (Fin p),
        ‖θTilde - θHat‖ ≤ η → IsNominalQPFeasible C d H f g θTilde uR := by rfl

/-- Characterization of `IsRobustQPOptimal`. -/
@[simp, grind =]
theorem isRobustQPOptimal_iff {θHat : EuclideanSpace ℝ (Fin p)} {η : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsRobustQPOptimal C d H f g θHat η uStar ↔
      IsRobustQPFeasible C d H f g θHat η uStar ∧
        ∀ uR, IsRobustQPFeasible C d H f g θHat η uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2 := by rfl

/-- Characterization of `IsNormalizedQPFeasible`. -/
@[simp, grind =]
theorem isNormalizedQPFeasible_iff {θHat : EuclideanSpace ℝ (Fin p)} {η : ℝ}
    {uR : EuclideanSpace ℝ (Fin m)} :
    IsNormalizedQPFeasible C d H f g θHat η uR ↔
      ∀ z : EuclideanSpace ℝ (Fin p), ‖z‖ ≤ 1 →
        ⟪(normMatC η C)ᵀ.toEuclideanLin z + normVecD C d θHat, uR⟫_ℝ ≤
          ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ + ⟪normVecF η H f θHat, z⟫_ℝ +
            normScalarG H f g θHat := by rfl

/-- Characterization of `IsNormalizedQPOptimal`. -/
@[simp, grind =]
theorem isNormalizedQPOptimal_iff {θHat : EuclideanSpace ℝ (Fin p)} {η : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsNormalizedQPOptimal C d H f g θHat η uStar ↔
      IsNormalizedQPFeasible C d H f g θHat η uStar ∧
        ∀ uR, IsNormalizedQPFeasible C d H f g θHat η uR → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2 := by rfl

end QPIffs

section QPTheory

variable {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
  (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
  (θHat : EuclideanSpace ℝ (Fin p))

private lemma isNominalQPFeasible_add_smul_iff (η : ℝ) (uR : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin p)) :
    IsNominalQPFeasible C d H f g (θHat + η • z) uR ↔
      ⟪(normMatC η C)ᵀ.toEuclideanLin z + normVecD C d θHat, uR⟫_ℝ ≤
        ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ + ⟪normVecF η H f θHat, z⟫_ℝ +
          normScalarG H f g θHat := by
  have hlhs : Cᵀ.toEuclideanLin (θHat + η • z) + d =
      (normMatC η C)ᵀ.toEuclideanLin z + normVecD C d θHat := by
    rw [normMatC_def, normVecD_def, Matrix.transpose_smul, map_add, map_smul, map_smul,
      LinearMap.smul_apply]
    abel
  have hrhs : ⟪θHat + η • z, H.toEuclideanLin (θHat + η • z)⟫_ℝ + ⟪f, θHat + η • z⟫_ℝ + g =
      ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ + ⟪normVecF η H f θHat, z⟫_ℝ +
        normScalarG H f g θHat := by
    rw [← inner_symmPart_toEuclideanLin_self H (θHat + η • z), map_add, map_smul,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_toEuclideanLin_comm (isSymm_symmPart H) θHat z,
      real_inner_comm ((symmPart H).toEuclideanLin θHat) z,
      inner_symmPart_toEuclideanLin_self H θHat,
      normMatH_def, map_smul, LinearMap.smul_apply, inner_smul_right,
      normVecF_def, inner_add_left, inner_smul_left, inner_smul_left,
      inner_add_right, inner_smul_right, normScalarG_def]
    simp only [conj_trivial]
    ring
  rw [isNominalQPFeasible_iff, hlhs, hrhs]

/-- For `0 ≤ η` and arbitrary (not necessarily symmetric) `H`, robust CBF-QP feasibility over
`‖θTilde - θHat‖ ≤ η` is equivalent to normalized CBF-QP feasibility over `‖z‖ ≤ 1`. -/
theorem isRobustQPFeasible_iff_isNormalizedQPFeasible {η : ℝ} (hη : 0 ≤ η)
    (uR : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPFeasible C d H f g θHat η uR ↔
      IsNormalizedQPFeasible C d H f g θHat η uR := by
  refine ⟨fun hrob z hz ↦ ?_, fun hnorm θTilde hθ ↦ ?_⟩
  · rw [← isNominalQPFeasible_add_smul_iff]
    apply hrob
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_of_le_one_right hη hz
  · rcases eq_or_lt_of_le hη with rfl | hη_pos
    · have hsub : θTilde = θHat := sub_eq_zero.mp (norm_le_zero_iff.mp hθ)
      subst hsub
      have h0 := hnorm 0 (by simp)
      rwa [← isNominalQPFeasible_add_smul_iff, zero_smul, add_zero] at h0
    · let z : EuclideanSpace ℝ (Fin p) := η⁻¹ • (θTilde - θHat)
      have hz : ‖z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
        exact (inv_mul_le_iff₀ hη_pos).mpr (by linarith)
      have hrec : θHat + η • z = θTilde := by
        simp only [z, smul_smul, mul_inv_cancel₀ hη_pos.ne', one_smul, add_sub_cancel]
      rw [← hrec, isNominalQPFeasible_add_smul_iff]
      exact hnorm z hz

/-- For `0 ≤ η` and arbitrary `H`, minimum-norm optimality for the robust CBF-QP is equivalent to
minimum-norm optimality for the normalized CBF-QP. -/
theorem isRobustQPOptimal_iff_isNormalizedQPOptimal {η : ℝ} (hη : 0 ≤ η)
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsRobustQPOptimal C d H f g θHat η uStar ↔
      IsNormalizedQPOptimal C d H f g θHat η uStar := by
  simp only [isRobustQPOptimal_iff, isNormalizedQPOptimal_iff,
    ← isRobustQPFeasible_iff_isNormalizedQPFeasible C d H f g θHat hη]

/-- The robust CBF-QP feasible control set is convex in `EuclideanSpace ℝ (Fin m)` for every
parameter matrix `H`, as an intersection of closed half-spaces. -/
theorem convex_setOf_isRobustQPFeasible (η : ℝ) :
    Convex ℝ {uR : EuclideanSpace ℝ (Fin m) | IsRobustQPFeasible C d H f g θHat η uR} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab θTilde hθ
  have h1 := (isNominalQPFeasible_iff.mp (hu₁ θTilde hθ))
  have h2 := (isNominalQPFeasible_iff.mp (hu₂ θTilde hθ))
  rw [isNominalQPFeasible_iff, inner_add_right, inner_smul_right, inner_smul_right]
  calc a * ⟪Cᵀ.toEuclideanLin θTilde + d, u₁⟫_ℝ + b * ⟪Cᵀ.toEuclideanLin θTilde + d, u₂⟫_ℝ
      ≤ a * (⟪θTilde, H.toEuclideanLin θTilde⟫_ℝ + ⟪f, θTilde⟫_ℝ + g) +
          b * (⟪θTilde, H.toEuclideanLin θTilde⟫_ℝ + ⟪f, θTilde⟫_ℝ + g) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * (⟪θTilde, H.toEuclideanLin θTilde⟫_ℝ + ⟪f, θTilde⟫_ℝ + g) := by ring
    _ = ⟪θTilde, H.toEuclideanLin θTilde⟫_ℝ + ⟪f, θTilde⟫_ℝ + g := by rw [hab, one_mul]

/-- The robust CBF-QP feasible control set is norm-closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_setOf_isRobustQPFeasible (η : ℝ) :
    IsClosed {uR : EuclideanSpace ℝ (Fin m) | IsRobustQPFeasible C d H f g θHat η uR} := by
  have heq : {uR : EuclideanSpace ℝ (Fin m) | IsRobustQPFeasible C d H f g θHat η uR} =
      ⋂ (θTilde : EuclideanSpace ℝ (Fin p)) (_ : ‖θTilde - θHat‖ ≤ η),
        {uR | ⟪Cᵀ.toEuclideanLin θTilde + d, uR⟫_ℝ ≤
          ⟪θTilde, H.toEuclideanLin θTilde⟫_ℝ + ⟪f, θTilde⟫_ℝ + g} := by
    ext uR; simp
  rw [heq]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Whenever the robust CBF-QP is feasible, it admits a unique minimum-norm optimal control `uStar`
by Hilbert-space metric projection of `0` onto the nonempty closed convex feasible set. -/
theorem existsUnique_isRobustQPOptimal (η : ℝ)
    (hfeas : ∃ uR, IsRobustQPFeasible C d H f g θHat η uR) :
    ∃! uStar, IsRobustQPOptimal C d H f g θHat η uStar := by
  set K : Set (EuclideanSpace ℝ (Fin m)) :=
    {uR | IsRobustQPFeasible C d H f g θHat η uR}
  have hne : K.Nonempty := hfeas
  have hconv : Convex ℝ K := convex_setOf_isRobustQPFeasible C d H f g θHat η
  have hcomp : IsComplete K :=
    (isClosed_setOf_isRobustQPFeasible C d H f g θHat η).isComplete
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcomp hconv 0
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hconv huStar_mem).mp huStar_min
  have hstrong (w : EuclideanSpace ℝ (Fin m)) (hw : w ∈ K) :
      ‖uStar‖ ^ 2 + ‖w - uStar‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hinner := hvar w hw
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hinner
    have hns := norm_sub_sq_real w uStar
    rw [real_inner_comm uStar w] at hns
    linarith
  have hopt_uStar : IsRobustQPOptimal C d H f g θHat η uStar :=
    isRobustQPOptimal_iff.mpr ⟨huStar_mem, fun uR huR ↦ by
      linarith [hstrong uR huR, sq_nonneg ‖uR - uStar‖]⟩
  refine ⟨uStar, hopt_uStar, fun u' hu'_opt ↦ ?_⟩
  obtain ⟨hu'_mem, hu'_min⟩ := isRobustQPOptimal_iff.mp hu'_opt
  have hle1 := hu'_min uStar huStar_mem
  have hle2 := hstrong u' hu'_mem
  have hdiff0 : ‖u' - uStar‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))

/-- Whenever the nominal CBF-QP is feasible, it admits a unique minimum-norm optimal control. -/
theorem existsUnique_isNominalQPOptimal
    (hfeas : ∃ uR, IsNominalQPFeasible C d H f g θHat uR) :
    ∃! uStar, IsNominalQPOptimal C d H f g θHat uStar := by
  have hiff_feas (uR : EuclideanSpace ℝ (Fin m)) :
      IsRobustQPFeasible C d H f g θHat 0 uR ↔ IsNominalQPFeasible C d H f g θHat uR := by
    rw [isRobustQPFeasible_iff]
    refine ⟨fun h ↦ h θHat (by simp), fun h θTilde hθ ↦ ?_⟩
    rw [sub_eq_zero.mp (norm_le_zero_iff.mp hθ)]
    exact h
  have hiff_opt (uStar : EuclideanSpace ℝ (Fin m)) :
      IsRobustQPOptimal C d H f g θHat 0 uStar ↔ IsNominalQPOptimal C d H f g θHat uStar := by
    simp only [isRobustQPOptimal_iff, isNominalQPOptimal_iff, hiff_feas]
  simpa only [hiff_opt] using existsUnique_isRobustQPOptimal C d H f g θHat 0
    (let ⟨uR, huR⟩ := hfeas; ⟨uR, (hiff_feas uR).mpr huR⟩)

end QPTheory

/-! ### Section 2: Inner QCQP, Weierstrass attainment, Lagrangian, and `EReal` Lagrange dual -/

/-- Equivalence of the Euclidean norm bound `‖z‖ ≤ 1` and the quadratic constraint `⟪z, z⟫_ℝ ≤ 1`
converting the inner norm-constrained problem into a QCQP. -/
theorem norm_le_one_iff_inner_self_le_one {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) :
    ‖z‖ ≤ 1 ↔ ⟪z, z⟫_ℝ ≤ 1 := by
  rw [real_inner_self_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg z)]

private lemma iInf_ereal_coe_eq_bot_of_forall_exists_lt {α : Type*} [Nonempty α] {q : α → ℝ}
    (hunb : ∀ M : ℝ, ∃ z : α, q z < M) :
    (⨅ z : α, (q z : EReal)) = ⊥ := by
  generalize hx : (⨅ z : α, (q z : EReal)) = x
  induction x using EReal.rec with
  | bot => rfl
  | coe M =>
    obtain ⟨z, hz⟩ := hunb M
    have hle : (M : EReal) ≤ (q z : EReal) := hx ▸ iInf_le _ z
    exact absurd (EReal.coe_le_coe_iff.mp hle) (not_le.mpr hz)
  | top =>
    obtain ⟨z₀⟩ := ‹Nonempty α›
    have hle : (⊤ : EReal) ≤ (q z₀ : EReal) := hx ▸ iInf_le _ z₀
    exact absurd (top_le_iff.mp hle) (EReal.coe_ne_top _)

private lemma isSymm_normMatH_add_smul_one {p : ℕ} (η : ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (lam : ℝ) : (normMatH η H + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).IsSymm :=
  (isSymm_normMatH η H).add (Matrix.isSymm_one.smul lam)

section InnerDual

variable {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
  (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
  (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) (uR : EuclideanSpace ℝ (Fin m))

/-- Inner quadratic objective `f₀(z) = ⟪z, H̃ z⟫_ℝ + ⟪f̃ - C̃ uR, z⟫_ℝ + (g̃ - ⟪d̃, uR⟫_ℝ)`
measuring the safety margin at normalized perturbation `z` for fixed control `uR`. -/
def innerObjective (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ +
    ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR, z⟫_ℝ +
    (normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ)

/-- Definitional expansion of `innerObjective`. -/
theorem innerObjective_def :
    innerObjective C d H f g θHat η uR = fun z ↦
      ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ +
        ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR, z⟫_ℝ +
        (normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ) := by rfl

/-- Evaluation formula for `innerObjective`. -/
@[simp, grind =]
theorem innerObjective_apply (z : EuclideanSpace ℝ (Fin p)) :
    innerObjective C d H f g θHat η uR z =
      ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ +
        ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR, z⟫_ℝ +
        (normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ) := by rfl

/-- `innerObjective C d H f g θHat η uR` is continuous on `EuclideanSpace ℝ (Fin p)`. -/
theorem continuous_innerObjective :
    Continuous (innerObjective C d H f g θHat η uR) := by
  rw [innerObjective_def]
  have hlin : Continuous fun z : EuclideanSpace ℝ (Fin p) ↦ (normMatH η H).toEuclideanLin z :=
    (toEuclideanCLM (𝕜 := ℝ) (normMatH η H)).continuous.congr fun z ↦ by
      simp [toEuclideanCLM_apply]
  exact ((continuous_id.inner hlin).add (continuous_const.inner continuous_id)).add
    continuous_const

/-- Pointwise equivalence between the normalized CBF inequality at perturbation `z` and
nonnegativity of `innerObjective`. -/
theorem zero_le_innerObjective_iff (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ innerObjective C d H f g θHat η uR z ↔
      ⟪(normMatC η C)ᵀ.toEuclideanLin z + normVecD C d θHat, uR⟫_ℝ ≤
        ⟪z, (normMatH η H).toEuclideanLin z⟫_ℝ + ⟪normVecF η H f θHat, z⟫_ℝ +
          normScalarG H f g θHat := by
  rw [innerObjective_apply, inner_sub_left, inner_add_left,
    inner_transpose_toEuclideanLin (normMatC η C) z uR,
    real_inner_comm ((normMatC η C).toEuclideanLin uR) z]
  constructor <;> intro h <;> linarith

/-- Optimal value `inf_{‖z‖ ≤ 1} f₀(z)` of the inner QCQP on the closed unit ball. -/
def innerOptimalValue : ℝ :=
  sInf (innerObjective C d H f g θHat η uR '' Metric.closedBall 0 1)

/-- Definitional expansion of `innerOptimalValue`. -/
@[grind =]
theorem innerOptimalValue_def :
    innerOptimalValue C d H f g θHat η uR =
      sInf (innerObjective C d H f g θHat η uR '' Metric.closedBall 0 1) := by rfl

/-- The image of `Metric.closedBall 0 1` under `innerObjective` is nonempty. -/
theorem nonempty_image_closedBall_innerObjective :
    (innerObjective C d H f g θHat η uR '' Metric.closedBall 0 1).Nonempty :=
  (Metric.nonempty_closedBall.mpr zero_le_one).image _

/-- The image of `Metric.closedBall 0 1` under `innerObjective` is bounded below by compactness and
continuity, guarding `sInf` against junk values. -/
theorem bddBelow_image_closedBall_innerObjective :
    BddBelow (innerObjective C d H f g θHat η uR '' Metric.closedBall 0 1) :=
  ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) 1).image
    (continuous_innerObjective C d H f g θHat η uR)).bddBelow

/-- Weierstrass attainment for the inner QCQP: `innerObjective` attains its global minimum on the
compact closed unit ball `Metric.closedBall 0 1`, and that minimum equals `innerOptimalValue`. -/
theorem exists_isLeast_innerObjective_closedBall :
    ∃ zStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) 1,
      IsLeast (innerObjective C d H f g θHat η uR '' Metric.closedBall 0 1)
        (innerObjective C d H f g θHat η uR zStar) ∧
      innerObjective C d H f g θHat η uR zStar =
        innerOptimalValue C d H f g θHat η uR := by
  have hcomp : IsCompact (innerObjective C d H f g θHat η uR '' Metric.closedBall 0 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) 1).image
      (continuous_innerObjective C d H f g θHat η uR)
  obtain ⟨y, hy⟩ := hcomp.exists_isLeast
    (nonempty_image_closedBall_innerObjective C d H f g θHat η uR)
  obtain ⟨zStar, hzStar_mem, rfl⟩ := hy.1
  rw [innerOptimalValue_def]
  exact ⟨zStar, hzStar_mem, hy, hy.csInf_eq.symm⟩

/-- Normalized CBF-QP feasibility is equivalent to `0 ≤ innerOptimalValue`. -/
theorem isNormalizedQPFeasible_iff_zero_le_innerOptimalValue :
    IsNormalizedQPFeasible C d H f g θHat η uR ↔
      0 ≤ innerOptimalValue C d H f g θHat η uR := by
  rw [innerOptimalValue_def,
    le_csInf_iff (bddBelow_image_closedBall_innerObjective C d H f g θHat η uR)
      (nonempty_image_closedBall_innerObjective C d H f g θHat η uR)]
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, zero_le_innerObjective_iff, isNormalizedQPFeasible_iff]

/-- Lagrangian `𝓛(z, λ) = f₀(z) + λ * (⟪z, z⟫_ℝ - 1)` of the inner QCQP. -/
def innerLagrangian (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ) : ℝ :=
  innerObjective C d H f g θHat η uR z + lam * (⟪z, z⟫_ℝ - 1)

/-- Definitional expansion of `innerLagrangian`. -/
theorem innerLagrangian_def :
    innerLagrangian C d H f g θHat η uR =
      fun z lam ↦ innerObjective C d H f g θHat η uR z + lam * (⟪z, z⟫_ℝ - 1) := by rfl

/-- Evaluation formula for `innerLagrangian`. -/
@[simp, grind =]
theorem innerLagrangian_apply (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    innerLagrangian C d H f g θHat η uR z lam =
      innerObjective C d H f g θHat η uR z + lam * (⟪z, z⟫_ℝ - 1) := by rfl

/-- Collected quadratic expansion of `innerLagrangian` with matrix `normMatH η H + lam • 1`. -/
theorem innerLagrangian_eq_expanded (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    innerLagrangian C d H f g θHat η uR z lam =
      ⟪z, (normMatH η H + lam • 1).toEuclideanLin z⟫_ℝ +
        ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR, z⟫_ℝ +
        (normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam) := by
  rw [innerLagrangian_apply, innerObjective_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, inner_add_right, inner_smul_right]
  ring

/-- Extended-real Lagrange dual function `g(λ) = ⨅ z : ℝ^p, (𝓛(z, λ) : EReal)` of the inner QCQP. -/
def innerLagrangeDual (lam : ℝ) : EReal :=
  ⨅ z : EuclideanSpace ℝ (Fin p), (innerLagrangian C d H f g θHat η uR z lam : EReal)

/-- Definitional expansion of `innerLagrangeDual`. -/
theorem innerLagrangeDual_def :
    innerLagrangeDual C d H f g θHat η uR = fun lam ↦
      ⨅ z : EuclideanSpace ℝ (Fin p), (innerLagrangian C d H f g θHat η uR z lam : EReal) := by rfl

/-- Evaluation formula for `innerLagrangeDual`. -/
@[simp, grind =]
theorem innerLagrangeDual_apply (lam : ℝ) :
    innerLagrangeDual C d H f g θHat η uR lam =
      ⨅ z : EuclideanSpace ℝ (Fin p), (innerLagrangian C d H f g θHat η uR z lam : EReal) := by rfl

/-- Weak duality for the inner QCQP: for every `0 ≤ lam`, `innerLagrangeDual` is bounded above by
`(innerOptimalValue : EReal)`. -/
theorem innerLagrangeDual_le_innerOptimalValue {lam : ℝ} (hlam : 0 ≤ lam) :
    innerLagrangeDual C d H f g θHat η uR lam ≤
      (innerOptimalValue C d H f g θHat η uR : EReal) := by
  rw [innerLagrangeDual_apply]
  obtain ⟨zStar, hz_mem, _, hz_opt⟩ :=
    exists_isLeast_innerObjective_closedBall C d H f g θHat η uR
  have hz_inner : ⟪zStar, zStar⟫_ℝ ≤ 1 :=
    (norm_le_one_iff_inner_self_le_one zStar).mp (mem_closedBall_zero_iff.mp hz_mem)
  have hle : innerLagrangian C d H f g θHat η uR zStar lam ≤
      innerOptimalValue C d H f g θHat η uR := by
    rw [innerLagrangian_apply, hz_opt]
    linarith [mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hz_inner)]
  exact (iInf_le _ zStar).trans (EReal.coe_le_coe_iff.mpr hle)

/-- First branch of the Lagrange dual closed form: if `normMatH η H + lam • 1` is not positive
semidefinite, then `innerLagrangeDual` equals `⊥` (`-∞`). -/
theorem innerLagrangeDual_eq_bot_of_not_posSemidef {lam : ℝ}
    (hnot : ¬ (normMatH η H + lam • 1).PosSemidef) :
    innerLagrangeDual C d H f g θHat η uR lam = ⊥ := by
  set A : Matrix (Fin p) (Fin p) ℝ := normMatH η H + lam • 1
  set b : EuclideanSpace ℝ (Fin p) := normVecF η H f θHat - (normMatC η C).toEuclideanLin uR
  set c : ℝ := normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam
  have hAh : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_normMatH_add_smul_one η H lam)
  have hex_neg : ∃ u : EuclideanSpace ℝ (Fin p), ⟪u, A.toEuclideanLin u⟫_ℝ < 0 := by
    by_contra! hnn
    refine hnot (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hAh fun w ↦ ?_)
    let uw : EuclideanSpace ℝ (Fin p) := toLp 2 w
    simpa only [inner_toEuclideanLin_eq_dotProduct_mulVec, uw] using hnn uw
  obtain ⟨u, hu⟩ := hex_neg
  set a : ℝ := -⟪u, A.toEuclideanLin u⟫_ℝ
  have ha : 0 < a := by simp only [a]; linarith
  rw [innerLagrangeDual_apply]
  refine iInf_ereal_coe_eq_bot_of_forall_exists_lt fun M ↦ ?_
  let t : ℝ := max 1 ((|c - M| + 1) / a)
  have ht1 : 1 ≤ t := le_max_left _ _
  have hta : |c - M| + 1 ≤ t * a := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 ((|c - M| + 1) / a)) ha.le
    rwa [div_mul_cancel₀ _ ha.ne'] at this
  have ht_sq : t * a ≤ t * (t * a) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) ha.le) ht1
  have hcm : c - M ≤ |c - M| := le_abs_self (c - M)
  have hsum : innerLagrangian C d H f g θHat η uR (t • u) lam +
      innerLagrangian C d H f g θHat η uR ((-t) • u) lam = -2 * (t * (t * a)) + 2 * c := by
    rw [innerLagrangian_eq_expanded, innerLagrangian_eq_expanded]
    change (⟪t • u, A.toEuclideanLin (t • u)⟫_ℝ + ⟪b, t • u⟫_ℝ + c) +
        (⟪(-t) • u, A.toEuclideanLin ((-t) • u)⟫_ℝ + ⟪b, (-t) • u⟫_ℝ + c) =
      -2 * (t * (t * a)) + 2 * c
    simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial, a]; ring
  by_cases hlt : innerLagrangian C d H f g θHat η uR (t • u) lam < M
  · exact ⟨t • u, hlt⟩
  · exact ⟨(-t) • u, by linarith⟩

/-- Second branch of the Lagrange dual closed form: if `normMatH η H + lam • 1` is positive
semidefinite and `f̃ - C̃ uR` lies outside its range, then `innerLagrangeDual` equals `⊥` (`-∞`). -/
theorem innerLagrangeDual_eq_bot_of_not_mem_range {lam : ℝ}
    (hpsd : (normMatH η H + lam • 1).PosSemidef)
    (hb : normVecF η H f θHat - (normMatC η C).toEuclideanLin uR ∉
      LinearMap.range (normMatH η H + lam • 1).toEuclideanLin) :
    innerLagrangeDual C d H f g θHat η uR lam = ⊥ := by
  set A : Matrix (Fin p) (Fin p) ℝ := normMatH η H + lam • 1
  set b : EuclideanSpace ℝ (Fin p) := normVecF η H f θHat - (normMatC η C).toEuclideanLin uR
  set c : ℝ := normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam
  have hAh : A.IsHermitian := hpsd.isHermitian
  set P := A.hermitianRangeProj
  set v : EuclideanSpace ℝ (Fin p) := b - P.toEuclideanLin b
  have hv_ne : v ≠ 0 := fun hv0 ↦ hb <|
    (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hAh b).mp
      (sub_eq_zero.mp hv0).symm
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hAv : A.toEuclideanLin v = 0 := by
    simp only [v, map_sub]
    have habs := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.toEuclideanLin b)
      (Matrix.mul_hermitianRangeProj_eq hAh)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      sub_eq_zero] using habs.symm
  have hbv : ⟪b, v⟫_ℝ = ‖v‖ ^ 2 := by
    have hPsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_hermitianRangeProj A)
    have hPid : P.toEuclideanLin (P.toEuclideanLin b) = P.toEuclideanLin b := by
      have := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.toEuclideanLin b)
        (Matrix.hermitianRangeProj_mul_self A)
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using this
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_sub_left, inner_sub_right]
    rw [hPsym b (P.toEuclideanLin b), hPid, real_inner_comm b (P.toEuclideanLin b)]; ring
  rw [innerLagrangeDual_apply]
  refine iInf_ereal_coe_eq_bot_of_forall_exists_lt fun M ↦ ?_
  let t : ℝ := (M - c - 1) / ‖v‖ ^ 2
  refine ⟨t • v, ?_⟩
  rw [innerLagrangian_eq_expanded]
  change ⟪t • v, A.toEuclideanLin (t • v)⟫_ℝ + ⟪b, t • v⟫_ℝ + c < M
  rw [map_smul, hAv, smul_zero, inner_zero_right, inner_smul_right, hbv]
  linarith [div_mul_cancel₀ (M - c - 1) hv_pos.ne']

private lemma innerLagrangian_eq_completed_square (z : EuclideanSpace ℝ (Fin p)) {lam : ℝ}
    (hb : normVecF η H f θHat - (normMatC η C).toEuclideanLin uR ∈
      LinearMap.range (normMatH η H + lam • 1).toEuclideanLin) :
    innerLagrangian C d H f g θHat η uR z lam =
      ⟪z + (1 / 2 : ℝ) • (normMatH η H + lam • 1).hermitianPseudoInverse.toEuclideanLin
            (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR),
        (normMatH η H + lam • 1).toEuclideanLin
          (z + (1 / 2 : ℝ) • (normMatH η H + lam • 1).hermitianPseudoInverse.toEuclideanLin
            (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR))⟫_ℝ +
        (-(1 / 4 : ℝ) *
            ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR,
              (normMatH η H + lam • 1).hermitianPseudoInverse.toEuclideanLin
                (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR)⟫_ℝ +
          normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam) := by
  set A : Matrix (Fin p) (Fin p) ℝ := normMatH η H + lam • 1
  set b : EuclideanSpace ℝ (Fin p) := normVecF η H f θHat - (normMatC η C).toEuclideanLin uR
  set u : EuclideanSpace ℝ (Fin p) := A.hermitianPseudoInverse.toEuclideanLin b
  have hAs : A.IsSymm := isSymm_normMatH_add_smul_one η H lam
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hAs
  have hAu : A.toEuclideanLin u = b := by
    have hproj := (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hAh b).mpr hb
    simpa only [u, Matrix.hermitianRangeProj_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply] using hproj
  rw [innerLagrangian_eq_expanded]
  change ⟪z, A.toEuclideanLin z⟫_ℝ + ⟪b, z⟫_ℝ +
      (normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam) =
    ⟪z + (1 / 2 : ℝ) • u, A.toEuclideanLin (z + (1 / 2 : ℝ) • u)⟫_ℝ +
      (-(1 / 4 : ℝ) * ⟪b, u⟫_ℝ + normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam)
  rw [A.toEuclideanLin.map_add, A.toEuclideanLin.map_smul, hAu, inner_add_left,
    inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, conj_trivial, ← isSymmetric_toEuclideanLin_of_isSymm hAs u z, hAu,
    real_inner_comm z b, real_inner_comm u b]
  ring

/-- Third branch of the Lagrange dual closed form: when `A = normMatH η H + lam • 1` is positive
semidefinite and `b = f̃ - C̃ uR ∈ range A`, `innerLagrangeDual` equals
`(-(1 / 4) * ⟪b, A⁺ b⟫_ℝ + g̃ - ⟪d̃, uR⟫_ℝ - lam : EReal)`. -/
theorem innerLagrangeDual_eq_coe_of_posSemidef_of_mem_range {lam : ℝ}
    (hpsd : (normMatH η H + lam • 1).PosSemidef)
    (hb : normVecF η H f θHat - (normMatC η C).toEuclideanLin uR ∈
      LinearMap.range (normMatH η H + lam • 1).toEuclideanLin) :
    innerLagrangeDual C d H f g θHat η uR lam =
      ((-(1 / 4 : ℝ) *
          ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR,
            (normMatH η H + lam • 1).hermitianPseudoInverse.toEuclideanLin
              (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR)⟫_ℝ +
        normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam : ℝ) : EReal) := by
  set A : Matrix (Fin p) (Fin p) ℝ := normMatH η H + lam • 1
  set b : EuclideanSpace ℝ (Fin p) := normVecF η H f θHat - (normMatC η C).toEuclideanLin uR
  set u : EuclideanSpace ℝ (Fin p) := A.hermitianPseudoInverse.toEuclideanLin b
  rw [innerLagrangeDual_apply]
  refine le_antisymm ?_ (le_iInf fun z ↦ EReal.coe_le_coe_iff.mpr ?_)
  · refine (iInf_le _ (-(1 / 2 : ℝ) • u)).trans_eq ?_
    congr 1
    have hcs := innerLagrangian_eq_completed_square C d H f g θHat η uR (-(1 / 2 : ℝ) • u) hb
    have hcancel : -(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = 0 := by
      rw [← add_smul]; norm_num
    simpa only [A, b, u, hcancel, map_zero, inner_zero_right, zero_add] using hcs
  · rw [innerLagrangian_eq_completed_square C d H f g θHat η uR z hb]
    linarith [inner_toEuclideanLin_nonneg_of_posSemidef hpsd (z + (1 / 2 : ℝ) • u)]

/-- Complete three-branch piecewise closed-form formula for `innerLagrangeDual` via the Hermitian
Moore–Penrose pseudoinverse. -/
theorem innerLagrangeDual_eq_piecewise (lam : ℝ) :
    innerLagrangeDual C d H f g θHat η uR lam =
      @ite _ (¬ (normMatH η H + lam • 1).PosSemidef) (Classical.propDecidable _) ⊥
        (@ite _
          (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR ∉
            LinearMap.range (normMatH η H + lam • 1).toEuclideanLin)
          (Classical.propDecidable _) ⊥
          ((-(1 / 4 : ℝ) *
              ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR,
                (normMatH η H + lam • 1).hermitianPseudoInverse.toEuclideanLin
                  (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR)⟫_ℝ +
            normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam : ℝ) : EReal)) := by
  classical
  split_ifs with hpsd hmem
  · exact innerLagrangeDual_eq_coe_of_posSemidef_of_mem_range C d H f g θHat η uR hpsd hmem
  · exact innerLagrangeDual_eq_bot_of_not_mem_range C d H f g θHat η uR hpsd hmem
  · exact innerLagrangeDual_eq_bot_of_not_posSemidef C d H f g θHat η uR hpsd

/-- Exact equivalence between nonnegativity of the Lagrange dual `(0 : EReal) ≤ g(λ)` and the
three conditions (pseudoinverse quadratic bound, positive semidefiniteness of `H̃ + λ I`, and range
membership `f̃ - C̃ uR ∈ range (H̃ + λ I)`). -/
theorem zero_le_innerLagrangeDual_iff (lam : ℝ) :
    (0 : EReal) ≤ innerLagrangeDual C d H f g θHat η uR lam ↔
      0 ≤ -(1 / 4 : ℝ) *
            ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR,
              (normMatH η H + lam • 1).hermitianPseudoInverse.toEuclideanLin
                (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR)⟫_ℝ +
          normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam ∧
        (normMatH η H + lam • 1).PosSemidef ∧
        normVecF η H f θHat - (normMatC η C).toEuclideanLin uR ∈
          LinearMap.range (normMatH η H + lam • 1).toEuclideanLin := by
  by_cases hpsd : (normMatH η H + lam • 1).PosSemidef
  · by_cases hmem : normVecF η H f θHat - (normMatC η C).toEuclideanLin uR ∈
        LinearMap.range (normMatH η H + lam • 1).toEuclideanLin
    · rw [innerLagrangeDual_eq_coe_of_posSemidef_of_mem_range C d H f g θHat η uR hpsd hmem]
      simp only [hpsd, hmem, and_true]
      exact EReal.coe_nonneg
    · rw [innerLagrangeDual_eq_bot_of_not_mem_range C d H f g θHat η uR hpsd hmem]
      simp only [hmem, and_false, iff_false]
      decide
  · rw [innerLagrangeDual_eq_bot_of_not_posSemidef C d H f g θHat η uR hpsd]
    simp only [hpsd, false_and, and_false, iff_false]
    decide

end InnerDual

/-! ### Section 3: Generalized Schur complement LMI, pre-final SDP, and final epigraph SDP -/

private lemma posSemidef_matrix_unit_iff (s : ℝ) :
    (Matrix.of fun (_ _ : Unit) ↦ s).PosSemidef ↔ 0 ≤ s := by
  let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ s
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · simpa [M, dotProduct, Matrix.mulVec] using
      h.dotProduct_mulVec_nonneg (fun _ : Unit ↦ (1 : ℝ))
  · have hHerm : M.IsHermitian := by ext ⟨⟩ ⟨⟩; simp [M]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have hexp : star x ⬝ᵥ (M *ᵥ x) = s * (x ()) ^ 2 := by
      simp [M, dotProduct, Matrix.mulVec]; ring
    rw [hexp]
    exact mul_nonneg hs (sq_nonneg _)

/-- Epigraph LMI block matrix `[[I, uR], [uRᵀ, t]]` of size `(m + 1) × (m + 1)` linearizing the
quadratic objective bound `‖uR‖ ^ 2 ≤ t`. -/
def epigraphLmiMatrix {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1
    (Matrix.of fun i _ ↦ uR i)
    (Matrix.of fun _ j ↦ uR j)
    (Matrix.of fun _ _ ↦ t)

/-- Definitional expansion of `epigraphLmiMatrix`. -/
theorem epigraphLmiMatrix_def {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    epigraphLmiMatrix uR t =
      Matrix.fromBlocks 1
        (Matrix.of fun i _ ↦ uR i)
        (Matrix.of fun _ j ↦ uR j)
        (Matrix.of fun _ _ ↦ t) := by rfl

/-- Upper-left `(Fin m × Fin m)` identity block entry of `epigraphLmiMatrix`. -/
@[simp, grind =]
theorem epigraphLmiMatrix_inl_inl {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (i j : Fin m) :
    epigraphLmiMatrix uR t (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by rfl

/-- Upper-right `(Fin m × Unit)` block entry of `epigraphLmiMatrix`. -/
@[simp, grind =]
theorem epigraphLmiMatrix_inl_inr {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (i : Fin m) (u : Unit) :
    epigraphLmiMatrix uR t (Sum.inl i) (Sum.inr u) = uR i := by rfl

/-- Lower-left `(Unit × Fin m)` block entry of `epigraphLmiMatrix`. -/
@[simp, grind =]
theorem epigraphLmiMatrix_inr_inl {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (u : Unit) (j : Fin m) :
    epigraphLmiMatrix uR t (Sum.inr u) (Sum.inl j) = uR j := by rfl

/-- Lower-right `(Unit × Unit)` scalar block entry of `epigraphLmiMatrix`. -/
@[simp, grind =]
theorem epigraphLmiMatrix_inr_inr {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (u v : Unit) :
    epigraphLmiMatrix uR t (Sum.inr u) (Sum.inr v) = t := by rfl

/-- `epigraphLmiMatrix` is always symmetric. -/
theorem isSymm_epigraphLmiMatrix {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (epigraphLmiMatrix uR t).IsSymm := by
  rw [epigraphLmiMatrix_def]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · exact congrFun (congrFun Matrix.isSymm_one.eq i) j
  · rfl
  · rfl
  · rfl

/-- Schur complement characterization of the epigraph LMI: `(epigraphLmiMatrix uR t).PosSemidef`
holds if and only if `‖uR‖ ^ 2 ≤ t`. -/
@[simp, grind =]
theorem posSemidef_epigraphLmiMatrix_iff {m : ℕ} (uR : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    (epigraphLmiMatrix uR t).PosSemidef ↔ ‖uR‖ ^ 2 ≤ t := by
  set B : Matrix (Fin m) Unit ℝ := Matrix.of fun i _ ↦ uR i
  set D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ t
  have hBt : (Matrix.of fun (_ : Unit) j ↦ uR j) = Bᵀ := by ext ⟨⟩ j; rfl
  have hblk : epigraphLmiMatrix uR t = Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) B Bᵀ D := by
    rw [epigraphLmiMatrix_def, hBt]
  have hone_pinv : (1 : Matrix (Fin m) (Fin m) ℝ).hermitianPseudoInverse = 1 := by
    rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  have hschur : D - Bᵀ * (1 : Matrix (Fin m) (Fin m) ℝ).hermitianPseudoInverse * B =
      Matrix.of fun _ _ ↦ t - ‖uR‖ ^ 2 := by
    ext ⟨⟩ ⟨⟩
    rw [hone_pinv, Matrix.mul_one, ← real_inner_self_eq_norm_sq uR]
    simp only [B, D, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hblk, Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁,
    Matrix.one_sub_mul_hermitianPseudoInverse_mul_of_posDef Matrix.PosDef.one B, hschur,
    posSemidef_matrix_unit_iff]
  simp only [Matrix.PosSemidef.one, true_and, sub_nonneg]

section SDPDefs

variable {p m : ℕ} (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
  (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
  (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)

/-- The `(p + 1) × (p + 1)` symmetric CBF linear matrix inequality block matrix
`[[H̃ + λ I, (1 / 2)(f̃ - C̃ uR)], [(1 / 2)(f̃ - C̃ uR)ᵀ, g̃ - ⟪d̃, uR⟫_ℝ - λ]]`. -/
def cbfLmiMatrix (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    Matrix (Fin p ⊕ Unit) (Fin p ⊕ Unit) ℝ :=
  Matrix.fromBlocks (normMatH η H + lam • 1)
    (Matrix.of fun i _ ↦
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) i)
    (Matrix.of fun _ j ↦
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) j)
    (Matrix.of fun _ _ ↦ normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam)

/-- Definitional expansion of `cbfLmiMatrix`. -/
theorem cbfLmiMatrix_def (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    cbfLmiMatrix C d H f g θHat η uR lam =
      Matrix.fromBlocks (normMatH η H + lam • 1)
        (Matrix.of fun i _ ↦
          (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) i)
        (Matrix.of fun _ j ↦
          (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) j)
        (Matrix.of fun _ _ ↦ normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam) := by rfl

/-- Upper-left `(Fin p × Fin p)` block entry of `cbfLmiMatrix`. -/
@[simp, grind =]
theorem cbfLmiMatrix_inl_inl (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (i j : Fin p) :
    cbfLmiMatrix C d H f g θHat η uR lam (Sum.inl i) (Sum.inl j) =
      (normMatH η H + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) i j := by rfl

/-- Upper-right `(Fin p × Unit)` block entry of `cbfLmiMatrix`. -/
@[simp, grind =]
theorem cbfLmiMatrix_inl_inr (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (i : Fin p) (u : Unit) :
    cbfLmiMatrix C d H f g θHat η uR lam (Sum.inl i) (Sum.inr u) =
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) i := by rfl

/-- Lower-left `(Unit × Fin p)` block entry of `cbfLmiMatrix`. -/
@[simp, grind =]
theorem cbfLmiMatrix_inr_inl (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u : Unit) (j : Fin p) :
    cbfLmiMatrix C d H f g θHat η uR lam (Sum.inr u) (Sum.inl j) =
      (1 / 2 : ℝ) * (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR) j := by rfl

/-- Lower-right `(Unit × Unit)` scalar block entry of `cbfLmiMatrix`. -/
@[simp, grind =]
theorem cbfLmiMatrix_inr_inr (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (u v : Unit) :
    cbfLmiMatrix C d H f g θHat η uR lam (Sum.inr u) (Sum.inr v) =
      normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam := by rfl

/-- `cbfLmiMatrix` is always symmetric. -/
theorem isSymm_cbfLmiMatrix (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    (cbfLmiMatrix C d H f g θHat η uR lam).IsSymm := by
  rw [cbfLmiMatrix_def]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · exact congrFun (congrFun (isSymm_normMatH_add_smul_one η H lam).eq i) j
  · rfl
  · rfl
  · rfl

/-- Albert's generalized Schur complement characterization of `(cbfLmiMatrix ...).PosSemidef`. -/
theorem posSemidef_cbfLmiMatrix_iff_three_conditions
    (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    (cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef ↔
      0 ≤ -(1 / 4 : ℝ) *
            ⟪normVecF η H f θHat - (normMatC η C).toEuclideanLin uR,
              (normMatH η H + lam • 1).hermitianPseudoInverse.toEuclideanLin
                (normVecF η H f θHat - (normMatC η C).toEuclideanLin uR)⟫_ℝ +
          normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam ∧
        (normMatH η H + lam • 1).PosSemidef ∧
        normVecF η H f θHat - (normMatC η C).toEuclideanLin uR ∈
          LinearMap.range (normMatH η H + lam • 1).toEuclideanLin := by
  set A : Matrix (Fin p) (Fin p) ℝ := normMatH η H + lam • 1
  set b : EuclideanSpace ℝ (Fin p) := normVecF η H f θHat - (normMatC η C).toEuclideanLin uR
  set B : Matrix (Fin p) Unit ℝ := Matrix.of fun i _ ↦ (1 / 2 : ℝ) * b i
  set D : Matrix Unit Unit ℝ :=
    Matrix.of fun _ _ ↦ normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam
  have hAh : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_normMatH_add_smul_one η H lam)
  have hBt : (Matrix.of fun (_ : Unit) j ↦ (1 / 2 : ℝ) * b j) = Bᵀ := by ext ⟨⟩ j; rfl
  have hblk : cbfLmiMatrix C d H f g θHat η uR lam = Matrix.fromBlocks A B Bᵀ D := by
    rw [cbfLmiMatrix_def, hBt]
  have hker_iff : (1 - A * A.hermitianPseudoInverse) * B = 0 ↔
      b ∈ LinearMap.range A.toEuclideanLin := by
    rw [← Matrix.hermitianRangeProj_mul_eq_self_iff,
      ← Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hAh b]
    have hmul_entry (i : Fin p) :
        (A.hermitianRangeProj * B) i () =
          (1 / 2 : ℝ) * (A.hermitianRangeProj.toEuclideanLin b) i := by
      simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    refine ⟨fun hmat ↦ PiLp.ext fun i ↦ ?_, fun hvec ↦ ?_⟩
    · have hi := congrFun (congrFun hmat i) ()
      rw [hmul_entry i] at hi
      dsimp only [B, Matrix.of_apply] at hi; linarith
    · ext i ⟨⟩; rw [hmul_entry i, hvec]; rfl
  have hschur_eq : D - Bᵀ * A.hermitianPseudoInverse * B =
      Matrix.of fun _ _ ↦
        -(1 / 4 : ℝ) * ⟪b, A.hermitianPseudoInverse.toEuclideanLin b⟫_ℝ +
          normScalarG H f g θHat - ⟪normVecD C d θHat, uR⟫_ℝ - lam := by
    ext ⟨⟩ ⟨⟩
    have hquad : (Bᵀ * A.hermitianPseudoInverse * B) () () =
        (1 / 4 : ℝ) * ⟪b, A.hermitianPseudoInverse.toEuclideanLin b⟫_ℝ := by
      rw [Matrix.mul_assoc]
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfactor : ∑ i : Fin p, A.hermitianPseudoInverse j i * ((1 / 2 : ℝ) * b i) =
          (1 / 2 : ℝ) * ∑ i : Fin p, A.hermitianPseudoInverse j i * b i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor]; ring
    simp only [D, Matrix.sub_apply, Matrix.of_apply, hquad]; ring
  rw [hblk, Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁, hker_iff,
    hschur_eq, posSemidef_matrix_unit_iff]
  tauto

/-- Positive semidefiniteness of `cbfLmiMatrix` is equivalent to `(0 : EReal) ≤ innerLagrangeDual`.
-/
theorem posSemidef_cbfLmiMatrix_iff_zero_le_innerLagrangeDual
    (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    (cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef ↔
      (0 : EReal) ≤ innerLagrangeDual C d H f g θHat η uR lam := by
  rw [posSemidef_cbfLmiMatrix_iff_three_conditions, zero_le_innerLagrangeDual_iff]

/-- Feasibility of `(uR, lam)` for the pre-final CBF semidefinite program. -/
def IsPreFinalSDPFeasible (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : Prop :=
  (cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef ∧ 0 ≤ lam

/-- Definitional expansion of `IsPreFinalSDPFeasible`. -/
theorem isPreFinalSDPFeasible_def (uR : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    IsPreFinalSDPFeasible C d H f g θHat η uR lam =
      ((cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef ∧ 0 ≤ lam) := by rfl

/-- Optimality of `(uStar, lamStar)` for the pre-final CBF semidefinite program minimizing
`‖uR‖ ^ 2`. -/
def IsPreFinalSDPOptimal (uStar : EuclideanSpace ℝ (Fin m)) (lamStar : ℝ) : Prop :=
  IsPreFinalSDPFeasible C d H f g θHat η uStar lamStar ∧
    ∀ uR lam, IsPreFinalSDPFeasible C d H f g θHat η uR lam → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2

/-- Definitional expansion of `IsPreFinalSDPOptimal`. -/
theorem isPreFinalSDPOptimal_def (uStar : EuclideanSpace ℝ (Fin m)) (lamStar : ℝ) :
    IsPreFinalSDPOptimal C d H f g θHat η uStar lamStar =
      (IsPreFinalSDPFeasible C d H f g θHat η uStar lamStar ∧
        ∀ uR lam, IsPreFinalSDPFeasible C d H f g θHat η uR lam → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2) := by
  rfl

/-- Feasibility of `(uR, lam, t)` for the final epigraph CBF semidefinite program. -/
def IsFinalSDPFeasible (uR : EuclideanSpace ℝ (Fin m)) (lam t : ℝ) : Prop :=
  (cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef ∧ 0 ≤ lam ∧
    (epigraphLmiMatrix uR t).PosSemidef

/-- Definitional expansion of `IsFinalSDPFeasible`. -/
theorem isFinalSDPFeasible_def (uR : EuclideanSpace ℝ (Fin m)) (lam t : ℝ) :
    IsFinalSDPFeasible C d H f g θHat η uR lam t =
      ((cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef ∧ 0 ≤ lam ∧
        (epigraphLmiMatrix uR t).PosSemidef) := by rfl

/-- Optimality of `(uStar, lamStar, tStar)` for the final epigraph CBF semidefinite program
minimizing the linear objective `t`. -/
def IsFinalSDPOptimal (uStar : EuclideanSpace ℝ (Fin m)) (lamStar tStar : ℝ) : Prop :=
  IsFinalSDPFeasible C d H f g θHat η uStar lamStar tStar ∧
    ∀ uR lam t, IsFinalSDPFeasible C d H f g θHat η uR lam t → tStar ≤ t

/-- Definitional expansion of `IsFinalSDPOptimal`. -/
theorem isFinalSDPOptimal_def (uStar : EuclideanSpace ℝ (Fin m)) (lamStar tStar : ℝ) :
    IsFinalSDPOptimal C d H f g θHat η uStar lamStar tStar =
      (IsFinalSDPFeasible C d H f g θHat η uStar lamStar tStar ∧
        ∀ uR lam t, IsFinalSDPFeasible C d H f g θHat η uR lam t → tStar ≤ t) := by rfl

end SDPDefs

section SDPIffsAndSoundness

variable {p m : ℕ} {C : Matrix (Fin p) (Fin m) ℝ} {d : EuclideanSpace ℝ (Fin m)}
  {H : Matrix (Fin p) (Fin p) ℝ} {f : EuclideanSpace ℝ (Fin p)} {g : ℝ}
  {θHat : EuclideanSpace ℝ (Fin p)} {η : ℝ}

/-- Characterization of `IsPreFinalSDPFeasible`. -/
@[simp, grind =]
theorem isPreFinalSDPFeasible_iff {uR : EuclideanSpace ℝ (Fin m)} {lam : ℝ} :
    IsPreFinalSDPFeasible C d H f g θHat η uR lam ↔
      (cbfLmiMatrix C d H f g θHat η uR lam).PosSemidef ∧ 0 ≤ lam := by rfl

/-- Characterization of `IsPreFinalSDPOptimal`. -/
@[simp, grind =]
theorem isPreFinalSDPOptimal_iff {uStar : EuclideanSpace ℝ (Fin m)} {lamStar : ℝ} :
    IsPreFinalSDPOptimal C d H f g θHat η uStar lamStar ↔
      IsPreFinalSDPFeasible C d H f g θHat η uStar lamStar ∧
        ∀ uR lam, IsPreFinalSDPFeasible C d H f g θHat η uR lam → ‖uStar‖ ^ 2 ≤ ‖uR‖ ^ 2 := by
  rfl

/-- Weak-duality soundness for the normalized QP: any pre-final SDP feasible pair `(uR, lam)` yields
a normalized CBF-QP feasible control `uR`. -/
theorem isNormalizedQPFeasible_of_isPreFinalSDPFeasible
    {uR : EuclideanSpace ℝ (Fin m)} {lam : ℝ}
    (hfeas : IsPreFinalSDPFeasible C d H f g θHat η uR lam) :
    IsNormalizedQPFeasible C d H f g θHat η uR := by
  obtain ⟨hlmi, hlam⟩ := isPreFinalSDPFeasible_iff.mp hfeas
  have hdual : (0 : EReal) ≤ innerLagrangeDual C d H f g θHat η uR lam :=
    (posSemidef_cbfLmiMatrix_iff_zero_le_innerLagrangeDual C d H f g θHat η uR lam).mp hlmi
  have hopt_ereal : (0 : EReal) ≤ (innerOptimalValue C d H f g θHat η uR : EReal) :=
    hdual.trans (innerLagrangeDual_le_innerOptimalValue C d H f g θHat η uR hlam)
  exact (isNormalizedQPFeasible_iff_zero_le_innerOptimalValue C d H f g θHat η uR).mpr
    (EReal.coe_nonneg.mp hopt_ereal)

/-- Weak-duality robust safety soundness: for `0 ≤ η` and arbitrary `H`, any pre-final SDP feasible
pair `(uR, lam)` satisfies the robust CBF constraint across `‖θTilde - θHat‖ ≤ η`. -/
theorem isRobustQPFeasible_of_isPreFinalSDPFeasible
    {uR : EuclideanSpace ℝ (Fin m)} {lam : ℝ}
    (hη : 0 ≤ η) (hfeas : IsPreFinalSDPFeasible C d H f g θHat η uR lam) :
    IsRobustQPFeasible C d H f g θHat η uR :=
  (isRobustQPFeasible_iff_isNormalizedQPFeasible C d H f g θHat hη uR).mpr
    (isNormalizedQPFeasible_of_isPreFinalSDPFeasible hfeas)

/-- Characterization of `IsFinalSDPFeasible` via `IsPreFinalSDPFeasible` and `‖uR‖ ^ 2 ≤ t`. -/
@[simp, grind =]
theorem isFinalSDPFeasible_iff {uR : EuclideanSpace ℝ (Fin m)} {lam t : ℝ} :
    IsFinalSDPFeasible C d H f g θHat η uR lam t ↔
      IsPreFinalSDPFeasible C d H f g θHat η uR lam ∧ ‖uR‖ ^ 2 ≤ t := by
  rw [isFinalSDPFeasible_def, isPreFinalSDPFeasible_def, posSemidef_epigraphLmiMatrix_iff,
    and_assoc]

/-- Characterization of `IsFinalSDPOptimal`. -/
@[simp, grind =]
theorem isFinalSDPOptimal_iff {uStar : EuclideanSpace ℝ (Fin m)} {lamStar tStar : ℝ} :
    IsFinalSDPOptimal C d H f g θHat η uStar lamStar tStar ↔
      IsFinalSDPFeasible C d H f g θHat η uStar lamStar tStar ∧
        ∀ uR lam t, IsFinalSDPFeasible C d H f g θHat η uR lam t → tStar ≤ t := by rfl

end SDPIffsAndSoundness

/-- Exact equivalence between optimality of `(uStar, lamStar, tStar)` for the final epigraph SDP
and optimality of `(uStar, lamStar)` for the pre-final SDP with tight epigraph slack
`tStar = ‖uStar‖ ^ 2`. -/
theorem isFinalSDPOptimal_iff_isPreFinalSDPOptimal {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) (uStar : EuclideanSpace ℝ (Fin m))
    (lamStar tStar : ℝ) :
    IsFinalSDPOptimal C d H f g θHat η uStar lamStar tStar ↔
      IsPreFinalSDPOptimal C d H f g θHat η uStar lamStar ∧ tStar = ‖uStar‖ ^ 2 := by
  rw [isFinalSDPOptimal_iff, isPreFinalSDPOptimal_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨⟨hpre, hmin⟩, ht⟩ ↦ ?_⟩
  · obtain ⟨hpre, hle⟩ := isFinalSDPFeasible_iff.mp hfeas
    have htight : tStar ≤ ‖uStar‖ ^ 2 :=
      hmin uStar lamStar (‖uStar‖ ^ 2) (isFinalSDPFeasible_iff.mpr ⟨hpre, le_rfl⟩)
    have ht_eq : tStar = ‖uStar‖ ^ 2 := le_antisymm htight hle
    refine ⟨⟨hpre, fun uR lam hpre_uR ↦ ?_⟩, ht_eq⟩
    rw [← ht_eq]
    exact hmin uR lam (‖uR‖ ^ 2) (isFinalSDPFeasible_iff.mpr ⟨hpre_uR, le_rfl⟩)
  · subst ht
    refine ⟨isFinalSDPFeasible_iff.mpr ⟨hpre, le_rfl⟩, fun uR lam t hfeas ↦ ?_⟩
    obtain ⟨hpre_uR, hut⟩ := isFinalSDPFeasible_iff.mp hfeas
    exact (hmin uR lam hpre_uR).trans hut

private lemma cbfLmiMatrix_convex_comb {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (lam₁ lam₂ a b : ℝ) (hab : a + b = 1) :
    cbfLmiMatrix C d H f g θHat η (a • u₁ + b • u₂) (a * lam₁ + b * lam₂) =
      a • cbfLmiMatrix C d H f g θHat η u₁ lam₁ +
        b • cbfLmiMatrix C d H f g θHat η u₂ lam₂ := by
  have hb_eq : b = 1 - a := by linarith
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp only [cbfLmiMatrix_inl_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hb_eq]; ring
  · simp only [cbfLmiMatrix_inl_inr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    rw [hb_eq]; ring
  · simp only [cbfLmiMatrix_inr_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    rw [hb_eq]; ring
  · simp only [cbfLmiMatrix_inr_inr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      inner_add_right, inner_smul_right]
    rw [hb_eq]; ring

private lemma epigraphLmiMatrix_convex_comb {m : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (t₁ t₂ a b : ℝ) (hab : a + b = 1) :
    epigraphLmiMatrix (a • u₁ + b • u₂) (a * t₁ + b * t₂) =
      a • epigraphLmiMatrix u₁ t₁ + b • epigraphLmiMatrix u₂ t₂ := by
  have hb_eq : b = 1 - a := by linarith
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp only [epigraphLmiMatrix_inl_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hb_eq]; ring
  · simp only [epigraphLmiMatrix_inl_inr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply]
  · simp only [epigraphLmiMatrix_inr_inl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply]
  · simp only [epigraphLmiMatrix_inr_inr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- The pre-final CBF-SDP feasible set is convex in `EuclideanSpace ℝ (Fin m) × ℝ`, since
`cbfLmiMatrix` is affine in `(uR, lam)` and the positive semidefinite cone is convex. -/
theorem convex_setOf_isPreFinalSDPFeasible {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ |
      IsPreFinalSDPFeasible C d H f g θHat η q.1 q.2} := by
  rintro ⟨u₁, lam₁⟩ h₁ ⟨u₂, lam₂⟩ h₂ a b ha hb hab
  obtain ⟨hlmi₁, hlam₁⟩ := isPreFinalSDPFeasible_iff.mp h₁
  obtain ⟨hlmi₂, hlam₂⟩ := isPreFinalSDPFeasible_iff.mp h₂
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    isPreFinalSDPFeasible_iff]
  rw [cbfLmiMatrix_convex_comb C d H f g θHat η u₁ u₂ lam₁ lam₂ a b hab]
  exact ⟨(hlmi₁.smul ha).add (hlmi₂.smul hb),
    add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂)⟩

/-- The final epigraph CBF-SDP feasible set is convex in `EuclideanSpace ℝ (Fin m) × ℝ × ℝ`,
combining convexity of the pre-final CBF-SDP feasible set with affineness of `epigraphLmiMatrix`.
-/
theorem convex_setOf_isFinalSDPFeasible {p m : ℕ}
    (C : Matrix (Fin p) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin m))
    (H : Matrix (Fin p) (Fin p) ℝ) (f : EuclideanSpace ℝ (Fin p)) (g : ℝ)
    (θHat : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ × ℝ |
      IsFinalSDPFeasible C d H f g θHat η q.1 q.2.1 q.2.2} := by
  rintro ⟨u₁, lam₁, t₁⟩ h₁ ⟨u₂, lam₂, t₂⟩ h₂ a b ha hb hab
  obtain ⟨hlmi₁, hlam₁, hepi₁⟩ := (isFinalSDPFeasible_def C d H f g θHat η u₁ lam₁ t₁).mp h₁
  obtain ⟨hlmi₂, hlam₂, hepi₂⟩ := (isFinalSDPFeasible_def C d H f g θHat η u₂ lam₂ t₂).mp h₂
  have hpre : IsPreFinalSDPFeasible C d H f g θHat η (a • u₁ + b • u₂) (a * lam₁ + b * lam₂) := by
    have hmem := convex_setOf_isPreFinalSDPFeasible C d H f g θHat η
      (x := (u₁, lam₁)) (isPreFinalSDPFeasible_iff.mpr ⟨hlmi₁, hlam₁⟩)
      (y := (u₂, lam₂)) (isPreFinalSDPFeasible_iff.mpr ⟨hlmi₂, hlam₂⟩) ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hmem
  obtain ⟨hlmi_comb, hlam_comb⟩ := isPreFinalSDPFeasible_iff.mp hpre
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, isFinalSDPFeasible_def]
  refine ⟨hlmi_comb, hlam_comb, ?_⟩
  rw [epigraphLmiMatrix_convex_comb u₁ u₂ t₁ t₂ a b hab]
  exact (hepi₁.smul ha).add (hepi₂.smul hb)

/-- Non-degenerate planar benchmark witness (`p = 2`, `m = 2`, `η = 1 > 0`) exhibiting active
safety control (`uStar ≠ 0`, `‖uStar‖ ^ 2 = 4`) where `(uStar, lamStar, tStar)` is optimal for the
final epigraph SDP and `uStar` is the unique optimal control of the robust CBF-QP. -/
theorem exists_active_planar_finalSDPOptimal_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (d : EuclideanSpace ℝ (Fin 2))
      (H : Matrix (Fin 2) (Fin 2) ℝ) (f θHat : EuclideanSpace ℝ (Fin 2))
      (g η : ℝ) (uStar : EuclideanSpace ℝ (Fin 2)) (lamStar tStar : ℝ),
      0 < η ∧ uStar ≠ 0 ∧
        IsFinalSDPOptimal C d H f g θHat η uStar lamStar tStar ∧
        IsRobustQPOptimal C d H f g θHat η uStar := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let d : EuclideanSpace ℝ (Fin 2) := -e₀
  let uStar : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have huStar_ne : uStar ≠ 0 := by
    intro h0
    have hn : ‖uStar‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm, mul_one] at hn
    norm_num at hn
  have huStar_sq : ‖uStar‖ ^ 2 = 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm]; norm_num
  have hpre_feas : IsPreFinalSDPFeasible 0 d 0 e₀ (-1) 0 1 uStar (1 / 2) := by
    rw [isPreFinalSDPFeasible_iff]
    refine ⟨?_, by norm_num⟩
    rw [posSemidef_cbfLmiMatrix_iff_three_conditions]
    have hH0 : normMatH 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by ext i j; simp
    have hA_eq : normMatH 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hH0, zero_add]
    have hA_pd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
    have hA_pinv : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).hermitianPseudoInverse =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.hermitianPseudoInverse_of_posDef hA_pd]
      have hmul : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        rw [smul_mul_smul_comm, one_mul]; norm_num
      exact Matrix.inv_eq_right_inv hmul
    have hb_eq : normVecF 1 0 e₀ 0 -
        (normMatC 1 (0 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin uStar = e₀ := by
      ext i; simp [normVecF_apply, normMatC_def, symmPart_def]
    have hd_eq : normVecD (0 : Matrix (Fin 2) (Fin 2) ℝ) d 0 = d := by ext i; simp
    have hg_eq : normScalarG (0 : Matrix (Fin 2) (Fin 2) ℝ) e₀ (-1) 0 = -1 := by
      simp [normScalarG_def]
    rw [hA_eq, hb_eq, hd_eq, hg_eq, hA_pinv]
    refine ⟨?_, hA_pd.posSemidef, ⟨(2 : ℝ) • e₀, ?_⟩⟩
    · have hinner_b :
          ⟪e₀, ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin e₀⟫_ℝ = 2 := by
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, inner_smul_right,
          real_inner_self_eq_norm_sq, he₀_norm]; norm_num
      have hinner_d : ⟪d, uStar⟫_ℝ = -2 := by
        simp only [d, uStar, inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq,
          he₀_norm]; norm_num
      rw [hinner_b, hinner_d]; norm_num
    · rw [map_smul, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, smul_smul]; norm_num
  have hrob_bound (uR : EuclideanSpace ℝ (Fin 2))
      (huR : IsRobustQPFeasible 0 d 0 e₀ (-1) 0 1 uR) : 4 ≤ ‖uR‖ ^ 2 := by
    have hw := (isRobustQPFeasible_iff.mp huR) (-e₀) (by simp [he₀_norm])
    rw [isNominalQPFeasible_iff] at hw
    have hlhs : ⟪(0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.toEuclideanLin (-e₀) + d, uR⟫_ℝ = -uR 0 := by
      simp [d, e₀, PiLp.inner_apply]
    have hrhs : ⟪-e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (-e₀)⟫_ℝ +
        ⟪e₀, -e₀⟫_ℝ + (-1 : ℝ) = -2 := by
      rw [map_zero, LinearMap.zero_apply, inner_zero_right, inner_neg_right,
        real_inner_self_eq_norm_sq, he₀_norm]; norm_num
    rw [hlhs, hrhs] at hw
    have huR0 : 2 ≤ uR 0 := by linarith
    have hnorm_expand : ‖uR‖ ^ 2 = (uR 0) ^ 2 + (uR 1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq uR, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    nlinarith [sq_nonneg (uR 1)]
  have hrob_feas : IsRobustQPFeasible 0 d 0 e₀ (-1) 0 1 uStar :=
    isRobustQPFeasible_of_isPreFinalSDPFeasible (by norm_num) hpre_feas
  have hrob_opt : IsRobustQPOptimal 0 d 0 e₀ (-1) 0 1 uStar :=
    isRobustQPOptimal_iff.mpr ⟨hrob_feas, fun uR huR ↦ huStar_sq.trans_le (hrob_bound uR huR)⟩
  have hpre_opt : IsPreFinalSDPOptimal 0 d 0 e₀ (-1) 0 1 uStar (1 / 2) :=
    isPreFinalSDPOptimal_iff.mpr ⟨hpre_feas, fun uR lam hfeas ↦ huStar_sq.trans_le
      (hrob_bound uR (isRobustQPFeasible_of_isPreFinalSDPFeasible (by norm_num) hfeas))⟩
  have hfin_opt : IsFinalSDPOptimal 0 d 0 e₀ (-1) 0 1 uStar (1 / 2) 4 :=
    (isFinalSDPOptimal_iff_isPreFinalSDPOptimal 0 d 0 e₀ (-1) 0 1 uStar (1 / 2) 4).mpr
      ⟨hpre_opt, huStar_sq.symm⟩
  exact ⟨0, d, 0, e₀, 0, -1, 1, uStar, 1 / 2, 4, one_pos, huStar_ne, hfin_opt, hrob_opt⟩

end Papers.arxiv_2208_12252

end

end
