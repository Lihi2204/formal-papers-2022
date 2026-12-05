module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Nazir and Mads Almassalkhi,
   "Market mechanism to enable grid-aware dispatch of Aggregators in radial distribution networks",
   arXiv:2207.04528 (v1, 2022-07-10), https://arxiv.org/abs/2207.04528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_04528.Defs

/-!
# Branch-Current Taylor Approximation and Positive Semidefiniteness

Formalization of the entrywise positive/negative matrix and vector splittings, the exact
squared-current function $l(P, Q, v) = (P^2 + Q^2)/v$, its Jacobian $\mathbf{J}_{ij}$ and
positive semidefinite Hessian $\mathbf{H}_{e,ij}$, the global first-order convexity lower bound,
the exact second-order Taylor remainder, and the 8-corner box maximum $\psi_{ij}$ from Section III
of Nazir and Almassalkhi (`arXiv:2207.04528v1`, `bare_conf.tex`, `(eq:T_exp)`–`(eq:l_lower)`).

## Main declarations

- `Papers.arxiv_2207_04528.posPartMatrix`, `negPartMatrix`, `posPartVec`, `negPartVec`:
  Entrywise nonnegative/nonpositive splittings and interval monotonicity bounds.
- `Papers.arxiv_2207_04528.NominalBranchPoint.hessian_posSemidef`,
  `Papers.arxiv_2207_04528.NominalBranchPoint.convexOn_quadForm`:
  Proof that $\mathbf{H}_{e,ij}$ is positive semidefinite and its quadratic form is convex.
- `Papers.arxiv_2207_04528.NominalBranchPoint.firstOrder_le_branchCurrentFn`,
  `Papers.arxiv_2207_04528.NominalBranchPoint.branchCurrentFn_sub_secondOrderApprox`:
  Global exact convexity lower bound and second-order Taylor remainder identity.
- `Papers.arxiv_2207_04528.NominalBranchPoint.psi`, `quadForm_le_psi_of_mem_box`,
  `ciaLower_le_branchCurrentFn`, `abs_secondOrderApprox_le_sound`,
  `branchCurrentFn_le_soundUpper_of_v0_le`:
  8-corner maximum $\psi_{ij}$ and sound lower/upper bounds on `(eq:T_exp)`.

## Source correspondence

- `bare_conf.tex` Section III, `(eq:T_exp)`–`(eq:l_lower)`:
  `NominalBranchPoint`, `jacobian`, `hessian`, `hessian_posSemidef`, `psi`,
  `ciaLower_le_branchCurrentFn`, `abs_secondOrderApprox_le_sound`,
  `branchCurrentFn_le_soundUpper_of_v0_le`.

## Formalization notes

See `Papers/arxiv_2207_04528/README.md` (`## Formalization Notes`, Item 1) for the symmetric
absolute-value bound in `abs_secondOrderApprox_le_sound`.
-/

namespace Papers.arxiv_2207_04528

open scoped Matrix BigOperators

public section

/-! ### Entrywise Positive/Negative Matrix and Vector Splittings -/

/-- Entrywise nonnegative part `M_+` of a real matrix `M`: `(M_+)_{ij} = max(M_{ij}, 0)`. -/
def posPartMatrix {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (M i j) 0

/-- Entrywise nonpositive part `M_-` of a real matrix `M`: `(M_-)_{ij} = min(M_{ij}, 0)`. -/
def negPartMatrix {m n : Type*} (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ min (M i j) 0

@[simp]
theorem posPartMatrix_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    posPartMatrix M i j = max (M i j) 0 := by rfl

@[simp]
theorem negPartMatrix_apply {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    negPartMatrix M i j = min (M i j) 0 := by rfl

/-- Every entry of `posPartMatrix M` is nonnegative. -/
theorem posPartMatrix_nonneg {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ posPartMatrix M i j := by rw [posPartMatrix_apply]; exact le_max_right _ _

/-- Every entry of `negPartMatrix M` is nonpositive. -/
theorem negPartMatrix_nonpos {m n : Type*} (M : Matrix m n ℝ) (i : m) (j : n) :
    negPartMatrix M i j ≤ 0 := by rw [negPartMatrix_apply]; exact min_le_right _ _

/-- Additive decomposition `M_+ + M_- = M` of a real matrix into nonnegative and nonpositive
parts. -/
theorem posPartMatrix_add_negPartMatrix {m n : Type*} (M : Matrix m n ℝ) :
    posPartMatrix M + negPartMatrix M = M := by
  ext i j
  simp only [Matrix.add_apply, posPartMatrix_apply, negPartMatrix_apply]
  exact (max_add_min (M i j) 0).trans (add_zero _)

/-- Entrywise nonnegative part `v_+` of a real vector `v`: `(v_+)_k = max(v_k, 0)`. -/
def posPartVec {ι : Type*} (v : ι → ℝ) : ι → ℝ := fun k ↦ max (v k) 0

/-- Entrywise nonpositive part `v_-` of a real vector `v`: `(v_-)_k = min(v_k, 0)`. -/
def negPartVec {ι : Type*} (v : ι → ℝ) : ι → ℝ := fun k ↦ min (v k) 0

@[simp]
theorem posPartVec_apply {ι : Type*} (v : ι → ℝ) (k : ι) :
    posPartVec v k = max (v k) 0 := by rfl

@[simp]
theorem negPartVec_apply {ι : Type*} (v : ι → ℝ) (k : ι) :
    negPartVec v k = min (v k) 0 := by rfl

/-- Every entry of `posPartVec v` is nonnegative. -/
theorem posPartVec_nonneg {ι : Type*} (v : ι → ℝ) (k : ι) : 0 ≤ posPartVec v k := by
  rw [posPartVec_apply]; exact le_max_right _ _

/-- Every entry of `negPartVec v` is nonpositive. -/
theorem negPartVec_nonpos {ι : Type*} (v : ι → ℝ) (k : ι) : negPartVec v k ≤ 0 := by
  rw [negPartVec_apply]; exact min_le_right _ _

/-- Additive decomposition `v_+ + v_- = v` of a real vector into nonnegative and nonpositive
parts. -/
theorem posPartVec_add_negPartVec {ι : Type*} (v : ι → ℝ) :
    posPartVec v + negPartVec v = v := by
  ext k
  simp only [Pi.add_apply, posPartVec_apply, negPartVec_apply]
  exact (max_add_min (v k) 0).trans (add_zero _)

/-- Interval monotonicity of a matrix-vector product `M *ᵥ u` under entrywise bounds
`uLb ≤ u ≤ uUb`: `M_+ uLb + M_- uUb ≤ M u ≤ M_+ uUb + M_- uLb`. -/
theorem mulVec_le_pos_neg_split {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {uLb u uUb : n → ℝ} (hlo : ∀ k, uLb k ≤ u k) (hhi : ∀ k, u k ≤ uUb k) (i : m) :
    (posPartMatrix M *ᵥ uLb + negPartMatrix M *ᵥ uUb) i ≤ (M *ᵥ u) i ∧
    (M *ᵥ u) i ≤ (posPartMatrix M *ᵥ uUb + negPartMatrix M *ᵥ uLb) i := by
  have hM : (M *ᵥ u) i = (posPartMatrix M *ᵥ u) i + (negPartMatrix M *ᵥ u) i := by
    have := congrFun (congrArg (· *ᵥ u) (posPartMatrix_add_negPartMatrix M).symm) i
    simpa [Matrix.add_mulVec, Pi.add_apply] using this
  rw [hM]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  constructor
  · refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hlo k) (posPartMatrix_nonneg M i k)
    · refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonpos_left (hhi k) (negPartMatrix_nonpos M i k)
  · refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hhi k) (posPartMatrix_nonneg M i k)
    · refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonpos_left (hlo k) (negPartMatrix_nonpos M i k)

/-- Interval monotonicity of a dot product `w ⬝ᵥ x` for `xLb ≤ x ≤ xUb`:
`w_+ ⬝ᵥ xLb + w_- ⬝ᵥ xUb ≤ w ⬝ᵥ x ≤ w_+ ⬝ᵥ xUb + w_- ⬝ᵥ xLb`. -/
theorem dotProduct_le_pos_neg_split {ι : Type*} [Fintype ι] (w : ι → ℝ)
    {xLb x xUb : ι → ℝ} (hlo : ∀ k, xLb k ≤ x k) (hhi : ∀ k, x k ≤ xUb k) :
    posPartVec w ⬝ᵥ xLb + negPartVec w ⬝ᵥ xUb ≤ w ⬝ᵥ x ∧
    w ⬝ᵥ x ≤ posPartVec w ⬝ᵥ xUb + negPartVec w ⬝ᵥ xLb := by
  have hw : w ⬝ᵥ x = posPartVec w ⬝ᵥ x + negPartVec w ⬝ᵥ x := by
    rw [← add_dotProduct, posPartVec_add_negPartVec]
  rw [hw]
  simp only [dotProduct]
  constructor
  · refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hlo k) (posPartVec_nonneg w k)
    · exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonpos_left (hhi k) (negPartVec_nonpos w k)
  · refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hhi k) (posPartVec_nonneg w k)
    · exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonpos_left (hlo k) (negPartVec_nonpos w k)

/-! ### Exact Second-Order Taylor Expansion and Positive Semidefiniteness of the Current Hessian -/

/-- Exact nonlinear squared branch current function `l(P, Q, v) = (P² + Q²) / v`. -/
noncomputable def branchCurrentFn (P Q v : ℝ) : ℝ :=
  (P ^ 2 + Q ^ 2) / v

theorem branchCurrentFn_def (P Q v : ℝ) :
    branchCurrentFn P Q v = (P ^ 2 + Q ^ 2) / v := by rfl

namespace NominalBranchPoint

variable (x0 : NominalBranchPoint)

/-- Nominal squared branch current `l⁰_{ij} = ((P⁰_{ij})² + (Q⁰_{ij})²) / v⁰_j`. -/
noncomputable def l0 : ℝ := branchCurrentFn x0.P0 x0.Q0 x0.v0

theorem l0_def : x0.l0 = (x0.P0 ^ 2 + x0.Q0 ^ 2) / x0.v0 := by rfl

/-- Nonnegativity of the nominal squared branch current `l⁰_{ij} ≥ 0`. -/
theorem l0_nonneg : 0 ≤ x0.l0 := by
  rw [l0_def]
  have hv := x0.v0_pos
  positivity

/-- Gradient `J_{ij} ∈ ℝ³` of `l(P, Q, v) = (P² + Q²) / v` at `x⁰_{ij}`:
`[2 P⁰ / v⁰, 2 Q⁰ / v⁰, -((P⁰)² + (Q⁰)²) / (v⁰)²]ᵀ`. -/
noncomputable def jacobian : Fin 3 → ℝ
  | 0 => 2 * x0.P0 / x0.v0
  | 1 => 2 * x0.Q0 / x0.v0
  | 2 => -(x0.P0 ^ 2 + x0.Q0 ^ 2) / x0.v0 ^ 2

@[simp]
theorem jacobian_zero : x0.jacobian 0 = 2 * x0.P0 / x0.v0 := by rfl

@[simp]
theorem jacobian_one : x0.jacobian 1 = 2 * x0.Q0 / x0.v0 := by rfl

@[simp]
theorem jacobian_two : x0.jacobian 2 = -(x0.P0 ^ 2 + x0.Q0 ^ 2) / x0.v0 ^ 2 := by rfl

/-- Hessian `H_{e,ij} ∈ ℝ^{3×3}` of `l(P, Q, v) = (P² + Q²) / v` at `x⁰_{ij}`:
the symmetric `3 × 3` second-derivative matrix of `(P² + Q²) / v` evaluated at `(P⁰, Q⁰, v⁰)`. -/
noncomputable def hessian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 2 / x0.v0
    | 0, 1 => 0
    | 0, 2 => -2 * x0.P0 / x0.v0 ^ 2
    | 1, 0 => 0
    | 1, 1 => 2 / x0.v0
    | 1, 2 => -2 * x0.Q0 / x0.v0 ^ 2
    | 2, 0 => -2 * x0.P0 / x0.v0 ^ 2
    | 2, 1 => -2 * x0.Q0 / x0.v0 ^ 2
    | 2, 2 => 2 * (x0.P0 ^ 2 + x0.Q0 ^ 2) / x0.v0 ^ 3

@[simp]
theorem hessian_apply (a b : Fin 3) :
    x0.hessian a b =
      match a, b with
      | 0, 0 => 2 / x0.v0
      | 0, 1 => 0
      | 0, 2 => -2 * x0.P0 / x0.v0 ^ 2
      | 1, 0 => 0
      | 1, 1 => 2 / x0.v0
      | 1, 2 => -2 * x0.Q0 / x0.v0 ^ 2
      | 2, 0 => -2 * x0.P0 / x0.v0 ^ 2
      | 2, 1 => -2 * x0.Q0 / x0.v0 ^ 2
      | 2, 2 => 2 * (x0.P0 ^ 2 + x0.Q0 ^ 2) / x0.v0 ^ 3 := by rfl

/-- Exact sum-of-squares formula for the Hessian quadratic form `δᵀ H_{e,ij} δ`:
`δᵀ H_{e,ij} δ = (2 / v⁰) ((δ₀ - (P⁰/v⁰) δ₂)² + (δ₁ - (Q⁰/v⁰) δ₂)²)`. -/
theorem quadForm_eq_sum_sq (δ : Fin 3 → ℝ) :
    δ ⬝ᵥ (x0.hessian *ᵥ δ) =
      (2 / x0.v0) *
        ((δ 0 - (x0.P0 / x0.v0) * δ 2) ^ 2 + (δ 1 - (x0.Q0 / x0.v0) * δ 2) ^ 2) := by
  have hv : x0.v0 ≠ 0 := ne_of_gt x0.v0_pos
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hessian_apply]
  field_simp [hv]
  ring

/-- Nonnegativity of the Hessian quadratic form `0 ≤ δᵀ H_{e,ij} δ` for every `δ ∈ ℝ³`. -/
theorem quadForm_nonneg (δ : Fin 3 → ℝ) : 0 ≤ δ ⬝ᵥ (x0.hessian *ᵥ δ) := by
  rw [x0.quadForm_eq_sum_sq]
  have hv := x0.v0_pos
  positivity

/-- The Hessian `H_{e,ij}` is symmetric (Hermitian over `ℝ`). -/
theorem hessian_isHermitian : x0.hessian.IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hessian_apply]

/-- The Hessian `H_{e,ij}` of `(P² + Q²) / v` at any positive-voltage operating point is positive
semidefinite. -/
theorem hessian_posSemidef : x0.hessian.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨x0.hessian_isHermitian, fun δ ↦ ?_⟩
  simpa [star_trivial] using x0.quadForm_nonneg δ

/-- The quadratic form `δ ↦ δᵀ H_{e,ij} δ` is convex on `ℝ³`. -/
theorem convexOn_quadForm : ConvexOn ℝ Set.univ (fun δ : Fin 3 → ℝ ↦ δ ⬝ᵥ (x0.hessian *ᵥ δ)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hsym : ∀ x y : Fin 3 → ℝ, x ⬝ᵥ (x0.hessian *ᵥ y) = y ⬝ᵥ (x0.hessian *ᵥ x) := by
    intro x y
    calc x ⬝ᵥ (x0.hessian *ᵥ y)
        = (x0.hessianᵀ *ᵥ x) ⬝ᵥ y := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (x0.hessian *ᵥ x) ⬝ᵥ y := by
          rw [show x0.hessianᵀ = x0.hessian from x0.hessian_isHermitian.eq]
      _ = y ⬝ᵥ (x0.hessian *ᵥ x) := dotProduct_comm _ _
  have hdiff :
      a * (u ⬝ᵥ (x0.hessian *ᵥ u)) + b * (v ⬝ᵥ (x0.hessian *ᵥ v)) -
        (a • u + b • v) ⬝ᵥ (x0.hessian *ᵥ (a • u + b • v)) =
      a * b * ((u - v) ⬝ᵥ (x0.hessian *ᵥ (u - v))) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym v u]
    have ha1 : a * (1 - a) = a * b := by nlinarith
    have hb1 : b * (1 - b) = a * b := by nlinarith
    have h1 : a * (u ⬝ᵥ x0.hessian *ᵥ u) - a * (a * (u ⬝ᵥ x0.hessian *ᵥ u)) =
        a * b * (u ⬝ᵥ x0.hessian *ᵥ u) := by
      calc a * (u ⬝ᵥ x0.hessian *ᵥ u) - a * (a * (u ⬝ᵥ x0.hessian *ᵥ u))
          = (a * (1 - a)) * (u ⬝ᵥ x0.hessian *ᵥ u) := by ring
        _ = a * b * (u ⬝ᵥ x0.hessian *ᵥ u) := by rw [ha1]
    have h2 : b * (v ⬝ᵥ x0.hessian *ᵥ v) - b * (b * (v ⬝ᵥ x0.hessian *ᵥ v)) =
        a * b * (v ⬝ᵥ x0.hessian *ᵥ v) := by
      calc b * (v ⬝ᵥ x0.hessian *ᵥ v) - b * (b * (v ⬝ᵥ x0.hessian *ᵥ v))
          = (b * (1 - b)) * (v ⬝ᵥ x0.hessian *ᵥ v) := by ring
        _ = a * b * (v ⬝ᵥ x0.hessian *ᵥ v) := by rw [hb1]
    linarith
  have hnn : 0 ≤ a * b * ((u - v) ⬝ᵥ (x0.hessian *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ha hb) (x0.quadForm_nonneg (u - v))
  have hle : (a • u + b • v) ⬝ᵥ (x0.hessian *ᵥ (a • u + b • v)) ≤
      a * (u ⬝ᵥ (x0.hessian *ᵥ u)) + b * (v ⬝ᵥ (x0.hessian *ᵥ v)) := by
    linarith
  simpa [smul_eq_mul] using hle

/-- Deviation vector `δ_{ij}(P, Q, v) = [P - P⁰, Q - Q⁰, v - v⁰]ᵀ` around `x⁰_{ij}`. -/
def delta (P Q v : ℝ) : Fin 3 → ℝ
  | 0 => P - x0.P0
  | 1 => Q - x0.Q0
  | 2 => v - x0.v0

@[simp] theorem delta_zero (P Q v : ℝ) : x0.delta P Q v 0 = P - x0.P0 := by rfl
@[simp] theorem delta_one (P Q v : ℝ) : x0.delta P Q v 1 = Q - x0.Q0 := by rfl
@[simp] theorem delta_two (P Q v : ℝ) : x0.delta P Q v 2 = v - x0.v0 := by rfl

/-- Second-order Taylor polynomial `l⁰_{ij} + J_{ij}ᵀ δ_{ij} + (1/2) δ_{ij}ᵀ H_{e,ij} δ_{ij}` of
`l(P, Q, v) = (P² + Q²) / v` around `x⁰_{ij}`. -/
noncomputable def secondOrderApprox (δ : Fin 3 → ℝ) : ℝ :=
  x0.l0 + x0.jacobian ⬝ᵥ δ + (1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ))

theorem secondOrderApprox_def (δ : Fin 3 → ℝ) :
    x0.secondOrderApprox δ =
      x0.l0 + x0.jacobian ⬝ᵥ δ + (1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ)) := by rfl

/-- Exact global convexity identity for `l(P, Q, v) = (P² + Q²) / v` on `v > 0`:
`l(P, Q, v) - (l⁰ + Jᵀ δ) = (1/v) ((δ₀ - (P⁰/v⁰) δ₂)² + (δ₁ - (Q⁰/v⁰) δ₂)²) ≥ 0`. -/
theorem exact_sub_firstOrder_eq (P Q v : ℝ) (hv : 0 < v) :
    branchCurrentFn P Q v - (x0.l0 + x0.jacobian ⬝ᵥ x0.delta P Q v) =
      ((P - x0.P0 - (x0.P0 / x0.v0) * (v - x0.v0)) ^ 2 +
       (Q - x0.Q0 - (x0.Q0 / x0.v0) * (v - x0.v0)) ^ 2) / v := by
  have hv0 : x0.v0 ≠ 0 := ne_of_gt x0.v0_pos
  have hvne : v ≠ 0 := ne_of_gt hv
  rw [branchCurrentFn_def, l0_def]
  simp only [dotProduct, Fin.sum_univ_three, jacobian_zero, jacobian_one, jacobian_two,
    delta_zero, delta_one, delta_two]
  field_simp [hv0, hvne]
  ring

/-- Global exact first-order lower bound: for every `v > 0`, `l⁰ + Jᵀ δ ≤ (P² + Q²) / v`. -/
theorem firstOrder_le_branchCurrentFn (P Q v : ℝ) (hv : 0 < v) :
    x0.l0 + x0.jacobian ⬝ᵥ x0.delta P Q v ≤ branchCurrentFn P Q v := by
  have h := x0.exact_sub_firstOrder_eq P Q v hv
  have hnn : 0 ≤ ((P - x0.P0 - (x0.P0 / x0.v0) * (v - x0.v0)) ^ 2 +
      (Q - x0.Q0 - (x0.Q0 / x0.v0) * (v - x0.v0)) ^ 2) / v := by
    positivity
  linarith

/-- Exact cubic remainder identity between the second-order Taylor polynomial and `(P² + Q²) / v`:
`l(P, Q, v) - secondOrderApprox(δ) = ((v⁰ - v) / v) · (1/2) δᵀ H_{e,ij} δ`. -/
theorem branchCurrentFn_sub_secondOrderApprox (P Q v : ℝ) (hv : 0 < v) :
    branchCurrentFn P Q v - x0.secondOrderApprox (x0.delta P Q v) =
      ((x0.v0 - v) / v) * ((1 / 2 : ℝ) * (x0.delta P Q v ⬝ᵥ (x0.hessian *ᵥ x0.delta P Q v))) := by
  have hv0 : x0.v0 ≠ 0 := ne_of_gt x0.v0_pos
  have hvne : v ≠ 0 := ne_of_gt hv
  rw [secondOrderApprox_def]
  have h1 := x0.exact_sub_firstOrder_eq P Q v hv
  have h2 := x0.quadForm_eq_sum_sq (x0.delta P Q v)
  simp only [delta_zero, delta_one, delta_two] at h2
  have hsub : branchCurrentFn P Q v - (x0.l0 + x0.jacobian ⬝ᵥ x0.delta P Q v +
      (1 / 2 : ℝ) * (x0.delta P Q v ⬝ᵥ (x0.hessian *ᵥ x0.delta P Q v))) =
      (branchCurrentFn P Q v - (x0.l0 + x0.jacobian ⬝ᵥ x0.delta P Q v)) -
      (1 / 2 : ℝ) * (x0.delta P Q v ⬝ᵥ (x0.hessian *ᵥ x0.delta P Q v)) := by ring
  rw [hsub, h1, h2]
  field_simp [hv0, hvne]

/-- Upper bound on the magnitude of the second-order Taylor polynomial: for any `δ ∈ ℝ³`,
`|secondOrderApprox δ| ≤ l⁰ + max(2 |Jᵀ δ|, |δᵀ H_e δ|)`. -/
theorem abs_secondOrderApprox_le (δ : Fin 3 → ℝ) :
    |x0.secondOrderApprox δ| ≤
      x0.l0 + max (2 * |x0.jacobian ⬝ᵥ δ|) |δ ⬝ᵥ (x0.hessian *ᵥ δ)| := by
  rw [secondOrderApprox_def]
  have htri : |x0.l0 + x0.jacobian ⬝ᵥ δ + (1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ))| ≤
      |x0.l0| + |x0.jacobian ⬝ᵥ δ| + |(1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ))| := by
    calc |x0.l0 + x0.jacobian ⬝ᵥ δ + (1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ))|
        ≤ |x0.l0 + x0.jacobian ⬝ᵥ δ| + |(1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ))| :=
          abs_add_le _ _
      _ ≤ |x0.l0| + |x0.jacobian ⬝ᵥ δ| + |(1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ))| :=
          add_le_add (abs_add_le _ _) le_rfl
  have hl0 : |x0.l0| = x0.l0 := abs_of_nonneg x0.l0_nonneg
  have hhalf : |(1 / 2 : ℝ) * (δ ⬝ᵥ (x0.hessian *ᵥ δ))| =
      (1 / 2 : ℝ) * |δ ⬝ᵥ (x0.hessian *ᵥ δ)| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have havg : |x0.jacobian ⬝ᵥ δ| + (1 / 2 : ℝ) * |δ ⬝ᵥ (x0.hessian *ᵥ δ)| ≤
      max (2 * |x0.jacobian ⬝ᵥ δ|) |δ ⬝ᵥ (x0.hessian *ᵥ δ)| := by
    rcases le_total (2 * |x0.jacobian ⬝ᵥ δ|) |δ ⬝ᵥ (x0.hessian *ᵥ δ)| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  linarith

/-- One of the `2³ = 8` corner combinations `δ^{+,-}` formed by selecting either the lower
bound `δ⁻ k` (`c k = false`) or the upper bound `δ⁺ k` (`c k = true`) in each of the 3
coordinates `(P, Q, v)`. -/
def cornerDelta (δLo δHi : Fin 3 → ℝ) (c : Fin 3 → Bool) : Fin 3 → ℝ :=
  fun k ↦ if c k then δHi k else δLo k

@[simp]
theorem cornerDelta_apply (δLo δHi : Fin 3 → ℝ) (c : Fin 3 → Bool) (k : Fin 3) :
    cornerDelta δLo δHi c k = if c k then δHi k else δLo k := by rfl

/-- The maximum `ψ_{ij} := max_{c ∈ {+,-}³} (δ_c)ᵀ H_{e,ij} (δ_c)` over all eight `(+, -)`
corner combinations of `δ_{ij}`. -/
noncomputable def psi (δLo δHi : Fin 3 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun c : Fin 3 → Bool ↦
    cornerDelta δLo δHi c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo δHi c)

theorem psi_def (δLo δHi : Fin 3 → ℝ) :
    x0.psi δLo δHi =
      Finset.univ.sup' Finset.univ_nonempty fun c : Fin 3 → Bool ↦
        cornerDelta δLo δHi c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo δHi c) := by rfl

/-- Every corner quadratic value `(δ_c)ᵀ H_{e,ij} (δ_c)` is bounded above by `ψ_{ij}`. -/
theorem quadForm_corner_le_psi (δLo δHi : Fin 3 → ℝ) (c : Fin 3 → Bool) :
    cornerDelta δLo δHi c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo δHi c) ≤ x0.psi δLo δHi := by
  rw [psi_def]
  exact Finset.le_sup' (f := fun c : Fin 3 → Bool ↦
    cornerDelta δLo δHi c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo δHi c)) (Finset.mem_univ c)

/-- Nonnegativity `0 ≤ ψ_{ij}` of the 8-corner maximum quadratic form. -/
theorem psi_nonneg (δLo δHi : Fin 3 → ℝ) : 0 ≤ x0.psi δLo δHi := by
  exact le_trans (x0.quadForm_nonneg _) (x0.quadForm_corner_le_psi δLo δHi (fun _ ↦ false))

/-- Because `δ ↦ δᵀ H_{e,ij} δ` is convex on `ℝ³`, its value at every point `δ` in the box
`[δ⁻, δ⁺]` is bounded above by the maximum `ψ_{ij}` over the eight box corners. -/
theorem quadForm_le_psi_of_mem_box {δLo δ δHi : Fin 3 → ℝ}
    (hlo : ∀ k, δLo k ≤ δ k) (hhi : ∀ k, δ k ≤ δHi k) :
    δ ⬝ᵥ (x0.hessian *ᵥ δ) ≤ x0.psi δLo δHi := by
  have hconv := x0.convexOn_quadForm
  have hstep : ∀ (y : Fin 3 → ℝ) (k : Fin 3),
      δLo k ≤ y k → y k ≤ δHi k →
      y ⬝ᵥ (x0.hessian *ᵥ y) ≤
        max (Function.update y k (δLo k) ⬝ᵥ (x0.hessian *ᵥ Function.update y k (δLo k)))
            (Function.update y k (δHi k) ⬝ᵥ (x0.hessian *ᵥ Function.update y k (δHi k))) := by
    intro y k hlk hhk
    by_cases heq : δLo k = δHi k
    · have hyk : y k = δLo k := le_antisymm (heq ▸ hhk) hlk
      have hupd : Function.update y k (δLo k) = y := by
        ext j; by_cases hj : j = k
        · subst hj; simp [hyk]
        · simp [hj]
      rw [hupd]; exact le_max_left _ _
    · have hlt : δLo k < δHi k := lt_of_le_of_ne (le_trans hlk hhk) heq
      set t : ℝ := (y k - δLo k) / (δHi k - δLo k)
      have hpos : 0 < δHi k - δLo k := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlk) (le_of_lt hpos)
      have ht1 : 0 ≤ 1 - t := by
        rw [sub_nonneg]
        exact (div_le_one hpos).mpr (sub_le_sub_right hhk _)
      have hcomb : (1 - t) • Function.update y k (δLo k) + t • Function.update y k (δHi k) = y := by
        ext j
        by_cases hj : j = k
        · subst hj
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, t]
          field_simp [ne_of_gt hpos]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hj]
          ring
      have hle := hconv.2 (Set.mem_univ (Function.update y k (δLo k)))
        (Set.mem_univ (Function.update y k (δHi k))) ht1 ht0 (by ring)
      rw [hcomb] at hle
      have hM : (1 - t) * (Function.update y k (δLo k) ⬝ᵥ
            (x0.hessian *ᵥ Function.update y k (δLo k))) +
          t * (Function.update y k (δHi k) ⬝ᵥ
            (x0.hessian *ᵥ Function.update y k (δHi k))) ≤
          max (Function.update y k (δLo k) ⬝ᵥ (x0.hessian *ᵥ Function.update y k (δLo k)))
              (Function.update y k (δHi k) ⬝ᵥ (x0.hessian *ᵥ Function.update y k (δHi k))) := by
        calc _ ≤ (1 - t) * max _ _ + t * max _ _ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
          _ = max _ _ := by ring
      simpa [smul_eq_mul] using le_trans hle hM
  have hcorner : ∀ (b0 b1 b2 : Bool) (z : Fin 3 → ℝ),
      z 0 = (if b0 then δHi 0 else δLo 0) →
      z 1 = (if b1 then δHi 1 else δLo 1) →
      z 2 = (if b2 then δHi 2 else δLo 2) →
      z ⬝ᵥ (x0.hessian *ᵥ z) ≤ x0.psi δLo δHi := by
    intro b0 b1 b2 z hz0 hz1 hz2
    let c : Fin 3 → Bool := fun k ↦ match k with | 0 => b0 | 1 => b1 | 2 => b2
    have hz : z = cornerDelta δLo δHi c := by
      ext k; fin_cases k <;> simp [cornerDelta_apply, c, hz0, hz1, hz2]
    rw [hz]
    exact x0.quadForm_corner_le_psi δLo δHi c
  have h1 : ∀ (y : Fin 3 → ℝ) (b0 : Bool),
      y 0 = (if b0 then δHi 0 else δLo 0) → δLo 1 ≤ y 1 → y 1 ≤ δHi 1 →
      δLo 2 ≤ y 2 → y 2 ≤ δHi 2 → y ⬝ᵥ (x0.hessian *ᵥ y) ≤ x0.psi δLo δHi := by
    intro y b0 hy0 h1l h1h h2l h2h
    refine le_trans (hstep y 1 h1l h1h) (max_le ?_ ?_)
    · refine le_trans (hstep _ 2 (by simpa using h2l) (by simpa using h2h)) (max_le ?_ ?_)
      · exact hcorner b0 false false _ (by simp [hy0]) (by simp) (by simp)
      · exact hcorner b0 false true _ (by simp [hy0]) (by simp) (by simp)
    · refine le_trans (hstep _ 2 (by simpa using h2l) (by simpa using h2h)) (max_le ?_ ?_)
      · exact hcorner b0 true false _ (by simp [hy0]) (by simp) (by simp)
      · exact hcorner b0 true true _ (by simp [hy0]) (by simp) (by simp)
  refine le_trans (hstep δ 0 (hlo 0) (hhi 0)) (max_le ?_ ?_)
  · exact h1 _ false (by simp) (by simpa using hlo 1) (by simpa using hhi 1)
      (by simpa using hlo 2) (by simpa using hhi 2)
  · exact h1 _ true (by simp) (by simpa using hlo 1) (by simpa using hhi 1)
      (by simpa using hlo 2) (by simpa using hhi 2)

/-- Sound interval lower bound on `l(P, Q, v)` for `(P, Q, v)` with `δ ∈ [δ⁻, δ⁺]` and `v > 0`:
`l⁰ + J₊ᵀ δ⁻ + J₋ᵀ δ⁺ ≤ (P² + Q²) / v`. -/
theorem ciaLower_le_branchCurrentFn {P Q v : ℝ} (hv : 0 < v)
    {δLo δHi : Fin 3 → ℝ}
    (hlo : ∀ k, δLo k ≤ x0.delta P Q v k) (hhi : ∀ k, x0.delta P Q v k ≤ δHi k) :
    x0.l0 + posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi ≤
      branchCurrentFn P Q v := by
  have h1 := x0.firstOrder_le_branchCurrentFn P Q v hv
  have h2 := (dotProduct_le_pos_neg_split x0.jacobian hlo hhi).1
  linarith

/-- Sound symmetric upper bound on `|secondOrderApprox δ|` across any box `δ ∈ [δ⁻, δ⁺]`,
bounding `|Jᵀ δ|` by `max(|J₊ᵀ δ⁺ + J₋ᵀ δ⁻|, |J₊ᵀ δ⁻ + J₋ᵀ δ⁺|)` and `δᵀ H_e δ` by `ψ_{ij}`. -/
theorem abs_secondOrderApprox_le_sound {δLo δ δHi : Fin 3 → ℝ}
    (hlo : ∀ k, δLo k ≤ δ k) (hhi : ∀ k, δ k ≤ δHi k) :
    |x0.secondOrderApprox δ| ≤
      x0.l0 + max
        (2 * max |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
                 |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi|)
        (x0.psi δLo δHi) := by
  have h1 := x0.abs_secondOrderApprox_le δ
  have hdot := dotProduct_le_pos_neg_split x0.jacobian hlo hhi
  have habs_dot : |x0.jacobian ⬝ᵥ δ| ≤
      max |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
          |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi| := by
    rw [abs_le]
    constructor
    · have hna := neg_abs_le (posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi)
      have hmr := le_max_right
        |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
        |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi|
      linarith [hdot.1]
    · have hla := le_abs_self (posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo)
      have hml := le_max_left
        |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
        |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi|
      linarith [hdot.2]
  have hquad : |δ ⬝ᵥ (x0.hessian *ᵥ δ)| ≤ x0.psi δLo δHi := by
    rw [abs_of_nonneg (x0.quadForm_nonneg δ)]
    exact x0.quadForm_le_psi_of_mem_box hlo hhi
  have hmax : max (2 * |x0.jacobian ⬝ᵥ δ|) |δ ⬝ᵥ (x0.hessian *ᵥ δ)| ≤
      max (2 * max |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
                   |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi|)
          (x0.psi δLo δHi) :=
    max_le_max (by linarith) hquad
  linarith

/-- On the overvoltage regime `v⁰ ≤ v`, the cubic Taylor remainder is nonpositive, so the
sound symmetric CIA upper bound rigorously bounds the exact nonlinear branch current
`l(P, Q, v) = (P² + Q²) / v` across any box `δ ∈ [δ⁻, δ⁺]`. -/
theorem branchCurrentFn_le_soundUpper_of_v0_le {P Q v : ℝ} (hv : x0.v0 ≤ v)
    {δLo δHi : Fin 3 → ℝ}
    (hlo : ∀ k, δLo k ≤ x0.delta P Q v k) (hhi : ∀ k, x0.delta P Q v k ≤ δHi k) :
    branchCurrentFn P Q v ≤
      x0.l0 + max
        (2 * max |posPartVec x0.jacobian ⬝ᵥ δHi + negPartVec x0.jacobian ⬝ᵥ δLo|
                 |posPartVec x0.jacobian ⬝ᵥ δLo + negPartVec x0.jacobian ⬝ᵥ δHi|)
        (x0.psi δLo δHi) := by
  have hv_pos : 0 < v := lt_of_lt_of_le x0.v0_pos hv
  have hrem := x0.branchCurrentFn_sub_secondOrderApprox P Q v hv_pos
  have hfac : (x0.v0 - v) / v ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (le_of_lt hv_pos)
  have hhalf : 0 ≤ (1 / 2 : ℝ) * (x0.delta P Q v ⬝ᵥ (x0.hessian *ᵥ x0.delta P Q v)) :=
    mul_nonneg (by norm_num) (x0.quadForm_nonneg _)
  have hprod : ((x0.v0 - v) / v) *
      ((1 / 2 : ℝ) * (x0.delta P Q v ⬝ᵥ (x0.hessian *ᵥ x0.delta P Q v))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hfac hhalf
  have hle : branchCurrentFn P Q v ≤ x0.secondOrderApprox (x0.delta P Q v) := by linarith
  exact le_trans hle (le_trans (le_abs_self _) (x0.abs_secondOrderApprox_le_sound hlo hhi))

@[simp]
theorem psi_zero : x0.psi 0 0 = 0 := by
  rw [psi_def]
  have h0 : ∀ c : Fin 3 → Bool,
      cornerDelta (0 : Fin 3 → ℝ) 0 c ⬝ᵥ (x0.hessian *ᵥ cornerDelta 0 0 c) = 0 := by
    intro c
    have hc0 : cornerDelta (0 : Fin 3 → ℝ) 0 c = 0 := by
      ext k; simp [cornerDelta_apply]
    simp [hc0]
  simp [h0]

/-- Joint convexity of the 8-corner quadratic maximum `(δ⁻, δ⁺) ↦ ψ_{ij}(δ⁻, δ⁺)`. -/
theorem psi_combo_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (δLo₁ δHi₁ δLo₂ δHi₂ : Fin 3 → ℝ) :
    x0.psi (a • δLo₁ + b • δLo₂) (a • δHi₁ + b • δHi₂) ≤
      a * x0.psi δLo₁ δHi₁ + b * x0.psi δLo₂ δHi₂ := by
  rw [psi_def, Finset.sup'_le_iff]
  intro c _
  have hcorner :
      cornerDelta (a • δLo₁ + b • δLo₂) (a • δHi₁ + b • δHi₂) c =
        a • cornerDelta δLo₁ δHi₁ c + b • cornerDelta δLo₂ δHi₂ c := by
    ext k
    simp only [cornerDelta_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  rw [hcorner]
  have hconv := x0.convexOn_quadForm.2
    (Set.mem_univ (cornerDelta δLo₁ δHi₁ c))
    (Set.mem_univ (cornerDelta δLo₂ δHi₂ c)) ha hb hab
  have h1 := x0.quadForm_corner_le_psi δLo₁ δHi₁ c
  have h2 := x0.quadForm_corner_le_psi δLo₂ δHi₂ c
  have hle : a * (cornerDelta δLo₁ δHi₁ c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo₁ δHi₁ c)) +
      b * (cornerDelta δLo₂ δHi₂ c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo₂ δHi₂ c)) ≤
      a * x0.psi δLo₁ δHi₁ + b * x0.psi δLo₂ δHi₂ :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hcomb : (a • cornerDelta δLo₁ δHi₁ c + b • cornerDelta δLo₂ δHi₂ c) ⬝ᵥ
      (x0.hessian *ᵥ (a • cornerDelta δLo₁ δHi₁ c + b • cornerDelta δLo₂ δHi₂ c)) ≤
      a * (cornerDelta δLo₁ δHi₁ c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo₁ δHi₁ c)) +
      b * (cornerDelta δLo₂ δHi₂ c ⬝ᵥ (x0.hessian *ᵥ cornerDelta δLo₂ δHi₂ c)) := by
    simpa [smul_eq_mul] using hconv
  exact le_trans hcomb hle

end NominalBranchPoint

end

end Papers.arxiv_2207_04528
