module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard von Stengel, "Zero-Sum Games and
   Linear Programming Duality", arXiv:2205.11196, https://arxiv.org/abs/2205.11196, DOI:
   https://doi.org/10.1287/moor.2022.0149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Linear Programming Duality and Zero-Sum Matrix Games: Definitions and Basic Properties

This module formalizes Section 2 of Bernhard von Stengel, *Zero-Sum Games and
Linear Programming Duality* (`arXiv:2205.11196`):

- **Inequality-form primal and dual linear programs**: primal maximization `(P)` (`max c ⬝ᵥ x`
  subject to `A *ᵥ x ≤ b`, `0 ≤ x`), dual minimization `(D)` (`min b ⬝ᵥ y` subject to `c ≤ Aᵀ *ᵥ y`,
  `0 ≤ y`), bridges to `LinearProgramming.IsIneqPrimalFeasible (-A) (-b)`, weak duality `(WD)`,
  optimality from zero duality gap, and strong LP duality (Theorem 1).
- **Two-player zero-sum matrix games**: mixed strategy simplices `Convexity.StdSimplex ℝ m` and
  `Convexity.StdSimplex ℝ n`, bilinear expected payoff `expectedPayoff A y x` bridged to
  `GameTheory.matrixBilinearPayoff A y x`, best-response row maximum identity `(Axi)`, min-max
  problem `(lpv)`, max-min problem `(lpu)`, saddle-point value characterization `(MM)`,
  unconditional existence of min-max and max-min optimal pairs via compactness (without assuming LP
  duality), von Neumann's minimax theorem (Theorem 2), payoff-shift invariance
  `(alpha)`, positive-payoff LP reduction `(lp1)`–`(lp2)`, and skew-symmetric zero-value games.

## Main declarations

- `Papers.arxiv_2205_11196.IsPrimalFeasible`, `Papers.arxiv_2205_11196.IsPrimalOptimal`,
  `Papers.arxiv_2205_11196.IsDualFeasible`, `Papers.arxiv_2205_11196.IsDualOptimal`,
  `Papers.arxiv_2205_11196.weak_duality`, `Papers.arxiv_2205_11196.lp_duality`.
- `Papers.arxiv_2205_11196.expectedPayoff`, `Papers.arxiv_2205_11196.IsMinMaxStrategy`,
  `Papers.arxiv_2205_11196.IsMaxMinStrategy`, `Papers.arxiv_2205_11196.IsGameValue`,
  `Papers.arxiv_2205_11196.IsSaddleStrategy`,
  `Papers.arxiv_2205_11196.exists_isMinMaxStrategy`,
  `Papers.arxiv_2205_11196.exists_isMaxMinStrategy`,
  `Papers.arxiv_2205_11196.minimax_theorem`,
  `Papers.arxiv_2205_11196.minMaxStrategy_of_pos_entries`,
  `Papers.arxiv_2205_11196.exists_saddleStrategy_zero_of_transpose_eq_neg`.

## Source correspondence

- `9bsum.tex` (`\label{s-state}`, equations `(\ref{P})`, `(\ref{D})`,
  `(\ref{WD})`, `(\ref{Y})`, `(\ref{X})`, `(\ref{Axi})`, `(\ref{lpv})`, `(\ref{lpu})`, `(\ref{MM})`,
  `(\ref{alpha})`, `(\ref{lp1})`, `(\ref{lp2})`, Theorem `\ref{t-lp}`, Theorem `\ref{t-mm}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_11196

/-! ### Primal and dual linear programs in inequality form -/

section PrimalLP

variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for `(P)`: `A *ᵥ x ≤ b` and `0 ≤ x`. -/
def IsPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  (∀ i, (A *ᵥ x) i ≤ b i) ∧ ∀ j, 0 ≤ x j

@[simp, grind =] lemma isPrimalFeasible_iff {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsPrimalFeasible A b x ↔ (∀ i, (A *ᵥ x) i ≤ b i) ∧ ∀ j, 0 ≤ x j := .rfl

/-- Primal optimality for `(P)`: `x` is primal feasible and maximizes `c ⬝ᵥ x`. -/
def IsPrimalOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) : Prop :=
  IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x

@[simp, grind =] lemma isPrimalOptimal_iff
    {A : Matrix m n R} {b : m → R} {c x : n → R} :
    IsPrimalOptimal A b c x ↔
      IsPrimalFeasible A b x ∧ ∀ x', IsPrimalFeasible A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x := .rfl

/-- Primal unboundedness for `(P)`: for every bound `M`, there is a primal feasible `x` with
`M < c ⬝ᵥ x`. -/
def IsPrimalUnbounded (A : Matrix m n R) (b : m → R) (c : n → R) : Prop :=
  ∀ M : R, ∃ x : n → R, IsPrimalFeasible A b x ∧ M < c ⬝ᵥ x

end PrimalLP

section DualLP

variable {m n R : Type*} [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for `(D)`: `c ≤ Aᵀ *ᵥ y` (equivalently `c ≤ y ᵥ* A`) and `0 ≤ y`.
-/
def IsDualFeasible (A : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  (∀ j, c j ≤ (Aᵀ *ᵥ y) j) ∧ ∀ i, 0 ≤ y i

@[simp, grind =] lemma isDualFeasible_iff {A : Matrix m n R} {c : n → R} {y : m → R} :
    IsDualFeasible A c y ↔ (∀ j, c j ≤ (Aᵀ *ᵥ y) j) ∧ ∀ i, 0 ≤ y i := .rfl

/-- Dual optimality for `(D)`: `y` is dual feasible and minimizes `b ⬝ᵥ y`. -/
def IsDualOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) : Prop :=
  IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y ≤ b ⬝ᵥ y'

@[simp, grind =] lemma isDualOptimal_iff
    {A : Matrix m n R} {b y : m → R} {c : n → R} :
    IsDualOptimal A b c y ↔
      IsDualFeasible A c y ∧ ∀ y', IsDualFeasible A c y' → b ⬝ᵥ y ≤ b ⬝ᵥ y' := .rfl

/-- Dual unboundedness for `(D)`: for every lower bound `M`, there is a dual feasible `y` with
`b ⬝ᵥ y < M`. -/
def IsDualUnbounded (A : Matrix m n R) (b : m → R) (c : n → R) : Prop :=
  ∀ M : R, ∃ y : m → R, IsDualFeasible A c y ∧ b ⬝ᵥ y < M

end DualLP

section LinearProgramBridges

variable {m n R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

lemma isPrimalFeasible_iff_isIneqPrimalFeasible [Fintype n]
    {A : Matrix m n R} {b : m → R} {x : n → R} :
    IsPrimalFeasible A b x ↔ LinearProgramming.IsIneqPrimalFeasible (-A) (-b) x := by
  simp [isPrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff, Matrix.neg_mulVec,
    Pi.neg_apply, neg_le_neg_iff]

lemma isDualFeasible_iff_isIneqDualFeasible [Fintype m]
    {A : Matrix m n R} {c : n → R} {y : m → R} :
    IsDualFeasible A c y ↔ LinearProgramming.IsIneqDualFeasible (-A) (-c) y := by
  simp [isDualFeasible_iff, LinearProgramming.isIneqDualFeasible_iff, Matrix.transpose_neg,
    Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]

lemma isPrimalOptimal_iff_isIneqPrimalOptimal [Fintype n]
    {A : Matrix m n R} {b : m → R} {c x : n → R} :
    IsPrimalOptimal A b c x ↔ LinearProgramming.IsIneqPrimalOptimal (-A) (-b) (-c) x := by
  rw [isPrimalOptimal_iff, LinearProgramming.isIneqPrimalOptimal_iff,
    isPrimalFeasible_iff_isIneqPrimalFeasible]
  simp [Matrix.neg_mulVec, Pi.neg_apply, neg_dotProduct]

lemma isDualOptimal_iff_isIneqDualOptimal [Fintype m]
    {A : Matrix m n R} {b y : m → R} {c : n → R} :
    IsDualOptimal A b c y ↔ LinearProgramming.IsIneqDualOptimal (-A) (-b) (-c) y := by
  rw [isDualOptimal_iff, LinearProgramming.isIneqDualOptimal_iff,
    isDualFeasible_iff_isIneqDualFeasible]
  simp [Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply, neg_dotProduct]

variable [Fintype m] [Fintype n]

/-- **Weak LP duality**: `c ⬝ᵥ x ≤ b ⬝ᵥ y` for any primal feasible `x` and dual
feasible `y`. -/
theorem weak_duality {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) :
    c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  have h := LinearProgramming.ineq_weak_duality
    (isPrimalFeasible_iff_isIneqPrimalFeasible.mp hx)
    (isDualFeasible_iff_isIneqDualFeasible.mp hy)
  simpa [neg_dotProduct] using h

/-- Equal objective values for feasible primal and dual solutions certify optimality. -/
theorem isPrimalOptimal_of_eq_dual {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) (heq : c ⬝ᵥ x = b ⬝ᵥ y) :
    IsPrimalOptimal A b c x :=
  ⟨hx, fun _ hx' ↦ (weak_duality (A := A) hx' hy).trans_eq heq.symm⟩

/-- Equal objective values for feasible primal and dual solutions certify dual optimality. -/
theorem isDualOptimal_of_eq_primal {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) (heq : c ⬝ᵥ x = b ⬝ᵥ y) :
    IsDualOptimal A b c y :=
  ⟨hy, fun _ hy' ↦ by rw [← heq]; exact weak_duality (A := A) hx hy'⟩

end LinearProgramBridges

section StrongLPDuality

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Theorem 1 (LP duality)**: if `(P)` and `(D)` are feasible, then there exist
feasible `x` and `y` with `c ⬝ᵥ x = b ⬝ᵥ y`, which are optimal solutions. -/
theorem lp_duality {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsPrimalFeasible A b x) (hD : ∃ y, IsDualFeasible A c y) :
    ∃ x y, IsPrimalFeasible A b x ∧ IsDualFeasible A c y ∧ c ⬝ᵥ x = b ⬝ᵥ y ∧
      IsPrimalOptimal A b c x ∧ IsDualOptimal A b c y := by
  have hP' : ∃ x, LinearProgramming.IsIneqPrimalFeasible (-A) (-b) x := by
    obtain ⟨x, hx⟩ := hP; exact ⟨x, isPrimalFeasible_iff_isIneqPrimalFeasible.mp hx⟩
  have hD' : ∃ y, LinearProgramming.IsIneqDualFeasible (-A) (-c) y := by
    obtain ⟨y, hy⟩ := hD; exact ⟨y, isDualFeasible_iff_isIneqDualFeasible.mp hy⟩
  obtain ⟨x, y, hxopt, hyopt, heq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP' hD'
  have hx := isPrimalOptimal_iff_isIneqPrimalOptimal.mpr hxopt
  have hy := isDualOptimal_iff_isIneqDualOptimal.mpr hyopt
  have hceq : c ⬝ᵥ x = b ⬝ᵥ y := by simpa [neg_dotProduct] using heq
  exact ⟨x, y, hx.1, hy.1, hceq, hx, hy⟩

end StrongLPDuality

/-! ### Zero-sum matrix games and von Neumann's minimax theorem -/

section GamePayoff

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Expected payoff `yᵀ A x` of row mixed strategy `y ∈ Δ(m)` and column mixed strategy
`x ∈ Δ(n)` in a zero-sum matrix game `A`, defined via `GameTheory.matrixBilinearPayoff`. -/
@[expose] noncomputable def expectedPayoff (A : Matrix m n ℝ)
    (y : Convexity.StdSimplex ℝ m) (x : Convexity.StdSimplex ℝ n) : ℝ :=
  GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) y x

@[simp, grind =] lemma expectedPayoff_apply (A : Matrix m n ℝ)
    (y : Convexity.StdSimplex ℝ m) (x : Convexity.StdSimplex ℝ n) :
    expectedPayoff A y x = ∑ i, ∑ j, y.weights i * A i j * x.weights j := rfl

lemma expectedPayoff_eq_dotProduct_mulVec (A : Matrix m n ℝ)
    (y : Convexity.StdSimplex ℝ m) (x : Convexity.StdSimplex ℝ n) :
    expectedPayoff A y x = (⇑y.weights) ⬝ᵥ (A *ᵥ ⇑x.weights) := by
  simp [expectedPayoff_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

lemma expectedPayoff_eq_vecMul_dotProduct (A : Matrix m n ℝ)
    (y : Convexity.StdSimplex ℝ m) (x : Convexity.StdSimplex ℝ n) :
    expectedPayoff A y x = ((⇑y.weights) ᵥ* A) ⬝ᵥ (⇑x.weights) := by
  rw [expectedPayoff_eq_dotProduct_mulVec, Matrix.dotProduct_mulVec]

/-- Best-response row payoff identity:
`sup_{y ∈ Δ(m)} yᵀ A x = max_i (A *ᵥ x)_i`. -/
theorem sSup_expectedPayoff_eq_sup'_mulVec [Nonempty m] (A : Matrix m n ℝ)
    (x : Convexity.StdSimplex ℝ n) :
    sSup ((fun y : Convexity.StdSimplex ℝ m ↦ expectedPayoff A y x) '' Set.univ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ ⇑x.weights) i) := by
  have hfun : (fun y : Convexity.StdSimplex ℝ m ↦ expectedPayoff A y x) =
      (fun y : Convexity.StdSimplex ℝ m ↦
        GameTheory.matrixBilinearPayoff (fun j i ↦ A i j) x y) := by
    ext y
    rw [expectedPayoff_apply, GameTheory.matrixBilinearPayoff_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, GameTheory.sSup_matrixBilinearPayoff_eq_sup']
  refine congrArg _ (funext fun i ↦ ?_)
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Best-response column cost identity:
`inf_{x ∈ Δ(n)} yᵀ A x = min_j (y ᵥ* A)_j`. -/
theorem sInf_expectedPayoff_eq_inf'_vecMul [Nonempty n] (A : Matrix m n ℝ)
    (y : Convexity.StdSimplex ℝ m) :
    sInf ((fun x : Convexity.StdSimplex ℝ n ↦ expectedPayoff A y x) '' Set.univ) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ((⇑y.weights) ᵥ* A) j) := by
  have hfun : (fun x : Convexity.StdSimplex ℝ n ↦ expectedPayoff A y x) =
      (fun x : Convexity.StdSimplex ℝ n ↦
        GameTheory.matrixBilinearPayoff (fun j i ↦ A i j) x y) := by
    ext x
    rw [expectedPayoff_apply, GameTheory.matrixBilinearPayoff_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, GameTheory.sInf_matrixBilinearPayoff_eq_inf']
  refine congrArg _ (funext fun j ↦ ?_)
  simp [Matrix.vecMul, dotProduct, mul_comm]

/-- Payoff shift identity: adding a constant `α` to every entry of `A` shifts
`expectedPayoff A y x` by `α`. -/
theorem expectedPayoff_add_const (A : Matrix m n ℝ) (α : ℝ)
    (y : Convexity.StdSimplex ℝ m) (x : Convexity.StdSimplex ℝ n) :
    expectedPayoff (A + Matrix.of fun _ _ ↦ α) y x = expectedPayoff A y x + α := by
  simp only [expectedPayoff_apply, Matrix.add_apply, Matrix.of_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
  have hconst : (∑ i : m, ∑ j : n, y.weights i * α * x.weights j) = α := by
    calc (∑ i : m, ∑ j : n, y.weights i * α * x.weights j)
        = ∑ i : m, y.weights i * α * ∑ j : n, x.weights j :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i : m, y.weights i) * α := by
            simp [x.total_of_fintype, ← Finset.sum_mul]
      _ = α := by rw [y.total_of_fintype, one_mul]
  linarith

end GamePayoff

section MinMaxStrategies

variable {m n : Type*}

/-- Optimal solution `(x, v)` to the min-max LP `(lpv)`: `A *ᵥ x ≤ 1 v` and `v` is minimal among
all `(x', v')` with `A *ᵥ x' ≤ 1 v'`. -/
def IsMinMaxStrategy [Fintype n] (A : Matrix m n ℝ) (x : Convexity.StdSimplex ℝ n) (v : ℝ) : Prop :=
  (∀ i, (A *ᵥ ⇑x.weights) i ≤ v) ∧
    ∀ (x' : Convexity.StdSimplex ℝ n) (v' : ℝ), (∀ i, (A *ᵥ ⇑x'.weights) i ≤ v') → v ≤ v'

@[simp, grind =] lemma isMinMaxStrategy_iff [Fintype n]
    {A : Matrix m n ℝ} {x : Convexity.StdSimplex ℝ n} {v : ℝ} :
    IsMinMaxStrategy A x v ↔ (∀ i, (A *ᵥ ⇑x.weights) i ≤ v) ∧
      ∀ (x' : Convexity.StdSimplex ℝ n) (v' : ℝ), (∀ i, (A *ᵥ ⇑x'.weights) i ≤ v') → v ≤ v' := .rfl

/-- Optimal solution `(y, u)` to the max-min LP `(lpu)`: `u 1ᵀ ≤ y ᵥ* A` and `u` is maximal among
all `(y', u')` with `u' 1ᵀ ≤ y' ᵥ* A`. -/
def IsMaxMinStrategy [Fintype m] (A : Matrix m n ℝ) (y : Convexity.StdSimplex ℝ m) (u : ℝ) : Prop :=
  (∀ j, u ≤ ((⇑y.weights) ᵥ* A) j) ∧
    ∀ (y' : Convexity.StdSimplex ℝ m) (u' : ℝ), (∀ j, u' ≤ ((⇑y'.weights) ᵥ* A) j) → u' ≤ u

@[simp, grind =] lemma isMaxMinStrategy_iff [Fintype m]
    {A : Matrix m n ℝ} {y : Convexity.StdSimplex ℝ m} {u : ℝ} :
    IsMaxMinStrategy A y u ↔ (∀ j, u ≤ ((⇑y.weights) ᵥ* A) j) ∧
      ∀ (y' : Convexity.StdSimplex ℝ m) (u' : ℝ), (∀ j, u' ≤ ((⇑y'.weights) ᵥ* A) j) → u' ≤ u :=
  .rfl

/-- Weak minimax inequality: any max-min value `u` is at most any min-max value `v`. -/
theorem maxMin_le_minMax [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {x : Convexity.StdSimplex ℝ n} {v : ℝ}
    {y : Convexity.StdSimplex ℝ m} {u : ℝ}
    (hx : IsMinMaxStrategy A x v) (hy : IsMaxMinStrategy A y u) : u ≤ v := by
  calc u = u * ∑ j : n, x.weights j := by rw [x.total_of_fintype, mul_one]
    _ = ∑ j : n, u * x.weights j := Finset.mul_sum _ _ _
    _ ≤ ∑ j : n, ((⇑y.weights) ᵥ* A) j * x.weights j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy.1 j) (x.weights_nonneg j)
    _ = (⇑y.weights) ⬝ᵥ (A *ᵥ ⇑x.weights) :=
        (Matrix.dotProduct_mulVec (⇑y.weights) A (⇑x.weights)).symm
    _ ≤ ∑ i : m, y.weights i * v :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.1 i) (y.weights_nonneg i)
    _ = (∑ i : m, y.weights i) * v := (Finset.sum_mul _ _ _).symm
    _ = v := by rw [y.total_of_fintype, one_mul]

/-- Uniqueness of the min-max value. -/
theorem IsMinMaxStrategy.value_eq [Fintype n] {A : Matrix m n ℝ} {x₁ x₂ : Convexity.StdSimplex ℝ n}
    {v₁ v₂ : ℝ} (h₁ : IsMinMaxStrategy A x₁ v₁) (h₂ : IsMinMaxStrategy A x₂ v₂) : v₁ = v₂ :=
  le_antisymm (h₁.2 x₂ v₂ h₂.1) (h₂.2 x₁ v₁ h₁.1)

/-- Uniqueness of the max-min value. -/
theorem IsMaxMinStrategy.value_eq [Fintype m] {A : Matrix m n ℝ} {y₁ y₂ : Convexity.StdSimplex ℝ m}
    {u₁ u₂ : ℝ} (h₁ : IsMaxMinStrategy A y₁ u₁) (h₂ : IsMaxMinStrategy A y₂ u₂) : u₁ = u₂ :=
  le_antisymm (h₂.2 y₁ u₁ h₁.1) (h₁.2 y₂ u₂ h₂.1)

/-- `v` is the game value of `A` if there exist a min-max strategy `x` with value `v` and a
max-min strategy `y` with value `v`. -/
def IsGameValue [Fintype m] [Fintype n] (A : Matrix m n ℝ) (v : ℝ) : Prop :=
  (∃ x : Convexity.StdSimplex ℝ n, IsMinMaxStrategy A x v) ∧
    ∃ y : Convexity.StdSimplex ℝ m, IsMaxMinStrategy A y v

@[simp, grind =] lemma isGameValue_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} {v : ℝ} :
    IsGameValue A v ↔ (∃ x : Convexity.StdSimplex ℝ n, IsMinMaxStrategy A x v) ∧
      ∃ y : Convexity.StdSimplex ℝ m, IsMaxMinStrategy A y v := .rfl

/-- Uniqueness of the game value. -/
theorem IsGameValue.unique [Fintype m] [Fintype n] {A : Matrix m n ℝ} {v₁ v₂ : ℝ}
    (h₁ : IsGameValue A v₁) (h₂ : IsGameValue A v₂) : v₁ = v₂ := by
  obtain ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ := h₁
  obtain ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ := h₂
  exact le_antisymm
    (maxMin_le_minMax (A := A) (u := v₁) (v := v₂) hx₂ hy₁)
    (maxMin_le_minMax (A := A) (u := v₂) (v := v₁) hx₁ hy₂)

/-- Saddle-point characterization: `(y, x)` is a saddle strategy pair with value `v`
iff `expectedPayoff A y' x ≤ v` for all `y'` and `v ≤ expectedPayoff A y x'` for all `x'`. -/
def IsSaddleStrategy [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (y : Convexity.StdSimplex ℝ m) (x : Convexity.StdSimplex ℝ n) (v : ℝ) : Prop :=
  (∀ y' : Convexity.StdSimplex ℝ m, expectedPayoff A y' x ≤ v) ∧
    ∀ x' : Convexity.StdSimplex ℝ n, v ≤ expectedPayoff A y x'

@[simp, grind =] lemma isSaddleStrategy_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {y : Convexity.StdSimplex ℝ m} {x : Convexity.StdSimplex ℝ n} {v : ℝ} :
    IsSaddleStrategy A y x v ↔
      (∀ y' : Convexity.StdSimplex ℝ m, expectedPayoff A y' x ≤ v) ∧
        ∀ x' : Convexity.StdSimplex ℝ n, v ≤ expectedPayoff A y x' := .rfl

theorem isSaddleStrategy_iff_isMinMax_and_isMaxMin [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {y : Convexity.StdSimplex ℝ m} {x : Convexity.StdSimplex ℝ n} {v : ℝ} :
    IsSaddleStrategy A y x v ↔ IsMinMaxStrategy A x v ∧ IsMaxMinStrategy A y v := by
  refine ⟨fun ⟨hy', hx'⟩ ↦ ⟨⟨fun i ↦ ?_, fun x' v' h' ↦ ?_⟩, ⟨fun j ↦ ?_, fun y' u' h' ↦ ?_⟩⟩,
    fun ⟨hx, hy⟩ ↦ ⟨fun y' ↦ ?_, fun x' ↦ ?_⟩⟩
  · simpa [expectedPayoff, GameTheory.matrixBilinearPayoff_single_left, Matrix.mulVec, dotProduct,
      mul_comm] using hy' (Convexity.StdSimplex.single i)
  · calc v ≤ expectedPayoff A y x' := hx' x'
      _ = (⇑y.weights) ⬝ᵥ (A *ᵥ ⇑x'.weights) := expectedPayoff_eq_dotProduct_mulVec A y x'
      _ ≤ ∑ i : m, y.weights i * v' :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h' i) (y.weights_nonneg i)
      _ = v' := by rw [← Finset.sum_mul, y.total_of_fintype, one_mul]
  · simpa [expectedPayoff, GameTheory.matrixBilinearPayoff_single_right, Matrix.vecMul, dotProduct,
      mul_comm] using hx' (Convexity.StdSimplex.single j)
  · calc u' = u' * ∑ j : n, x.weights j := by rw [x.total_of_fintype, mul_one]
      _ = ∑ j : n, u' * x.weights j := Finset.mul_sum _ _ _
      _ ≤ ((⇑y'.weights) ᵥ* A) ⬝ᵥ (⇑x.weights) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h' j) (x.weights_nonneg j)
      _ = expectedPayoff A y' x := (expectedPayoff_eq_vecMul_dotProduct A y' x).symm
      _ ≤ v := hy' y'
  · calc expectedPayoff A y' x
        = (⇑y'.weights) ⬝ᵥ (A *ᵥ ⇑x.weights) := expectedPayoff_eq_dotProduct_mulVec A y' x
      _ ≤ ∑ i : m, y'.weights i * v :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.1 i) (y'.weights_nonneg i)
      _ = v := by rw [← Finset.sum_mul, y'.total_of_fintype, one_mul]
  · calc v = ∑ j : n, v * x'.weights j := by
          rw [← Finset.mul_sum, x'.total_of_fintype, mul_one]
      _ ≤ ((⇑y.weights) ᵥ* A) ⬝ᵥ (⇑x'.weights) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy.1 j) (x'.weights_nonneg j)
      _ = expectedPayoff A y x' := (expectedPayoff_eq_vecMul_dotProduct A y x').symm

/-- Unconditional existence of an optimal min-max strategy `(x, v)` for `(lpv)` via compactness of
`Convexity.StdSimplex ℝ n` (independent of LP duality). -/
theorem exists_isMinMaxStrategy [Finite m] [Fintype n] [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) :
    ∃ (x : Convexity.StdSimplex ℝ n) (v : ℝ), IsMinMaxStrategy A x v := by
  let _ := Fintype.ofFinite m
  let f : Convexity.StdSimplex ℝ n → ℝ :=
    fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (A *ᵥ ⇑x.weights) i)
  have hf : Continuous f := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
    have hcoord : ∀ j : n, Continuous (fun x : Convexity.StdSimplex ℝ n ↦ x.weights j) := fun j ↦
      (continuous_apply j).comp (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ n).continuous
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  obtain ⟨x, _, hxmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  refine ⟨x, f x, fun i ↦ Finset.le_sup' (fun i' ↦ (A *ᵥ ⇑x.weights) i') (Finset.mem_univ i), ?_⟩
  intro x' v' h'
  exact (hxmin (Set.mem_univ x')).trans (Finset.sup'_le _ _ fun i _ ↦ h' i)

/-- Unconditional existence of an optimal max-min strategy `(y, u)` for `(lpu)` via compactness of
`Convexity.StdSimplex ℝ m` (independent of LP duality). -/
theorem exists_isMaxMinStrategy [Fintype m] [Finite n] [Nonempty m] [Nonempty n]
    (A : Matrix m n ℝ) :
    ∃ (y : Convexity.StdSimplex ℝ m) (u : ℝ), IsMaxMinStrategy A y u := by
  let _ := Fintype.ofFinite n
  let g : Convexity.StdSimplex ℝ m → ℝ :=
    fun y ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ((⇑y.weights) ᵥ* A) j)
  have hg : Continuous g := by
    refine Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ ?_
    have hcoord : ∀ i : m, Continuous (fun y : Convexity.StdSimplex ℝ m ↦ y.weights i) := fun i ↦
      (continuous_apply i).comp (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ m).continuous
    simp only [Matrix.vecMul, dotProduct]
    fun_prop
  obtain ⟨y, _, hymax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  refine ⟨y, g y, fun j ↦ Finset.inf'_le (fun j' ↦ ((⇑y.weights) ᵥ* A) j') (Finset.mem_univ j), ?_⟩
  intro y' u' h'
  exact (Finset.le_inf' _ _ fun j _ ↦ h' j).trans (hymax (Set.mem_univ y'))

/-- **Theorem 2 (The minimax theorem)**: for optimal `(x, v)` of `(lpv)` and
`(y, u)` of `(lpu)`, `u = v` is the value of the game, `x` is a min-max strategy, and `y` is a
max-min strategy. -/
theorem minimax_theorem [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] (A : Matrix m n ℝ) :
    ∃ v : ℝ, IsGameValue A v ∧
      ∀ {x : Convexity.StdSimplex ℝ n} {v' : ℝ} {y : Convexity.StdSimplex ℝ m} {u' : ℝ},
        IsMinMaxStrategy A x v' → IsMaxMinStrategy A y u' →
          u' = v ∧ v' = v ∧ IsSaddleStrategy A y x v := by
  obtain ⟨x₀, y₀, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff
    (fun j i ↦ A i j)
  have hcomm : ∀ (y : Convexity.StdSimplex ℝ m) (x : Convexity.StdSimplex ℝ n),
      GameTheory.matrixBilinearPayoff (fun j i ↦ A i j) x y = expectedPayoff A y x := by
    intro y x
    rw [GameTheory.matrixBilinearPayoff_apply, expectedPayoff_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let v : ℝ := expectedPayoff A y₀ x₀
  have hxy₀ : IsSaddleStrategy A y₀ x₀ v :=
    ⟨fun y' ↦ by
      simpa [hcomm, v] using hsaddle x₀ (Set.mem_univ x₀) y' (Set.mem_univ y'),
     fun x' ↦ by
      simpa [hcomm, v] using hsaddle x' (Set.mem_univ x') y₀ (Set.mem_univ y₀)⟩
  obtain ⟨hx₀, hy₀⟩ := isSaddleStrategy_iff_isMinMax_and_isMaxMin.mp hxy₀
  refine ⟨v, ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩, ?_⟩
  intro x v' y u' hx hy
  have hv' : v' = v := hx.value_eq hx₀
  have hu' : u' = v := hy.value_eq hy₀
  refine ⟨hu', hv', isSaddleStrategy_iff_isMinMax_and_isMaxMin.mpr ⟨hv' ▸ hx, hu' ▸ hy⟩⟩

/-- Positive-payoff LP reduction (`\label{lp1}`–`\label{lp2}`): if `A` has strictly positive entries
and `x`, `y` are optimal solutions to `max 1 ⬝ᵥ x` s.t. `A *ᵥ x ≤ 1, 0 ≤ x` and `min 1 ⬝ᵥ y` s.t.
`1 ≤ Aᵀ *ᵥ y, 0 ≤ y`, then scaling by `v = (∑ j, x j)⁻¹ = (∑ i, y i)⁻¹` gives min-max and max-min
strategies with game value `v > 0`. -/
theorem minMaxStrategy_of_pos_entries [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 < A i j)
    {x : n → ℝ} {y : m → ℝ}
    (hx : IsPrimalOptimal A (fun _ ↦ 1) (fun _ ↦ 1) x)
    (hy : IsDualOptimal A (fun _ ↦ 1) (fun _ ↦ 1) y) :
    let v : ℝ := (∑ j, x j)⁻¹
    0 < v ∧ (∑ j, x j) = (∑ i, y i) ∧
      ∃ (xs : Convexity.StdSimplex ℝ n) (ys : Convexity.StdSimplex ℝ m),
        (∀ j, xs.weights j = x j * v) ∧ (∀ i, ys.weights i = y i * v) ∧
        IsMinMaxStrategy A xs v ∧ IsMaxMinStrategy A ys v := by
  have hy_sum_pos : 0 < ∑ i : m, y i := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have h1 := hy.1.1 j₀
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h1
    by_contra hle; push Not at hle
    have hsum0 : ∑ i : m, y i = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hy.1.2 i)
    have hy0 : ∀ i : m, y i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hy.1.2 i').mp hsum0 i (Finset.mem_univ i)
    simp only [hy0, mul_zero, Finset.sum_const_zero] at h1
    linarith
  have hsum_eq : (∑ j : n, x j) = (∑ i : m, y i) := by
    obtain ⟨x', y', _, _, heq, hx', hy'⟩ := lp_duality ⟨x, hx.1⟩ ⟨y, hy.1⟩
    have h1 : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ x = (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ x' :=
      le_antisymm (hx'.2 x hx.1) (hx.2 x' hx'.1)
    have h2 : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ y = (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ y' :=
      le_antisymm (hy.2 y' hy'.1) (hy'.2 y hy.1)
    simpa [dotProduct] using h1.trans (heq.trans h2.symm)
  have hx_sum_pos : 0 < ∑ j : n, x j := hsum_eq ▸ hy_sum_pos
  set v : ℝ := (∑ j : n, x j)⁻¹
  have hv_pos : 0 < v := inv_pos.mpr hx_sum_pos
  let xs : Convexity.StdSimplex ℝ n :=
    ⟨Finsupp.equivFunOnFinite.symm (fun j ↦ x j * v),
      fun j ↦ mul_nonneg (hx.1.2 j) hv_pos.le, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [← Finset.sum_mul, v, mul_inv_cancel₀ hx_sum_pos.ne']⟩
  let ys : Convexity.StdSimplex ℝ m :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ y i * v),
      fun i ↦ mul_nonneg (hy.1.2 i) hv_pos.le, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp [← Finset.sum_mul, v, ← hsum_eq, mul_inv_cancel₀ hx_sum_pos.ne']⟩
  have hxs_w : ∀ j, xs.weights j = x j * v := fun _ ↦ rfl
  have hys_w : ∀ i, ys.weights i = y i * v := fun _ ↦ rfl
  have hxs_mm : IsMinMaxStrategy A xs v := by
    refine ⟨fun i ↦ ?_, fun x' v' h' ↦ ?_⟩
    · have hi : (A *ᵥ ⇑xs.weights) i = (A *ᵥ x) i * v := by
        simp [Matrix.mulVec, dotProduct, hxs_w, ← mul_assoc, ← Finset.sum_mul]
      rw [hi]
      calc (A *ᵥ x) i * v ≤ 1 * v := mul_le_mul_of_nonneg_right (hx.1.1 i) hv_pos.le
        _ = v := one_mul v
    · have hv'_pos : 0 < v' := by
        obtain ⟨i₀⟩ := ‹Nonempty m›
        have hminA : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ A i₀ j) :=
          (Finset.lt_inf'_iff _).mpr fun j _ ↦ hA i₀ j
        calc 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ A i₀ j) * 1 := by linarith
          _ = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ A i₀ j) * ∑ j, x'.weights j := by
              rw [x'.total_of_fintype]
          _ ≤ ∑ j, A i₀ j * x'.weights j := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right
                  (Finset.inf'_le _ (Finset.mem_univ j)) (x'.weights_nonneg j)
          _ ≤ v' := h' i₀
      have hfeas' : IsPrimalFeasible A (fun _ ↦ 1) (fun j ↦ x'.weights j * v'⁻¹) := by
        refine ⟨fun i ↦ ?_, fun j ↦ mul_nonneg (x'.weights_nonneg j) (inv_nonneg.mpr hv'_pos.le)⟩
        have hi : (A *ᵥ fun j ↦ x'.weights j * v'⁻¹) i = (A *ᵥ ⇑x'.weights) i * v'⁻¹ := by
          simp [Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul]
        rw [hi]
        exact (mul_inv_le_iff₀ hv'_pos).mpr (by simpa using h' i)
      have hsum' : ∑ j, x'.weights j * v'⁻¹ ≤ ∑ j, x j := by
        simpa [dotProduct] using hx.2 _ hfeas'
      rw [← Finset.sum_mul, x'.total_of_fintype, one_mul] at hsum'
      calc v = (∑ j, x j)⁻¹ := rfl
        _ ≤ (v'⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hv'_pos) hsum'
        _ = v' := inv_inv v'
  have hys_mm : IsMaxMinStrategy A ys v := by
    refine ⟨fun j ↦ ?_, fun y' u' h' ↦ ?_⟩
    · have hj : ((⇑ys.weights) ᵥ* A) j = (Aᵀ *ᵥ y) j * v := by
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hys_w, mul_comm, ← mul_assoc,
          ← Finset.sum_mul]
      rw [hj]
      calc v = 1 * v := (one_mul v).symm
        _ ≤ (Aᵀ *ᵥ y) j * v := mul_le_mul_of_nonneg_right (hy.1.1 j) hv_pos.le
    · by_cases hu'_pos : 0 < u'
      · have hfeas' : IsDualFeasible A (fun _ ↦ 1) (fun i ↦ y'.weights i * u'⁻¹) := by
          refine ⟨fun j ↦ ?_, fun i ↦ mul_nonneg (y'.weights_nonneg i) (inv_nonneg.mpr hu'_pos.le)⟩
          have hj : (Aᵀ *ᵥ fun i ↦ y'.weights i * u'⁻¹) j = ((⇑y'.weights) ᵥ* A) j * u'⁻¹ := by
            simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hj]
          exact (le_mul_inv_iff₀ hu'_pos).mpr (by simpa using h' j)
        have hsum' : ∑ i, y i ≤ ∑ i, y'.weights i * u'⁻¹ := by
          simpa [dotProduct] using hy.2 _ hfeas'
        rw [← Finset.sum_mul, y'.total_of_fintype, one_mul] at hsum'
        have hy_sum_pos' : 0 < ∑ i, y i := hsum_eq ▸ hx_sum_pos
        calc u' = (u'⁻¹)⁻¹ := (inv_inv u').symm
          _ ≤ (∑ i, y i)⁻¹ := inv_anti₀ hy_sum_pos' hsum'
          _ = v := by simp [v, hsum_eq]
      · push Not at hu'_pos
        exact hu'_pos.trans hv_pos.le
  exact ⟨hv_pos, hsum_eq, xs, ys, hxs_w, hys_w, hxs_mm, hys_mm⟩

/-- Skew-symmetric zero-sum games `Bᵀ = -B` have game value `0` and a symmetric saddle strategy
`z` (`B *ᵥ z ≤ 0`). -/
theorem exists_saddleStrategy_zero_of_transpose_eq_neg [Fintype m] [Nonempty m]
    {B : Matrix m m ℝ} (hB : Bᵀ = -B) :
    ∃ z : Convexity.StdSimplex ℝ m, IsSaddleStrategy B z z 0 ∧ B *ᵥ ⇑z.weights ≤ 0 := by
  obtain ⟨v, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, _⟩ := minimax_theorem B
  have hy_mm : IsMinMaxStrategy B y (-v) := by
    refine ⟨fun i ↦ ?_, fun x' v' h' ↦ ?_⟩
    · have hrow := congrFun (congrArg (· *ᵥ ⇑y.weights) hB) i
      simp only [Matrix.mulVec_transpose, Matrix.neg_mulVec, Pi.neg_apply] at hrow
      linarith [hy.1 i]
    · have h'y : ∀ j, (-v') ≤ ((⇑x'.weights) ᵥ* B) j := fun j ↦ by
        have hcol := congrFun (congrArg (· *ᵥ ⇑x'.weights) hB) j
        simp only [Matrix.mulVec_transpose, Matrix.neg_mulVec, Pi.neg_apply] at hcol
        linarith [h' j]
      linarith [hy.2 x' (-v') h'y]
  have hv0 : v = 0 := by
    have hvneg : -v = v := hy_mm.value_eq hx
    linarith
  rw [hv0] at hx hy
  have hzz : IsSaddleStrategy B x x 0 :=
    isSaddleStrategy_iff_isMinMax_and_isMaxMin.mpr ⟨hx, by
      refine ⟨fun j ↦ ?_, fun y' u' h' ↦ ?_⟩
      · have hcol := congrFun (congrArg (· *ᵥ ⇑x.weights) hB) j
        simp only [Matrix.mulVec_transpose, Matrix.neg_mulVec, Pi.neg_apply] at hcol
        linarith [hx.1 j]
      · have h'x : ∀ i, (B *ᵥ ⇑y'.weights) i ≤ -u' := fun i ↦ by
          have hrow := congrFun (congrArg (· *ᵥ ⇑y'.weights) hB) i
          simp only [Matrix.mulVec_transpose, Matrix.neg_mulVec, Pi.neg_apply] at hrow
          linarith [h' i]
        linarith [hx.2 y' (-u') h'x]⟩
  exact ⟨x, hzz, hx.1⟩

end MinMaxStrategies

end Papers.arxiv_2205_11196
