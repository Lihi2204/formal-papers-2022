module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Ma, Jinlong Lei, Peng Yi, Jie Chen,
   "Distributed coordination for seeking the optimal Nash equilibrium of aggregative games",
   arXiv:2205.06979, https://arxiv.org/abs/2205.06979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06979.Assumptions

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Distributed Coordination Algorithm and One-Step Error Matrix Recursion

Formalization of Algorithm 1, Lemma 1 (dynamic average tracking invariants), and Proposition 2
(one-step error matrix recursion) of Ma, Lei, Yi, and Chen,
"Distributed coordination for seeking the optimal Nash equilibrium of aggregative games",
arXiv:2205.06979, under standard Lean axioms.

## Main declarations

- **Algorithm 1 state and dynamics**: `AlgState`, `algInit`, `algStep`, `algIterates`,
  `algIterates_x_succ`, `algIterates_v_succ`, `algIterates_y_succ`, and average tracking invariants
  `avgVec_v_eq_avgVec_x`, `avgVec_y_eq_avgVec_grad2`.
- **Error metrics and one-step matrix recursion**: `errorVec`, `driftGamma`, `eulerContract`,
  `gainHSharp`, `gainHWith`, `biasVec`, `norm_sub_smul_le_of_stronglyMonotone_of_lipschitz`,
  `sqrt_euler_le_one_sub`, `errorVec_succ_le_sharp`, and `errorVec_succ_le`.

## Source correspondence

Anchored to `equilibrium0407.tex`:
- Algorithm 1 (Eqs. (3)–(5), `equilibrium0407.tex:454`): `AlgState`, `algInit`, `algStep`,
  `algIterates`.
- Lemma 1 (`equilibrium0407.tex:471`): `avgVec_v_eq_avgVec_x`, `avgVec_y_eq_avgVec_grad2`.
- Proposition 2 (`\Delta_{k+1} \le H_k \Delta_k + h_k`, `equilibrium0407.tex:520`): `errorVec`,
  `gainHSharp`, `gainHWith`, `biasVec`, `errorVec_succ_le_sharp`, `errorVec_succ_le`.
-/

public section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2205_06979

/-! ### 1. Algorithm 1 State, Iteration, and Average Tracking (Lemma 1) -/

section Algorithm

/-- State of Algorithm 1 at iteration `k`: primal profile `x`, aggregate tracker `v`, and
social-gradient tracker `y`. -/
structure AlgState (N m : ℕ) where
  /-- Joint primal strategy profile $\mathbf{x}^k$. -/
  x : ProfileSpace N m
  /-- Local aggregate strategy tracker $\mathbf{v}^k$. -/
  v : ProfileSpace N m
  /-- Local social-gradient tracker $\mathbf{y}^k$. -/
  y : ProfileSpace N m

attribute [nolint defsWithUnderscore] AlgState.x AlgState.v AlgState.y

/-- Initialization of Algorithm 1 from initial strategy profile `x₀`:
$v^0 = x^0$ and $y^0 = \nabla_2 g(x^0, v^0)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def algInit {N m : ℕ}
    (g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (x₀ : ProfileSpace N m) : AlgState N m where
  x := x₀
  v := x₀
  y := stackPartialGrad2 g x₀ x₀

/-- Definitional unfolding of `algInit`. -/
theorem algInit_def {N m : ℕ} (g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (x₀ : ProfileSpace N m) :
    algInit g x₀ = ⟨x₀, x₀, stackPartialGrad2 g x₀ x₀⟩ := rfl

/-- One iteration of Algorithm 1 (Eqs. (3)–(5), `equilibrium0407.tex:454`) with weight matrix `W`
and stepsizes `γ_k`, `η_k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def algStep {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℝ) (s : AlgState N m) : AlgState N m :=
  let x' := s.x - γ • (gameMapXY f s.x s.v + η • (stackPartialGrad1 g s.x s.v + s.y))
  let v' := Matrix.kronIdMap (E := StrategySpace m) W s.v + (x' - s.x)
  let y' := Matrix.kronIdMap (E := StrategySpace m) W s.y +
    (stackPartialGrad2 g x' v' - stackPartialGrad2 g s.x s.v)
  ⟨x', v', y'⟩

/-- Definitional unfolding of `algStep`. -/
theorem algStep_def {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℝ) (s : AlgState N m) :
    algStep f g W γ η s =
      let x' := s.x - γ • (gameMapXY f s.x s.v + η • (stackPartialGrad1 g s.x s.v + s.y))
      let v' := Matrix.kronIdMap (E := StrategySpace m) W s.v + (x' - s.x)
      let y' := Matrix.kronIdMap (E := StrategySpace m) W s.y +
        (stackPartialGrad2 g x' v' - stackPartialGrad2 g s.x s.v)
      ⟨x', v', y'⟩ := rfl

/-- Sequence of Algorithm 1 states starting from `x₀`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def algIterates {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) :
    ℕ → AlgState N m
  | 0 => algInit g x₀
  | k + 1 => algStep f g W (γ k) (η k) (algIterates f g W γ η x₀ k)

@[simp] theorem algIterates_zero {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) :
    algIterates f g W γ η x₀ 0 = algInit g x₀ := rfl

theorem algIterates_succ {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    algIterates f g W γ η x₀ (k + 1) =
      algStep f g W (γ k) (η k) (algIterates f g W γ η x₀ k) := rfl

theorem algIterates_x_succ {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    let s := algIterates f g W γ η x₀ k
    (algIterates f g W γ η x₀ (k + 1)).x =
      s.x - γ k • (gameMapXY f s.x s.v + η k • (stackPartialGrad1 g s.x s.v + s.y)) := rfl

theorem algIterates_v_succ {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    let s := algIterates f g W γ η x₀ k
    let s' := algIterates f g W γ η x₀ (k + 1)
    s'.v = Matrix.kronIdMap (E := StrategySpace m) W s.v + (s'.x - s.x) := rfl

theorem algIterates_y_succ {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    let s := algIterates f g W γ η x₀ k
    let s' := algIterates f g W γ η x₀ (k + 1)
    s'.y = Matrix.kronIdMap (E := StrategySpace m) W s.y +
      (stackPartialGrad2 g s'.x s'.v - stackPartialGrad2 g s.x s.v) := rfl

/-- Dynamic average tracking invariant for the aggregate estimator:
$\bar{v}^k = \bar{x}^k$ for all $k \ge 0$. -/
theorem avgVec_v_eq_avgVec_x {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    avgVec (algIterates f g W γ η x₀ k).v = avgVec (algIterates f g W γ η x₀ k).x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [algIterates_v_succ, avgVec_add, avgVec_sub,
      avgVec_kronIdMap_of_mem_doublyStochastic hW, ih]
    abel

/-- Dynamic average tracking invariant for the gradient tracker:
$\bar{y}^k = \overline{\nabla_2 g(\mathbf{x}^k, \mathbf{v}^k)}$ for all $k \ge 0$. -/
theorem avgVec_y_eq_avgVec_grad2 {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    avgVec (algIterates f g W γ η x₀ k).y =
      avgVec (stackPartialGrad2 g (algIterates f g W γ η x₀ k).x
        (algIterates f g W γ η x₀ k).v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [algIterates_y_succ, avgVec_add, avgVec_sub,
      avgVec_kronIdMap_of_mem_doublyStochastic hW, ih]
    abel

/-- Replicated average gradient tracker identity:
$\mathbf{1}_N \otimes \bar{y}^k =
\left(\frac{\mathbf{1}_N \mathbf{1}_N^T}{N} \otimes I_m\right)
\nabla_2 g(\mathbf{x}^k, \mathbf{v}^k)$. -/
theorem repVec_avgVec_y_eq_kronIdMap {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    repVec (N := N) (avgVec (algIterates f g W γ η x₀ k).y) =
      Matrix.kronIdMap (E := StrategySpace m) (Matrix.completeConsensus (Fin N))
        (stackPartialGrad2 g (algIterates f g W γ η x₀ k).x
          (algIterates f g W γ η x₀ k).v) := by
  rw [avgVec_y_eq_avgVec_grad2 hW, repVec_avgVec_eq_kronIdMap]

end Algorithm

/-! ### 2. Contraction of Gradient Step and Proposition 2 (Error Matrix Recursion) -/

section Proposition2

/-- Three-component error vector
$\Delta_k = [\|\mathbf{x}^k - \mathbf{x}_{\eta_{k-1}}^*\|,
\|\mathbf{v}^k - \mathbf{1}_N \otimes \bar{v}^k\|,
\|\mathbf{y}^k - \mathbf{1}_N \otimes \bar{y}^k\|]^T$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def errorVec {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    Fin 3 → ℝ :=
  let s := algIterates f g W γ η x₀ k
  ![‖s.x - tikhonovPt f g (η (k - 1))‖, ‖s.v - repVec (avgVec s.v)‖,
    ‖s.y - repVec (avgVec s.y)‖]

/-- Definitional unfolding of `errorVec`. -/
theorem errorVec_def {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ) :
    errorVec f g W γ η x₀ k =
      let s := algIterates f g W γ η x₀ k
      ![‖s.x - tikhonovPt f g (η (k - 1))‖, ‖s.v - repVec (avgVec s.v)‖,
        ‖s.y - repVec (avgVec s.y)‖] := rfl

theorem errorVec_nonneg {N m : ℕ}
    (f g : Fin N → StrategySpace m → StrategySpace m → ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (γ η : ℕ → ℝ) (x₀ : ProfileSpace N m) (k : ℕ)
    (i : Fin 3) : 0 ≤ errorVec f g W γ η x₀ k i := by
  fin_cases i <;> exact norm_nonneg _

/-- Ratio drift $\Gamma_{k-1} = |1 - \eta_{k-1} / \eta_k|$ between consecutive Tikhonov
parameters. -/
@[expose, nolint defsWithUnderscore]
noncomputable def driftGamma (η : ℕ → ℝ) (k : ℕ) : ℝ := |1 - η (k - 1) / η k|

/-- Definitional unfolding of `driftGamma`. -/
theorem driftGamma_def (η : ℕ → ℝ) (k : ℕ) :
    driftGamma η k = |1 - η (k - 1) / η k| := rfl

theorem driftGamma_nonneg (η : ℕ → ℝ) (k : ℕ) : 0 ≤ driftGamma η k := abs_nonneg _

/-- Exact forward-Euler contraction factor $\sqrt{1 - 2 \gamma \eta \mu_g + \gamma^2 L^2}$
for an `(η μ_g)`-strongly monotone, `L`-Lipschitz operator. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eulerContract (μ_g L γ η : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * γ * η * μ_g + γ ^ 2 * L ^ 2)

/-- Definitional unfolding of `eulerContract`. -/
theorem eulerContract_def (μ_g L γ η : ℝ) :
    eulerContract μ_g L γ η = Real.sqrt (1 - 2 * γ * η * μ_g + γ ^ 2 * L ^ 2) := rfl

theorem eulerContract_nonneg (μ_g L γ η : ℝ) : 0 ≤ eulerContract μ_g L γ η :=
  Real.sqrt_nonneg _

/-- Forward-Euler bound for an `α`-strongly monotone and `L`-Lipschitz operator `T` on an inner
product space: `‖(x - γ • T x) - (y - γ • T y)‖ ≤ √(1 - 2 γ α + γ² L²) * ‖x - y‖`. -/
theorem norm_sub_smul_le_of_stronglyMonotone_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E → E} {α L γ : ℝ} (hγ : 0 ≤ γ)
    (hmono : GameTheory.IsStronglyMonotoneOperatorOn Set.univ α T)
    (hlip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖(x - γ • T x) - (y - γ • T y)‖ ≤ Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2) * ‖x - y‖ := by
  have hsq : ‖(x - γ • T x) - (y - γ • T y)‖ ^ 2 ≤
      (1 - 2 * γ * α + γ ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
    have hrewrite : (x - γ • T x) - (y - γ • T y) = (x - y) - γ • (T x - T y) := by
      rw [smul_sub]; abel
    have hM := hmono x (Set.mem_univ x) y (Set.mem_univ y)
    have hL := hlip x y
    have hL2 : ‖T x - T y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
      calc ‖T x - T y‖ ^ 2
          ≤ (L * ‖x - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
        _ = L ^ 2 * ‖x - y‖ ^ 2 := by ring
    rw [hrewrite, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ, real_inner_smul_right,
      real_inner_comm]
    have hm1 : 2 * γ * (α * ‖x - y‖ ^ 2) ≤ 2 * γ * inner ℝ (T x - T y) (x - y) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    have hm2 : γ ^ 2 * ‖T x - T y‖ ^ 2 ≤ γ ^ 2 * (L ^ 2 * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hL2 (sq_nonneg γ)
    nlinarith
  by_cases hxy : ‖x - y‖ = 0
  · rw [hxy, mul_zero]
    have hzero : x = y := sub_eq_zero.mp (norm_eq_zero.mp hxy)
    subst hzero; simp
  · have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_ne_zero hxy
    have hcoeff_nn : 0 ≤ 1 - 2 * γ * α + γ ^ 2 * L ^ 2 := by
      nlinarith [sq_nonneg ‖(x - γ • T x) - (y - γ • T y)‖]
    have hle : ‖(x - γ • T x) - (y - γ • T y)‖ ^ 2 ≤
        (Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2) * ‖x - y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcoeff_nn]; exact hsq
    exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- When `γ * L ^ 2 ≤ (2 - 2 * c) * α` and `0 ≤ c * γ * α ≤ 1`, the exact Euler contraction
factor is bounded by `1 - c * γ * α`. -/
theorem sqrt_euler_le_one_sub {α L γ c : ℝ} (hγ : 0 ≤ γ) (hcγ : c * γ * α ≤ 1)
    (hquad : γ * L ^ 2 ≤ (2 - 2 * c) * α) :
    Real.sqrt (1 - 2 * γ * α + γ ^ 2 * L ^ 2) ≤ 1 - c * γ * α := by
  have h1 : 0 ≤ 1 - c * γ * α := sub_nonneg.mpr hcγ
  refine Real.sqrt_le_iff.mpr ⟨h1, ?_⟩
  have hγL : γ ^ 2 * L ^ 2 ≤ γ * ((2 - 2 * c) * α) := by
    calc γ ^ 2 * L ^ 2 = γ * (γ * L ^ 2) := by ring
      _ ≤ γ * ((2 - 2 * c) * α) := mul_le_mul_of_nonneg_left hquad hγ
  nlinarith [sq_nonneg (c * γ * α)]

/-- Exact $3 \times 3$ gain matrix $H_k^{\mathrm{sharp}}$ using the sharp forward-Euler factor
`eulerContract μ_g (L_F + η * L_1) γ η` in the `(0, 0)` entry. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gainHSharp {N : ℕ} (L_F μ_g L_1 L_2 : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (γ η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := consensusFactor m W
  let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
  let L := L_F + η * L_1
  !![eulerContract μ_g L γ η, γ * L, γ * η;
     2 * γ * L, ρ + γ * L, γ * η;
     4 * L_2 * γ * L, L_2 * wDiff + 2 * L_2 * γ * L, ρ + 2 * L_2 * γ * η]

/-- Definitional unfolding of `gainHSharp`. -/
theorem gainHSharp_def {N : ℕ} (L_F μ_g L_1 L_2 : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (m : ℕ) (γ η : ℝ) :
    gainHSharp L_F μ_g L_1 L_2 W m γ η =
      let ρ := consensusFactor m W
      let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
      let L := L_F + η * L_1
      !![eulerContract μ_g L γ η, γ * L, γ * η;
         2 * γ * L, ρ + γ * L, γ * η;
         4 * L_2 * γ * L, L_2 * wDiff + 2 * L_2 * γ * L, ρ + 2 * L_2 * γ * η] := rfl

/-- Paper's $3 \times 3$ gain matrix $H_k$ with `(0, 0)` entry `1 - θ * γ * η * μ_g`
(the paper writes `θ = 1`, whereas general monotone games hold with `θ = 7 / 8` under
`StepsizeCondition`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gainHWith {N : ℕ} (θ L_F μ_g L_1 L_2 : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (γ η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := consensusFactor m W
  let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
  let L := L_F + η * L_1
  !![1 - θ * γ * η * μ_g, γ * L, γ * η;
     2 * γ * L, ρ + γ * L, γ * η;
     4 * L_2 * γ * L, L_2 * wDiff + 2 * L_2 * γ * L, ρ + 2 * L_2 * γ * η]

/-- Definitional unfolding of `gainHWith`. -/
theorem gainHWith_def {N : ℕ} (θ L_F μ_g L_1 L_2 : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (m : ℕ) (γ η : ℝ) :
    gainHWith θ L_F μ_g L_1 L_2 W m γ η =
      let ρ := consensusFactor m W
      let wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
      let L := L_F + η * L_1
      !![1 - θ * γ * η * μ_g, γ * L, γ * η;
         2 * γ * L, ρ + γ * L, γ * η;
         4 * L_2 * γ * L, L_2 * wDiff + 2 * L_2 * γ * L, ρ + 2 * L_2 * γ * η] := rfl

/-- $3$-vector bias term $h_k$ in Proposition 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def biasVec (L_F μ_g L_1 L_2 C γ η Γ : ℝ) : Fin 3 → ℝ :=
  let L := L_F + η * L_1
  ![(C / μ_g) * Γ, (2 * γ * C * L / μ_g) * Γ, (4 * L_2 * γ * C * L / μ_g) * Γ]

/-- Definitional unfolding of `biasVec`. -/
theorem biasVec_def (L_F μ_g L_1 L_2 C γ η Γ : ℝ) :
    biasVec L_F μ_g L_1 L_2 C γ η Γ =
      let L := L_F + η * L_1
      ![(C / μ_g) * Γ, (2 * γ * C * L / μ_g) * Γ, (4 * L_2 * γ * C * L / μ_g) * Γ] := rfl

private lemma norm_kronIdMap_sub_one_repVec {N m : ℕ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin N)) (z : StrategySpace m) :
    Matrix.kronIdMap (E := StrategySpace m) (W - 1) (repVec z) = 0 := by
  ext i k
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact isEmptyElim i
  · simp only [Matrix.kronIdMap_apply, Matrix.sub_apply, Matrix.one_apply, sub_smul,
      ite_smul, one_smul, zero_smul, repVec_apply, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sum_row_of_mem_doublyStochastic hW i, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_self, PiLp.zero_apply]

private lemma norm_sub_repVec_avgVec_x_eq_x_step {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {γ η : ℕ → ℝ} {x₀ : ProfileSpace N m} (k : ℕ) :
    let s := algIterates f g W γ η x₀ k
    let s' := algIterates f g W γ η x₀ (k + 1)
    ‖s'.v - repVec (avgVec s'.v)‖ ≤
      consensusFactor m W * ‖s.v - repVec (avgVec s.v)‖ + ‖s'.x - s.x‖ := by
  intro s s'
  have hdecomp : s'.v - repVec (avgVec s'.v) =
      (Matrix.kronIdMap (E := StrategySpace m) W s.v - repVec (avgVec s.v)) +
        ((s'.x - s.x) - repVec (avgVec (s'.x - s.x))) := by
    have hv : s'.v = Matrix.kronIdMap (E := StrategySpace m) W s.v + (s'.x - s.x) := rfl
    rw [hv, avgVec_add, avgVec_kronIdMap_of_mem_doublyStochastic hW, repVec_add]
    abel
  rw [hdecomp]
  calc ‖(Matrix.kronIdMap (E := StrategySpace m) W s.v - repVec (avgVec s.v)) +
          ((s'.x - s.x) - repVec (avgVec (s'.x - s.x)))‖
      ≤ ‖Matrix.kronIdMap (E := StrategySpace m) W s.v - repVec (avgVec s.v)‖ +
          ‖(s'.x - s.x) - repVec (avgVec (s'.x - s.x))‖ := norm_add_le _ _
    _ ≤ consensusFactor m W * ‖s.v - repVec (avgVec s.v)‖ + ‖s'.x - s.x‖ :=
        add_le_add (norm_kronIdMap_sub_repVec_avgVec_le hW s.v) (norm_sub_repVec_avgVec_le _)

private lemma norm_algIterates_x_sub_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hm : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {γ η : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hη : ∀ k, 0 < η k)
    (x₀ : ProfileSpace N m) (k : ℕ) :
    let s := algIterates f g W γ η x₀ k
    let s' := algIterates f g W γ η x₀ (k + 1)
    let L := L_F + η k * L_1
    ‖s'.x - s.x‖ ≤
      2 * γ k * L * ‖s.x - tikhonovPt f g (η k)‖ +
        γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
        γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := by
  intro s s' L
  set xEta := tikhonovPt f g (η k)
  set G_xy := gameMapXY f s.x s.v + η k • socialGradXY g s.x s.v
  set G_eta := gameMapF f xEta + η k • socialGradG g xEta
  have hG_eta : G_eta = 0 := tikhonovPt_eq_zero hm hg (hη k)
  have hy_rep : stackPartialGrad1 g s.x s.v + repVec (avgVec s.y) = socialGradXY g s.x s.v := by
    rw [socialGradXY_def]
    congr 1
    exact congrArg repVec (avgVec_y_eq_avgVec_grad2 hW γ η x₀ k)
  have hstep : s'.x - s.x =
      -(γ k • ((G_xy - G_eta) + η k • (s.y - repVec (avgVec s.y)))) := by
    have hx : s'.x =
        s.x - γ k • (gameMapXY f s.x s.v + η k • (stackPartialGrad1 g s.x s.v + s.y)) := rfl
    have hsplit : gameMapXY f s.x s.v + η k • (stackPartialGrad1 g s.x s.v + s.y) =
        (G_xy - G_eta) + η k • (s.y - repVec (avgVec s.y)) := by
      dsimp only [G_xy]
      rw [hG_eta, sub_zero, ← hy_rep, smul_add, smul_add, smul_sub]
      abel
    rw [hx, hsplit]
    abel
  have hG_eta_xy : G_eta = gameMapXY f xEta (repVec (avgVec xEta)) +
      η k • socialGradXY g xEta (repVec (avgVec xEta)) := rfl
  have hLip : ‖G_xy - G_eta‖ ≤ L * (‖s.x - xEta‖ + ‖s.v - repVec (avgVec xEta)‖) := by
    rw [hG_eta_xy]
    exact lipschitz_gameMapXY_add_smul_socialGradXY hm hg (hη k).le s.x s.v xEta
      (repVec (avgVec xEta))
  have hv_split : ‖s.v - repVec (avgVec xEta)‖ ≤ ‖s.v - repVec (avgVec s.v)‖ + ‖s.x - xEta‖ := by
    have havg : avgVec s.v = avgVec s.x := avgVec_v_eq_avgVec_x hW γ η x₀ k
    have heq : s.v - repVec (avgVec xEta) =
        (s.v - repVec (avgVec s.v)) + repVec (avgVec (s.x - xEta)) := by
      rw [avgVec_sub, repVec_sub, havg]
      abel
    have hrep := norm_repVec_avgVec_le (s.x - xEta)
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hrep)
  have hL_nn : 0 ≤ L := add_nonneg hm.L_F_nonneg (mul_nonneg (hη k).le hg.L_1_nonneg)
  have hsum_bd : ‖s.x - xEta‖ + ‖s.v - repVec (avgVec xEta)‖ ≤
      2 * ‖s.x - xEta‖ + ‖s.v - repVec (avgVec s.v)‖ := by
    calc ‖s.x - xEta‖ + ‖s.v - repVec (avgVec xEta)‖
        ≤ ‖s.x - xEta‖ + (‖s.v - repVec (avgVec s.v)‖ + ‖s.x - xEta‖) :=
          add_le_add le_rfl hv_split
      _ = 2 * ‖s.x - xEta‖ + ‖s.v - repVec (avgVec s.v)‖ := by ring
  have hG_bd : ‖G_xy - G_eta‖ ≤ L * (2 * ‖s.x - xEta‖ + ‖s.v - repVec (avgVec s.v)‖) :=
    hLip.trans (mul_le_mul_of_nonneg_left hsum_bd hL_nn)
  rw [hstep, norm_neg, norm_smul, Real.norm_of_nonneg (hγ k)]
  have htri : ‖(G_xy - G_eta) + η k • (s.y - repVec (avgVec s.y))‖ ≤
      ‖G_xy - G_eta‖ + η k * ‖s.y - repVec (avgVec s.y)‖ := by
    calc ‖(G_xy - G_eta) + η k • (s.y - repVec (avgVec s.y))‖
        ≤ ‖G_xy - G_eta‖ + ‖η k • (s.y - repVec (avgVec s.y))‖ := norm_add_le _ _
      _ = ‖G_xy - G_eta‖ + η k * ‖s.y - repVec (avgVec s.y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη k).le]
  calc γ k * ‖(G_xy - G_eta) + η k • (s.y - repVec (avgVec s.y))‖
      ≤ γ k * (L * (2 * ‖s.x - xEta‖ + ‖s.v - repVec (avgVec s.v)‖) +
          η k * ‖s.y - repVec (avgVec s.y)‖) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hG_bd le_rfl)) (hγ k)
    _ = 2 * γ k * L * ‖s.x - xEta‖ + γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := by ring

private lemma errorVec_row0_sharp {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hm : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {γ η : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hη : ∀ k, 0 < η k)
    (x₀ : ProfileSpace N m) {C : ℝ}
    (hC_drift : ∀ k ≥ 1,
      ‖tikhonovPt f g (η k) - tikhonovPt f g (η (k - 1))‖ ≤ (C / μ_g) * driftGamma η k)
    (k : ℕ) (hk : 1 ≤ k) :
    let s := algIterates f g W γ η x₀ k
    let s' := algIterates f g W γ η x₀ (k + 1)
    let L := L_F + η k * L_1
    let r := eulerContract μ_g L (γ k) (η k)
    ‖s'.x - tikhonovPt f g (η k)‖ ≤
      r * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
        γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
        γ k * η k * ‖s.y - repVec (avgVec s.y)‖ +
        max r 1 * ((C / μ_g) * driftGamma η k) := by
  intro s s' L r
  set xEta := tikhonovPt f g (η k)
  set xEtaPrev := tikhonovPt f g (η (k - 1))
  have hdrift : ‖xEta - xEtaPrev‖ ≤ (C / μ_g) * driftGamma η k := hC_drift k hk
  have hr_nn : 0 ≤ r := eulerContract_nonneg _ _ _ _
  set T : ProfileSpace N m → ProfileSpace N m := fun z ↦ gameMapF f z + η k • socialGradG g z
  have hTx : T xEta = 0 := tikhonovPt_eq_zero hm hg (hη k)
  have hy_rep : stackPartialGrad1 g s.x s.v + repVec (avgVec s.y) = socialGradXY g s.x s.v := by
    rw [socialGradXY_def]
    congr 1
    exact congrArg repVec (avgVec_y_eq_avgVec_grad2 hW γ η x₀ k)
  have hsplit : s'.x - xEta =
      ((s.x - γ k • T s.x) - (xEta - γ k • T xEta)) +
        γ k • ((T s.x - (gameMapXY f s.x s.v + η k • socialGradXY g s.x s.v)) +
          η k • (repVec (avgVec s.y) - s.y)) := by
    have hx : s'.x =
        s.x - γ k • (gameMapXY f s.x s.v + η k • (stackPartialGrad1 g s.x s.v + s.y)) := rfl
    rw [hx, hTx, smul_zero, sub_zero, ← hy_rep]
    module
  have hEuler : ‖(s.x - γ k • T s.x) - (xEta - γ k • T xEta)‖ ≤ r * ‖s.x - xEta‖ := by
    have hbd := norm_sub_smul_le_of_stronglyMonotone_of_lipschitz (hγ k)
      (isStronglyMonotoneOperatorOn_gameMapF_add_smul_socialGradG hm hg (hη k).le)
      (lipschitz_gameMapF_add_smul_socialGradG hm hg (hη k).le) s.x xEta
    simpa only [eulerContract, L, r, T, mul_assoc] using hbd
  have hLip_v : ‖T s.x - (gameMapXY f s.x s.v + η k • socialGradXY g s.x s.v)‖ ≤
      L * ‖s.v - repVec (avgVec s.v)‖ := by
    have havg : avgVec s.v = avgVec s.x := avgVec_v_eq_avgVec_x hW γ η x₀ k
    have hT_eq : T s.x = gameMapXY f s.x (repVec (avgVec s.v)) +
        η k • socialGradXY g s.x (repVec (avgVec s.v)) := by
      dsimp only [T]
      rw [gameMapF_def, socialGradG_def, havg]
    rw [hT_eq]
    have hbd := lipschitz_gameMapXY_add_smul_socialGradXY hm hg (hη k).le s.x
      (repVec (avgVec s.v)) s.x s.v
    rw [sub_self, norm_zero, zero_add] at hbd
    simpa only [norm_sub_rev] using hbd
  have htri : ‖(T s.x - (gameMapXY f s.x s.v + η k • socialGradXY g s.x s.v)) +
        η k • (repVec (avgVec s.y) - s.y)‖ ≤
      L * ‖s.v - repVec (avgVec s.v)‖ + η k * ‖s.y - repVec (avgVec s.y)‖ := by
    have h2 : ‖η k • (repVec (avgVec s.y) - s.y)‖ = η k * ‖s.y - repVec (avgVec s.y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hη k).le, norm_sub_rev]
    exact (norm_add_le _ _).trans (add_le_add hLip_v h2.le)
  have h1_exact : ‖s'.x - xEta‖ ≤
      r * ‖s.x - xEta‖ + γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
        γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := by
    calc ‖s'.x - xEta‖
        ≤ ‖(s.x - γ k • T s.x) - (xEta - γ k • T xEta)‖ +
            ‖γ k • ((T s.x - (gameMapXY f s.x s.v + η k • socialGradXY g s.x s.v)) +
              η k • (repVec (avgVec s.y) - s.y))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ r * ‖s.x - xEta‖ + γ k * (L * ‖s.v - repVec (avgVec s.v)‖ +
            η k * ‖s.y - repVec (avgVec s.y)‖) := by
          rw [norm_smul, Real.norm_of_nonneg (hγ k)]
          exact add_le_add hEuler (mul_le_mul_of_nonneg_left htri (hγ k))
      _ = r * ‖s.x - xEta‖ + γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
            γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := by ring
  have htri_x : ‖s.x - xEta‖ ≤ ‖s.x - xEtaPrev‖ + ‖xEta - xEtaPrev‖ := by
    calc ‖s.x - xEta‖ = ‖(s.x - xEtaPrev) - (xEta - xEtaPrev)‖ := by abel_nf
      _ ≤ ‖s.x - xEtaPrev‖ + ‖xEta - xEtaPrev‖ := norm_sub_le _ _
  have hmul : r * ‖s.x - xEta‖ ≤
      r * ‖s.x - xEtaPrev‖ + max r 1 * ((C / μ_g) * driftGamma η k) := by
    have hdrift_r : r * ‖xEta - xEtaPrev‖ ≤ max r 1 * ((C / μ_g) * driftGamma η k) := by
      calc r * ‖xEta - xEtaPrev‖
          ≤ r * ((C / μ_g) * driftGamma η k) := mul_le_mul_of_nonneg_left hdrift hr_nn
        _ ≤ max r 1 * ((C / μ_g) * driftGamma η k) :=
            mul_le_mul_of_nonneg_right (le_max_left r 1) (le_trans (norm_nonneg _) hdrift)
    calc r * ‖s.x - xEta‖
        ≤ r * (‖s.x - xEtaPrev‖ + ‖xEta - xEtaPrev‖) := mul_le_mul_of_nonneg_left htri_x hr_nn
      _ = r * ‖s.x - xEtaPrev‖ + r * ‖xEta - xEtaPrev‖ := mul_add _ _ _
      _ ≤ r * ‖s.x - xEtaPrev‖ + max r 1 * ((C / μ_g) * driftGamma η k) :=
          add_le_add le_rfl hdrift_r
  calc ‖s'.x - xEta‖
      ≤ r * ‖s.x - xEta‖ + γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := h1_exact
    _ ≤ (r * ‖s.x - xEtaPrev‖ + max r 1 * ((C / μ_g) * driftGamma η k)) +
          γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ :=
        add_le_add (add_le_add hmul le_rfl) le_rfl
    _ = r * ‖s.x - xEtaPrev‖ + γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ +
          max r 1 * ((C / μ_g) * driftGamma η k) := by ring

private lemma errorVec_dx_prev_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hm : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {γ η : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hη : ∀ k, 0 < η k)
    (x₀ : ProfileSpace N m) {C : ℝ}
    (hC_drift : ∀ k ≥ 1,
      ‖tikhonovPt f g (η k) - tikhonovPt f g (η (k - 1))‖ ≤ (C / μ_g) * driftGamma η k)
    (k : ℕ) (hk : 1 ≤ k) :
    let s := algIterates f g W γ η x₀ k
    let s' := algIterates f g W γ η x₀ (k + 1)
    let L := L_F + η k * L_1
    ‖s'.x - s.x‖ ≤
      2 * γ k * L * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
        γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
        γ k * η k * ‖s.y - repVec (avgVec s.y)‖ +
        (2 * γ k * C * L / μ_g) * driftGamma η k := by
  intro s s' L
  have hdx := norm_algIterates_x_sub_le hm hg hW hγ hη x₀ k
  have hdrift := hC_drift k hk
  set xEta := tikhonovPt f g (η k)
  set xEtaPrev := tikhonovPt f g (η (k - 1))
  have htri_x : ‖s.x - xEta‖ ≤ ‖s.x - xEtaPrev‖ + ‖xEta - xEtaPrev‖ := by
    calc ‖s.x - xEta‖ = ‖(s.x - xEtaPrev) - (xEta - xEtaPrev)‖ := by abel_nf
      _ ≤ _ := norm_sub_le _ _
  have hL_nn : 0 ≤ L := add_nonneg hm.L_F_nonneg (mul_nonneg (hη k).le hg.L_1_nonneg)
  have hmul : 2 * γ k * L * ‖s.x - xEta‖ ≤
      2 * γ k * L * ‖s.x - xEtaPrev‖ + (2 * γ k * C * L / μ_g) * driftGamma η k := by
    calc 2 * γ k * L * ‖s.x - xEta‖
        ≤ 2 * γ k * L * (‖s.x - xEtaPrev‖ + (C / μ_g) * driftGamma η k) :=
          mul_le_mul_of_nonneg_left (htri_x.trans (add_le_add le_rfl hdrift))
            (mul_nonneg (mul_nonneg zero_le_two (hγ k)) hL_nn)
      _ = 2 * γ k * L * ‖s.x - xEtaPrev‖ + (2 * γ k * C * L / μ_g) * driftGamma η k := by ring
  calc ‖s'.x - s.x‖
      ≤ 2 * γ k * L * ‖s.x - xEta‖ + γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := hdx
    _ ≤ (2 * γ k * L * ‖s.x - xEtaPrev‖ + (2 * γ k * C * L / μ_g) * driftGamma η k) +
          γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ :=
        add_le_add (add_le_add hmul le_rfl) le_rfl
    _ = 2 * γ k * L * ‖s.x - xEtaPrev‖ + γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ +
          (2 * γ k * C * L / μ_g) * driftGamma η k := by ring

private lemma errorVec_row2_sharp {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (hm : GameMonotonicity f L_F) (hg : SocialCostAssumptions g μ_g L_1 L_2)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {γ η : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hη : ∀ k, 0 < η k)
    (x₀ : ProfileSpace N m) {C : ℝ}
    (hC_drift : ∀ k ≥ 1,
      ‖tikhonovPt f g (η k) - tikhonovPt f g (η (k - 1))‖ ≤ (C / μ_g) * driftGamma η k)
    (k : ℕ) (hk : 1 ≤ k) :
    let s := algIterates f g W γ η x₀ k
    let s' := algIterates f g W γ η x₀ (k + 1)
    let L := L_F + η k * L_1
    ‖s'.y - repVec (avgVec s'.y)‖ ≤
      4 * L_2 * γ k * L * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
        (L_2 * ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖ + 2 * L_2 * γ k * L) *
          ‖s.v - repVec (avgVec s.v)‖ +
        (consensusFactor m W + 2 * L_2 * γ k * η k) * ‖s.y - repVec (avgVec s.y)‖ +
        (4 * L_2 * γ k * C * L / μ_g) * driftGamma η k := by
  intro s s' L
  have hdx_prev := errorVec_dx_prev_le hm hg hW hγ hη x₀ hC_drift k hk
  have hsplit_y : s'.y - repVec (avgVec s'.y) =
      (Matrix.kronIdMap (E := StrategySpace m) W s.y - repVec (avgVec s.y)) +
        ((stackPartialGrad2 g s'.x s'.v - stackPartialGrad2 g s.x s.v) -
          repVec (avgVec (stackPartialGrad2 g s'.x s'.v - stackPartialGrad2 g s.x s.v))) := by
    have hy : s'.y = Matrix.kronIdMap (E := StrategySpace m) W s.y +
        (stackPartialGrad2 g s'.x s'.v - stackPartialGrad2 g s.x s.v) := rfl
    rw [hy, avgVec_add, avgVec_kronIdMap_of_mem_doublyStochastic hW, repVec_add]
    abel
  have hy1 : ‖s'.y - repVec (avgVec s'.y)‖ ≤
      consensusFactor m W * ‖s.y - repVec (avgVec s.y)‖ +
        ‖stackPartialGrad2 g s'.x s'.v - stackPartialGrad2 g s.x s.v‖ := by
    rw [hsplit_y]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_kronIdMap_sub_repVec_avgVec_le hW s.y) (norm_sub_repVec_avgVec_le _))
  have hy2 : ‖stackPartialGrad2 g s'.x s'.v - stackPartialGrad2 g s.x s.v‖ ≤
      L_2 * (‖s'.x - s.x‖ + ‖s'.v - s.v‖) := hg.lipschitz_grad2 s'.x s'.v s.x s.v
  have hdv : ‖s'.v - s.v‖ ≤
      ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖ * ‖s.v - repVec (avgVec s.v)‖ +
        ‖s'.x - s.x‖ := by
    have hdv_eq : s'.v - s.v =
        Matrix.kronIdCLM (E := StrategySpace m) (W - 1) (s.v - repVec (avgVec s.v)) +
          (s'.x - s.x) := by
      have hv : s'.v = Matrix.kronIdMap (E := StrategySpace m) W s.v + (s'.x - s.x) := rfl
      rw [hv, Matrix.kronIdCLM_apply, map_sub, norm_kronIdMap_sub_one_repVec hW, sub_zero,
        Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply]
      abel
    rw [hdv_eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((Matrix.kronIdCLM (E := StrategySpace m) (W - 1)).le_opNorm _) le_rfl)
  set dx := ‖s.x - tikhonovPt f g (η (k - 1))‖
  set dv := ‖s.v - repVec (avgVec s.v)‖
  set dy := ‖s.y - repVec (avgVec s.y)‖
  set wDiff := ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖
  set ρ := consensusFactor m W
  set Γ := driftGamma η k
  have hsum_xv : ‖s'.x - s.x‖ + ‖s'.v - s.v‖ ≤ 2 * ‖s'.x - s.x‖ + wDiff * dv := by
    calc ‖s'.x - s.x‖ + ‖s'.v - s.v‖
        ≤ ‖s'.x - s.x‖ + (wDiff * dv + ‖s'.x - s.x‖) := add_le_add le_rfl hdv
      _ = 2 * ‖s'.x - s.x‖ + wDiff * dv := by ring
  have hmul_y : L_2 * (‖s'.x - s.x‖ + ‖s'.v - s.v‖) ≤ L_2 * (2 * ‖s'.x - s.x‖ + wDiff * dv) :=
    mul_le_mul_of_nonneg_left hsum_xv hg.L_2_nonneg
  have hdx_prev' : ‖s'.x - s.x‖ ≤
      2 * γ k * L * dx + γ k * L * dv + γ k * η k * dy + (2 * γ k * C * L / μ_g) * Γ := hdx_prev
  have hdx_mul : 2 * L_2 * ‖s'.x - s.x‖ ≤
      2 * L_2 * (2 * γ k * L * dx + γ k * L * dv + γ k * η k * dy +
        (2 * γ k * C * L / μ_g) * Γ) :=
    mul_le_mul_of_nonneg_left hdx_prev' (mul_nonneg zero_le_two hg.L_2_nonneg)
  calc ‖s'.y - repVec (avgVec s'.y)‖
      ≤ ρ * dy + L_2 * (‖s'.x - s.x‖ + ‖s'.v - s.v‖) := hy1.trans (add_le_add le_rfl hy2)
    _ ≤ ρ * dy + L_2 * (2 * ‖s'.x - s.x‖ + wDiff * dv) := add_le_add le_rfl hmul_y
    _ = ρ * dy + 2 * L_2 * ‖s'.x - s.x‖ + L_2 * wDiff * dv := by ring
    _ ≤ ρ * dy + 2 * L_2 * (2 * γ k * L * dx + γ k * L * dv + γ k * η k * dy +
          (2 * γ k * C * L / μ_g) * Γ) + L_2 * wDiff * dv :=
        add_le_add (add_le_add le_rfl hdx_mul) le_rfl
    _ = 4 * L_2 * γ k * L * dx + (L_2 * wDiff + 2 * L_2 * γ k * L) * dv +
          (ρ + 2 * L_2 * γ k * η k) * dy + (4 * L_2 * γ k * C * L / μ_g) * Γ := by ring

/-- Exact one-step error matrix inequality using `gainHSharp`, valid for all nonnegative `γ_k`
and positive `η_k` without assuming cocoercivity of `F`. -/
theorem errorVec_succ_le_sharp {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 : ℝ}
    (_hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {γ η : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hη : ∀ k, 0 < η k)
    (x₀ : ProfileSpace N m) {C : ℝ}
    (hC_drift : ∀ k ≥ 1,
      ‖tikhonovPt f g (η k) - tikhonovPt f g (η (k - 1))‖ ≤ (C / μ_g) * driftGamma η k)
    (k : ℕ) (hk : 1 ≤ k) :
    let L := L_F + η k * L_1
    let r := eulerContract μ_g L (γ k) (η k)
    errorVec f g W γ η x₀ (k + 1) ≤
      gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k +
        ![max r 1 * ((C / μ_g) * driftGamma η k),
          (2 * γ k * C * L / μ_g) * driftGamma η k,
          (4 * L_2 * γ k * C * L / μ_g) * driftGamma η k] := by
  intro L r i
  have h1 := errorVec_row0_sharp hm hg hW hγ hη x₀ hC_drift k hk
  have hdx := errorVec_dx_prev_le hm hg hW hγ hη x₀ hC_drift k hk
  have hv := norm_sub_repVec_avgVec_x_eq_x_step hW (f := f) (g := g) (γ := γ) (η := η) (x₀ := x₀) k
  set s := algIterates f g W γ η x₀ k
  set s' := algIterates f g W γ η x₀ (k + 1)
  have h2 : ‖s'.v - repVec (avgVec s'.v)‖ ≤
      2 * γ k * L * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
        (consensusFactor m W + γ k * L) * ‖s.v - repVec (avgVec s.v)‖ +
        γ k * η k * ‖s.y - repVec (avgVec s.y)‖ +
        (2 * γ k * C * L / μ_g) * driftGamma η k := by
    calc ‖s'.v - repVec (avgVec s'.v)‖
        ≤ consensusFactor m W * ‖s.v - repVec (avgVec s.v)‖ + ‖s'.x - s.x‖ := hv
      _ ≤ consensusFactor m W * ‖s.v - repVec (avgVec s.v)‖ +
            (2 * γ k * L * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
              γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
              γ k * η k * ‖s.y - repVec (avgVec s.y)‖ +
              (2 * γ k * C * L / μ_g) * driftGamma η k) := add_le_add le_rfl hdx
      _ = 2 * γ k * L * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
            (consensusFactor m W + γ k * L) * ‖s.v - repVec (avgVec s.v)‖ +
            γ k * η k * ‖s.y - repVec (avgVec s.y)‖ +
            (2 * γ k * C * L / μ_g) * driftGamma η k := by ring
  have h3 := errorVec_row2_sharp hm hg hW hγ hη x₀ hC_drift k hk
  have hk_add : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  fin_cases i
  · change ‖s'.x - tikhonovPt f g (η (k + 1 - 1))‖ ≤ _
    rw [hk_add]
    have hmul : (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ
          errorVec f g W γ η x₀ k) 0 =
        r * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
          γ k * L * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := by
      simp [gainHSharp, errorVec, Matrix.mulVec, L, r, s]; ring
    change _ ≤ (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k) 0 +
      max r 1 * ((C / μ_g) * driftGamma η k)
    rw [hmul]
    exact h1
  · change ‖s'.v - repVec (avgVec s'.v)‖ ≤ _
    have hmul : (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ
          errorVec f g W γ η x₀ k) 1 =
        2 * γ k * L * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
          (consensusFactor m W + γ k * L) * ‖s.v - repVec (avgVec s.v)‖ +
          γ k * η k * ‖s.y - repVec (avgVec s.y)‖ := by
      simp [gainHSharp, errorVec, Matrix.mulVec, L, s]; ring
    change _ ≤ (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k) 1 +
      (2 * γ k * C * L / μ_g) * driftGamma η k
    rw [hmul]
    exact h2
  · change ‖s'.y - repVec (avgVec s'.y)‖ ≤ _
    have hmul : (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ
          errorVec f g W γ η x₀ k) 2 =
        4 * L_2 * γ k * L * ‖s.x - tikhonovPt f g (η (k - 1))‖ +
          (L_2 * ‖Matrix.kronIdCLM (E := StrategySpace m) (W - 1)‖ + 2 * L_2 * γ k * L) *
            ‖s.v - repVec (avgVec s.v)‖ +
          (consensusFactor m W + 2 * L_2 * γ k * η k) * ‖s.y - repVec (avgVec s.y)‖ := by
      simp [gainHSharp, errorVec, Matrix.mulVec, L, s]; ring
    change _ ≤ (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k) 2 +
      (4 * L_2 * γ k * C * L / μ_g) * driftGamma η k
    rw [hmul]
    exact h3

/-- Repaired Proposition 2 under the small-gain step condition `γ_k (L_F + η_k L_1)² ≤
(2 - 2 θ) η_k μ_g` and `0 ≤ θ γ_k η_k μ_g ≤ 1` (in particular for `θ = 7/8` under
`StepsizeCondition`): `errorVec ... (k + 1) ≤ gainHWith θ ... *ᵥ errorVec ... k + biasVec ...`. -/
theorem errorVec_succ_le {N m : ℕ}
    {f g : Fin N → StrategySpace m → StrategySpace m → ℝ} {L_F μ_g L_1 L_2 θ : ℝ}
    (hreg : GameRegularity f) (hm : GameMonotonicity f L_F)
    (hg : SocialCostAssumptions g μ_g L_1 L_2)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    {γ η : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (hη : ∀ k, 0 < η k)
    (hθ_mul : ∀ k, θ * γ k * η k * μ_g ≤ 1)
    (hθ_quad : ∀ k, γ k * (L_F + η k * L_1) ^ 2 ≤ (2 - 2 * θ) * (η k * μ_g))
    (hθ_nn : 0 ≤ θ)
    (x₀ : ProfileSpace N m) {C : ℝ}
    (hC_drift : ∀ k ≥ 1,
      ‖tikhonovPt f g (η k) - tikhonovPt f g (η (k - 1))‖ ≤ (C / μ_g) * driftGamma η k)
    (k : ℕ) (hk : 1 ≤ k) :
    errorVec f g W γ η x₀ (k + 1) ≤
      gainHWith θ L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k +
        biasVec L_F μ_g L_1 L_2 C (γ k) (η k) (driftGamma η k) := by
  have hsharp := errorVec_succ_le_sharp hreg hm hg hW hγ hη x₀ hC_drift k hk
  have hr_le : eulerContract μ_g (L_F + η k * L_1) (γ k) (η k) ≤ 1 - θ * γ k * η k * μ_g := by
    simpa [eulerContract, mul_assoc] using sqrt_euler_le_one_sub (hγ k)
      (by simpa [mul_assoc] using hθ_mul k) (hθ_quad k)
  have h1_le_one : 1 - θ * γ k * η k * μ_g ≤ 1 := by
    have hnn : 0 ≤ θ * γ k * η k * μ_g :=
      mul_nonneg (mul_nonneg (mul_nonneg hθ_nn (hγ k)) (hη k).le) hg.mu_g_pos.le
    linarith
  have hmax_le : max (eulerContract μ_g (L_F + η k * L_1) (γ k) (η k)) 1 = 1 :=
    max_eq_right (hr_le.trans h1_le_one)
  intro i
  have hi := hsharp i
  fin_cases i
  · change errorVec f g W γ η x₀ (k + 1) 0 ≤ _
    have hrow0 : (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ
        errorVec f g W γ η x₀ k) 0 ≤
        (gainHWith θ L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k) 0 := by
      simp only [gainHSharp, gainHWith, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      have he0 : 0 ≤ errorVec f g W γ η x₀ k 0 := errorVec_nonneg _ _ _ _ _ _ _ 0
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hr_le he0) le_rfl) le_rfl
    have hb0 : max (eulerContract μ_g (L_F + η k * L_1) (γ k) (η k)) 1 *
        ((C / μ_g) * driftGamma η k) =
        (biasVec L_F μ_g L_1 L_2 C (γ k) (η k) (driftGamma η k)) 0 := by
      simp [biasVec, hmax_le]
    have hi' : errorVec f g W γ η x₀ (k + 1) 0 ≤
        (gainHSharp L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k) 0 +
          max (eulerContract μ_g (L_F + η k * L_1) (γ k) (η k)) 1 *
            ((C / μ_g) * driftGamma η k) := hi
    change _ ≤ (gainHWith θ L_F μ_g L_1 L_2 W m (γ k) (η k) *ᵥ errorVec f g W γ η x₀ k) 0 +
      (biasVec L_F μ_g L_1 L_2 C (γ k) (η k) (driftGamma η k)) 0
    exact hi'.trans (hb0 ▸ add_le_add hrow0 le_rfl)
  · simpa [gainHSharp, gainHWith, biasVec] using hi
  · simpa [gainHSharp, gainHWith, biasVec] using hi

end Proposition2

end Papers.arxiv_2205_06979
