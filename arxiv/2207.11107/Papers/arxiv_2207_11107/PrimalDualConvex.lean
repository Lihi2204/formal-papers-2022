module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buris Tongnoi, "Tseng's Algorithm with
   Extrapolation from the Past Endowed with Variable Metrics and Error Terms",
   arXiv:2207.11107 (v1), https://arxiv.org/abs/2207.11107. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.AttouchBrezis
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2207_11107.PrimalDualInclusion

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A Primal-Dual Splitting Algorithm for Convex Optimization Problems

Formalization of Section 5 of Buris Tongnoi, *Tseng's Algorithm with Extrapolation from the Past
Endowed with Variable Metrics and Error Terms* (`arXiv:2207.11107v1`), proved under standard Lean
axioms: the decoupled variable-metric primal-dual proximity-gradient splitting algorithm, the
Kuhn–Tucker to Fenchel–Rockafellar optimality bridge, convergence in shifted, error-free, and
unshifted forms, Attouch–Brezis range qualification criteria, and a Hilbert-space counterexample
for the unshifted objective display when $z \ne 0$ or $r_i \ne 0$.

## Main declarations

- Decoupled convex proximity-gradient scheme: `primalDualConvexState`, `primalDualConvexX`,
  `primalDualConvexV`, `primalDualConvexP1Prev`, `primalDualConvexP2Prev`, `primalDualConvexY1`,
  `primalDualConvexY2`, `primalDualConvexP1`, `primalDualConvexP2`, `primalDualConvexQ1`,
  `primalDualConvexQ2`, `primalDualConvexState_eq_primalDualInclusionState`,
  `primalDualConvex_eq_primalDualInclusion`.
- Optimality bridge: `mem_subdifferential_coe_iff_eq_gradient`,
  `isMonotoneOperator_gradient_of_convexOn`, `nonneg_primalConvexObj_add_dualConvexObj`,
  `primal_dual_convex_sol_of_kuhn_tucker`.
- Convergence theorems: `primalDualConvex_convergence_of_opNorm_le`,
  `primalDualConvex_convergence`, `primalDualConvex_errorFree_convergence_of_opNorm_le`,
  `primalDualConvex_errorFree_convergence`,
  `primalDualConvex_convergence_unshifted_of_opNorm_le`, `primalDualConvex_convergence_unshifted`,
  `primalDualConvex_errorFree_convergence_unshifted_of_opNorm_le`,
  `primalDualConvex_errorFree_convergence_unshifted`.
- Qualification & witnesses: `range_qualification_of_mem_strongRelInterior`,
  `range_qualification_of_forall_ne_top`, `range_qualification_unshifted_of_forall_ne_top`,
  `range_qualification_of_mem_intrinsicInterior`, `primal_dual_unshifted_display_counterexample`,
  `primalDualConvex_witness`.

## Source correspondence

Anchored to `arXiv_Upload_var_metric_Tseng.tex`
(lines 107–118 and 1000–1099):
- Algorithm (Eq. (79), lines 1023–1046): `primalDualConvexState`–`primalDualConvexQ2`,
  `primalDualConvex_eq_primalDualInclusion`.
- Theorem 13 (lines 1006–1078): `primal_dual_convex_sol_of_kuhn_tucker`,
  `primalDualConvex_convergence*`.
- Remark 14 (lines 1082–1098): `range_qualification_of_mem_strongRelInterior`,
  `range_qualification_of_forall_ne_top`, `range_qualification_unshifted_of_forall_ne_top`,
  `range_qualification_of_mem_intrinsicInterior`.

## Formalization Notes

- Problem 2 displays (Eqs. (5)–(6), lines 109–117) and Theorem 13(ii) (lines 1050–1055):
  Problem 2 and Theorem 13 retain shifts $z, r_i$ in Eqs. (76) and (79)
  (lines 1008–1046), whereas Eqs. (5)–(6) omit them;
  `primal_dual_unshifted_display_counterexample` proves convergence to the shifted solution
  rather than literal Eqs. (5)–(6).
- Error-free corollaries require $\gamma_n \le \lambda < (2\mu\beta)^{-1}$
  (`README.md#formalization-notes` §3).
-/

public section

namespace Papers.arxiv_2207_11107

open ContinuousLinearMap Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Decoupled Variable-Metric Primal-Dual Convex Optimization Algorithm -/

section DecoupledConvexAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]
  (z : H) (f : H → EReal) (g : ∀ i, G i → EReal) (L : ∀ i, H →L[ℝ] G i)
  (r : ∀ i, G i) (h : H → ℝ) (U : ℕ → H →L[ℝ] H) (U_dual : ∀ i, ℕ → G i →L[ℝ] G i)
  (γ : ℕ → ℝ) (a1 b1 c1 : ℕ → H) (a2 b2 c2 : ∀ i, ℕ → G i)
  (x₀ : H) (v₀ : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G)

/-- Coupled state $((x_n, v_n), (p_{1,n-1}, p_{2,n-1}))$ of the decoupled variable-metric
primal-dual proximity-gradient splitting algorithm for composite convex minimization. -/
noncomputable def primalDualConvexState : ℕ → (H × PiLp 2 G) × (H × PiLp 2 G)
  | 0 => ((x₀, v₀), (p1_init, p2_init))
  | n + 1 =>
    let st := primalDualConvexState n
    let y1 := st.1.1 - γ n • U n (gradient h st.2.1 + (∑ i, (L i).adjoint (st.2.2 i)) + a1 n)
    let y2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ st.1.2 i + γ n • U_dual i n (L i st.2.1 + a2 i n)
    let p2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ metricProx (posConeInv (U_dual i n))
      (fun w ↦ (γ n : EReal) * TauCeti.fenchelConjugate (innerₗ (G i)) (g i) w)
      (y2 i - γ n • U_dual i n (r i)) + b2 i n
    let p1 := metricProx (posConeInv (U n)) (fun w ↦ (γ n : EReal) * f w)
      (y1 + γ n • U n z) + b1 n
    let q2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ p2 i + γ n • U_dual i n (L i p1 + c2 i n)
    let vnext : PiLp 2 G := WithLp.toLp 2 fun i ↦ st.1.2 i - y2 i + q2 i
    let q1 := p1 - γ n • U n (gradient h p1 + (∑ i, (L i).adjoint (p2 i)) + c1 n)
    ((st.1.1 - y1 + q1, vnext), (p1, p2))

/-- Definitional unfolding of `primalDualConvexState`. -/
theorem primalDualConvexState_def :
    ∀ n : ℕ, primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n =
      match n with
      | 0 => ((x₀, v₀), (p1_init, p2_init))
      | m + 1 =>
        let st := primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init m
        let y1 := st.1.1 - γ m • U m (gradient h st.2.1 + (∑ i, (L i).adjoint (st.2.2 i)) + a1 m)
        let y2 : PiLp 2 G := WithLp.toLp 2 fun i ↦
          st.1.2 i + γ m • U_dual i m (L i st.2.1 + a2 i m)
        let p2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ metricProx (posConeInv (U_dual i m))
          (fun w ↦ (γ m : EReal) * TauCeti.fenchelConjugate (innerₗ (G i)) (g i) w)
          (y2 i - γ m • U_dual i m (r i)) + b2 i m
        let p1 := metricProx (posConeInv (U m)) (fun w ↦ (γ m : EReal) * f w)
          (y1 + γ m • U m z) + b1 m
        let q2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ p2 i + γ m • U_dual i m (L i p1 + c2 i m)
        let vnext : PiLp 2 G := WithLp.toLp 2 fun i ↦ st.1.2 i - y2 i + q2 i
        let q1 := p1 - γ m • U m (gradient h p1 + (∑ i, (L i).adjoint (p2 i)) + c1 m)
        ((st.1.1 - y1 + q1, vnext), (p1, p2))
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Initial state `primalDualConvexState ... 0 = ((x₀, v₀), (p1_init, p2_init))`. -/
@[simp, grind =] theorem primalDualConvexState_zero : primalDualConvexState z f g L r h U U_dual γ
    a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init 0 = ((x₀, v₀), (p1_init, p2_init)) := by rfl

/-- Primal iterate sequence $(x_n)$ of the decoupled primal-dual convex solver. -/
noncomputable def primalDualConvexX (n : ℕ) : H :=
  (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).1.1
/-- Definitional unfolding of `primalDualConvexX`. -/
theorem primalDualConvexX_def : primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init n).1.1 := by rfl

/-- Dual iterate sequence $(v_n)$ in `PiLp 2 G` of the decoupled primal-dual convex solver. -/
noncomputable def primalDualConvexV (n : ℕ) : PiLp 2 G :=
  (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).1.2
/-- Definitional unfolding of `primalDualConvexV`. -/
theorem primalDualConvexV_def : primalDualConvexV z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init n).1.2 := by rfl

/-- Lagged primal proximity iterate $p_{1,n-1}$ of the decoupled primal-dual convex solver. -/
noncomputable def primalDualConvexP1Prev (n : ℕ) : H :=
  (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).2.1
/-- Definitional unfolding of `primalDualConvexP1Prev`. -/
theorem primalDualConvexP1Prev_def : primalDualConvexP1Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2
    c2 x₀ v₀ p1_init p2_init = fun n ↦ (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1
    a2 b2 c2 x₀ v₀ p1_init p2_init n).2.1 := by rfl

/-- Lagged dual proximity iterate $p_{2,n-1}$ in `PiLp 2 G` of the decoupled convex solver. -/
noncomputable def primalDualConvexP2Prev (n : ℕ) : PiLp 2 G :=
  (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).2.2
/-- Definitional unfolding of `primalDualConvexP2Prev`. -/
theorem primalDualConvexP2Prev_def : primalDualConvexP2Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2
    c2 x₀ v₀ p1_init p2_init = fun n ↦ (primalDualConvexState z f g L r h U U_dual γ a1 b1 c1
    a2 b2 c2 x₀ v₀ p1_init p2_init n).2.2 := by rfl

/-- Primal forward iterate $y_{1,n}$. -/
noncomputable def primalDualConvexY1 (n : ℕ) : H :=
  primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n -
    γ n • U n (gradient h (primalDualConvexP1Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n) + (∑ i, (L i).adjoint (primalDualConvexP2Prev z f g L r h U
        U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i)) + a1 n)
/-- Definitional unfolding of `primalDualConvexY1`. -/
theorem primalDualConvexY1_def : primalDualConvexY1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init n - γ n • U n (gradient h (primalDualConvexP1Prev z f g L r h U U_dual γ a1
    b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + (∑ i, (L i).adjoint (primalDualConvexP2Prev z f g L
    r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i)) + a1 n) := by rfl
/-- Pointwise evaluation of `primalDualConvexY1`. -/
@[simp, grind =] theorem primalDualConvexY1_apply (n : ℕ) : primalDualConvexY1 z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n = primalDualConvexX z f g L r h U U_dual γ a1 b1
    c1 a2 b2 c2 x₀ v₀ p1_init p2_init n - γ n • U n (gradient h (primalDualConvexP1Prev z f g L r
    h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + (∑ i, (L i).adjoint
    (primalDualConvexP2Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i)) +
    a1 n) := by rfl

/-- Dual forward iterate $y_{2,i,n} = v_{i,n} + \gamma_n U_{i,n}(L_i p_{1,n-1} + a_{2,i,n})$. -/
noncomputable def primalDualConvexY2 (n : ℕ) : PiLp 2 G :=
  WithLp.toLp 2 fun i ↦ primalDualConvexV z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init n i + γ n • U_dual i n (L i (primalDualConvexP1Prev z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + a2 i n)
/-- Definitional unfolding of `primalDualConvexY2`. -/
theorem primalDualConvexY2_def : primalDualConvexY2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ WithLp.toLp 2 fun i ↦ primalDualConvexV z f g L r h U U_dual γ a1 b1
    c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i + γ n • U_dual i n (L i (primalDualConvexP1Prev z f g L
    r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + a2 i n) := by rfl
/-- Coordinatewise evaluation of `primalDualConvexY2`. -/
@[simp, grind =] theorem primalDualConvexY2_apply (n : ℕ) (i : ι) : primalDualConvexY2 z f g L r h
    U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i = primalDualConvexV z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i + γ n • U_dual i n (L i (primalDualConvexP1Prev
    z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + a2 i n) := by rfl

/-- Dual inexact variable-metric proximity iterate $p_{2,i,n}$. -/
noncomputable def primalDualConvexP2 (n : ℕ) : PiLp 2 G :=
  WithLp.toLp 2 fun i ↦ metricProx (posConeInv (U_dual i n))
    (fun w ↦ (γ n : EReal) * TauCeti.fenchelConjugate (innerₗ (G i)) (g i) w)
    (primalDualConvexY2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i -
      γ n • U_dual i n (r i)) + b2 i n
/-- Definitional unfolding of `primalDualConvexP2`. -/
theorem primalDualConvexP2_def : primalDualConvexP2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ WithLp.toLp 2 fun i ↦ metricProx (posConeInv (U_dual i n))
    (fun w ↦ (γ n : EReal) * TauCeti.fenchelConjugate (innerₗ (G i)) (g i) w) (primalDualConvexY2
    z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i -
    γ n • U_dual i n (r i)) + b2 i n := by rfl
/-- Coordinatewise evaluation of `primalDualConvexP2`. -/
@[simp, grind =] theorem primalDualConvexP2_apply (n : ℕ) (i : ι) : primalDualConvexP2 z f g L r h
    U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i = metricProx (posConeInv (U_dual i n))
    (fun w ↦ (γ n : EReal) * TauCeti.fenchelConjugate (innerₗ (G i)) (g i) w) (primalDualConvexY2
    z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i -
    γ n • U_dual i n (r i)) + b2 i n := by rfl

/-- Primal inexact variable-metric proximity iterate $p_{1,n}$. -/
noncomputable def primalDualConvexP1 (n : ℕ) : H :=
  metricProx (posConeInv (U n)) (fun w ↦ (γ n : EReal) * f w)
    (primalDualConvexY1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n +
      γ n • U n z) + b1 n
/-- Definitional unfolding of `primalDualConvexP1`. -/
theorem primalDualConvexP1_def : primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ metricProx (posConeInv (U n)) (fun w ↦ (γ n : EReal) * f w)
    (primalDualConvexY1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n +
      γ n • U n z) + b1 n := by rfl
/-- Pointwise evaluation of `primalDualConvexP1`. -/
@[simp, grind =] theorem primalDualConvexP1_apply (n : ℕ) : primalDualConvexP1 z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n = metricProx (posConeInv (U n))
    (fun w ↦ (γ n : EReal) * f w) (primalDualConvexY1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀
    v₀ p1_init p2_init n + γ n • U n z) + b1 n := by rfl

/-- Second dual forward iterate $q_{2,i,n}$. -/
noncomputable def primalDualConvexQ2 (n : ℕ) : PiLp 2 G :=
  WithLp.toLp 2 fun i ↦ primalDualConvexP2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init n i + γ n • U_dual i n (L i (primalDualConvexP1 z f g L r h U U_dual γ
    a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + c2 i n)
/-- Definitional unfolding of `primalDualConvexQ2`. -/
theorem primalDualConvexQ2_def : primalDualConvexQ2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ WithLp.toLp 2 fun i ↦ primalDualConvexP2 z f g L r h U U_dual γ a1 b1
    c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i + γ n • U_dual i n (L i (primalDualConvexP1 z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + c2 i n) := by rfl
/-- Coordinatewise evaluation of `primalDualConvexQ2`. -/
@[simp, grind =] theorem primalDualConvexQ2_apply (n : ℕ) (i : ι) : primalDualConvexQ2 z f g L r h
    U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i = primalDualConvexP2 z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i + γ n • U_dual i n (L i (primalDualConvexP1 z f
    g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + c2 i n) := by rfl

/-- Second primal forward iterate $q_{1,n}$. -/
noncomputable def primalDualConvexQ1 (n : ℕ) : H :=
  primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n -
    γ n • U n (gradient h (primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n) + (∑ i, (L i).adjoint (primalDualConvexP2 z f g L r h U
        U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i)) + c1 n)
/-- Definitional unfolding of `primalDualConvexQ1`. -/
theorem primalDualConvexQ1_def : primalDualConvexQ1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init = fun n ↦ primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀
    p1_init p2_init n - γ n • U n (gradient h (primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1
    a2 b2 c2 x₀ v₀ p1_init p2_init n) + (∑ i, (L i).adjoint (primalDualConvexP2 z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i)) + c1 n) := by rfl
/-- Pointwise evaluation of `primalDualConvexQ1`. -/
@[simp, grind =] theorem primalDualConvexQ1_apply (n : ℕ) : primalDualConvexQ1 z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n = primalDualConvexP1 z f g L r h U U_dual γ a1 b1
    c1 a2 b2 c2 x₀ v₀ p1_init p2_init n - γ n • U n (gradient h (primalDualConvexP1 z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n) + (∑ i, (L i).adjoint (primalDualConvexP2
    z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i)) + c1 n) := by rfl

/-- Initial value `primalDualConvexX ... 0 = x₀`. -/
@[simp, grind =] theorem primalDualConvexX_zero : primalDualConvexX z f g L r h U U_dual γ a1 b1 c1
    a2 b2 c2 x₀ v₀ p1_init p2_init 0 = x₀ := by rfl
/-- Initial value `primalDualConvexV ... 0 = v₀`. -/
@[simp, grind =] theorem primalDualConvexV_zero : primalDualConvexV z f g L r h U U_dual γ a1 b1 c1
    a2 b2 c2 x₀ v₀ p1_init p2_init 0 = v₀ := by rfl
/-- Initial value `primalDualConvexP1Prev ... 0 = p1_init`. -/
@[simp, grind =] theorem primalDualConvexP1Prev_zero : primalDualConvexP1Prev z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init 0 = p1_init := by rfl
/-- Initial value `primalDualConvexP2Prev ... 0 = p2_init`. -/
@[simp, grind =] theorem primalDualConvexP2Prev_zero : primalDualConvexP2Prev z f g L r h U U_dual
    γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init 0 = p2_init := by rfl
/-- Lagged primal shift $p_{1,(n+1)-1} = p_{1,n}$. -/
@[simp, grind =] theorem primalDualConvexP1Prev_succ (n : ℕ) : primalDualConvexP1Prev z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init (n + 1) = primalDualConvexP1 z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n := by rfl
/-- Lagged dual shift $p_{2,(n+1)-1} = p_{2,n}$. -/
@[simp, grind =] theorem primalDualConvexP2Prev_succ (n : ℕ) : primalDualConvexP2Prev z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init (n + 1) = primalDualConvexP2 z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n := by rfl
/-- Primal update recurrence $x_{n+1} = x_n - y_{1,n} + q_{1,n}$. -/
@[simp, grind =] theorem primalDualConvexX_succ (n : ℕ) : primalDualConvexX z f g L r h U U_dual γ
    a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init (n + 1) = primalDualConvexX z f g L r h U U_dual γ a1
    b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n - primalDualConvexY1 z f g L r h U U_dual γ a1 b1 c1 a2
    b2 c2 x₀ v₀ p1_init p2_init n + primalDualConvexQ1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init n := by rfl
/-- Coordinatewise dual update recurrence $v_{i,n+1} = v_{i,n} - y_{2,i,n} + q_{2,i,n}$. -/
@[simp, grind =] theorem primalDualConvexV_succ (n : ℕ) (i : ι) : primalDualConvexV z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init (n + 1) i = primalDualConvexV z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i - primalDualConvexY2 z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i + primalDualConvexQ2 z f g L r h U
    U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i := by rfl

/-- Exact state equivalence between the proximity-gradient convex splitting scheme and the
decoupled monotone inclusion solver instantiated at $A = \partial f$, $B_i = \partial g_i$, and
$C = \nabla h$. -/
theorem primalDualConvexState_eq_primalDualInclusionState {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {α : ℝ} (hα : 0 < α)
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i} (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (n : ℕ) :
    primalDualConvexState z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      primalDualInclusionState z (TauCeti.subdifferential (innerₗ H) f)
        (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h) U U_dual γ
        a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [primalDualConvexState_def, primalDualInclusionState_def]; dsimp only; rw [ih]
    have hp1 := metricProx_posConeInv_coe_mul_eq_resolvent_subdifferential
      ⟨U m, α, hα, hU m⟩ hf (hγ m)
    have hp2 : ∀ (i : ι) (w_in : G i), metricProx (posConeInv (U_dual i m))
        (fun w ↦ (γ m : EReal) * TauCeti.fenchelConjugate (innerₗ (G i)) (g i) w) w_in =
        resolvent (fun w ↦ (γ m • U_dual i m) ''
          opInv (TauCeti.subdifferential (innerₗ (G i)) (g i)) w) 1 w_in := fun i w_in ↦ by
      rw [subdifferential_opInv_eq_fenchelConjugate (hg i)]
      exact metricProx_posConeInv_coe_mul_eq_resolvent_subdifferential
        ⟨U_dual i m, α, hα, hUd i m⟩ (hg i).fenchelConjugate (hγ m) w_in
    simp only [hp1, hp2]

/-- Iterate-by-iterate equivalence of all ten primal and dual sequences of the decoupled convex
proximity-gradient algorithm with the decoupled monotone inclusion solver instantiated at
$A = \partial f$, $B_i = \partial g_i$, and $C = \nabla h$. -/
theorem primalDualConvex_eq_primalDualInclusion {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {α : ℝ} (hα : 0 < α)
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i} (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (n : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)
    let C := gradient h
    primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexV z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexP1Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexP2Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexY1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexY2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexP2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexQ1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionQ1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n ∧
      primalDualConvexQ2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
        primalDualInclusionQ2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n := by
  intro A B C
  have hst := primalDualConvexState_eq_primalDualInclusionState z L r h a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init hf hg hα hU hUd hγ
  have hx : primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n :=
    by rw [primalDualConvexX_def, primalDualInclusionX_def]; exact congrArg (·.1.1) (hst n)
  have hv : primalDualConvexV z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n :=
    by rw [primalDualConvexV_def, primalDualInclusionV_def]; exact congrArg (·.1.2) (hst n)
  have hp1_p : primalDualConvexP1Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀ p1_init p2_init n = primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2
      c2 x₀ v₀ p1_init p2_init n := by
    rw [primalDualConvexP1Prev_def, primalDualInclusionP1Prev_def]; exact congrArg (·.2.1) (hst n)
  have hp2_p : primalDualConvexP2Prev z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀ p1_init p2_init n = primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2
      c2 x₀ v₀ p1_init p2_init n := by
    rw [primalDualConvexP2Prev_def, primalDualInclusionP2Prev_def]; exact congrArg (·.2.2) (hst n)
  have hp1 : primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n := by
    rw [← primalDualConvexP1Prev_succ, ← primalDualInclusionP1Prev_succ,
      primalDualConvexP1Prev_def, primalDualInclusionP1Prev_def]
    exact congrArg (·.2.1) (hst (n + 1))
  have hp2 : primalDualConvexP2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n := by
    rw [← primalDualConvexP2Prev_succ, ← primalDualInclusionP2Prev_succ,
      primalDualConvexP2Prev_def, primalDualInclusionP2Prev_def]
    exact congrArg (·.2.2) (hst (n + 1))
  exact ⟨hx, hv, hp1_p, hp2_p,
    by rw [primalDualConvexY1_apply, primalDualInclusionY1_apply, hx, hp1_p, hp2_p],
    by ext i; rw [primalDualConvexY2_apply, primalDualInclusionY2_apply, hv, hp1_p], hp1, hp2,
    by rw [primalDualConvexQ1_apply, primalDualInclusionQ1_apply, hp1, hp2],
    by ext i; rw [primalDualConvexQ2_apply, primalDualInclusionQ2_apply, hp1, hp2]⟩

end DecoupledConvexAlgorithm

/-! ### Subdifferential, Gradient, and Fenchel–Rockafellar Optimality Bridge -/

section OptimalityBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

private lemma hasFDerivAt_innerSL_gradient {h : H → ℝ} (h_diff : Differentiable ℝ h) (x : H) :
    HasFDerivAt h (innerSL ℝ (gradient h x)) x := by
  have hd := hasGradientAt_iff_hasFDerivAt.mp (h_diff x).hasGradientAt
  have heq : InnerProductSpace.toDual ℝ H (gradient h x) = innerSL ℝ (gradient h x) := by
    ext y; simp
  rwa [heq] at hd

/-- For a globally convex differentiable function $h : H \to \mathbb{R}$ on a real Hilbert space,
the convex subdifferential of $x \mapsto (h(x) : \overline{\mathbb{R}})$ at $x$ is the singleton
$\{\nabla h(x)\}$. -/
theorem mem_subdifferential_coe_iff_eq_gradient {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) {x y : H} :
    y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x ↔ y = gradient h x :=
  TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt h_conv
    (hasFDerivAt_innerSL_gradient h_diff x)

/-- Gradient monotonicity: $\nabla h$ is monotone on $H$ whenever $h : H \to \mathbb{R}$ is
globally convex and differentiable. -/
theorem isMonotoneOperator_gradient_of_convexOn {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) : IsMonotoneOperator (gradient h) := fun x y ↦ by
  have hx := (mem_subdifferential_coe_iff_eq_gradient h_conv h_diff (x := x)).mpr rfl
  have hy := (mem_subdifferential_coe_iff_eq_gradient h_conv h_diff (x := y)).mpr rfl
  have hle := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hy hx
  simp only [innerₗ_apply_apply] at hle; rw [real_inner_comm, inner_sub_right]; linarith

private lemma sum_ereal_coe_finset {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∑ i ∈ s, (a i : EReal)) = ((∑ i ∈ s, a i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, ← EReal.coe_add]

private lemma sum_ereal_ne_bot_all {α : Type*} [Fintype α] {a : α → EReal}
    (ha : ∀ i, a i ≠ ⊥) : (∑ i, a i) ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥) (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp)
    fun i _ ↦ ha i

private lemma sum_ereal_ne_top_iff_all {α : Type*} [Fintype α] {a : α → EReal}
    (hbot : ∀ i, a i ≠ ⊥) : (∑ i, a i) ≠ ⊤ ↔ ∀ i, a i ≠ ⊤ := by
  refine ⟨fun h i ht ↦ h ?_, fun h ↦
    Finset.sum_induction a (· ≠ ⊤) (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (by simp)
      fun i _ ↦ h i⟩
  classical
  rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i), ht]
  exact EReal.top_add_of_ne_bot <| Finset.sum_induction a (· ≠ ⊥)
    (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) fun j _ ↦ hbot j

private lemma coe_sub_le_infConv_fenchelConjugate {f : H → EReal} (hf : InGamma0 f) (h : H → ℝ)
    {x : H} (hfx : f x ≠ ⊤) (u : H) :
    ((⟪x, u⟫_ℝ - (f x).toReal - h x : ℝ) : EReal) ≤
      infConv (TauCeti.fenchelConjugate (innerₗ H) f)
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal))) u := by
  refine le_infConv_iff.mpr fun w ↦ ?_
  have hf_fy := TauCeti.le_add_fenchelConjugate (innerₗ H) (hf.ne_bot x)
    (hf.fenchelConjugate.ne_bot w)
  have hh_fy := TauCeti.le_add_fenchelConjugate (innerₗ H) (f := fun z ↦ (h z : EReal))
    (EReal.coe_ne_bot (h x)) (TauCeti.fenchelConjugate_coe_ne_bot h (u - w))
  rw [← EReal.coe_toReal hfx (hf.ne_bot x), innerₗ_apply_apply] at hf_fy
  rw [innerₗ_apply_apply] at hh_fy
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ H) f w) ⊤ with hfw | hfw
  · rw [hfw, EReal.top_add_of_ne_bot (TauCeti.fenchelConjugate_coe_ne_bot h (u - w))]; exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (h z : EReal)) (u - w)) ⊤ with
    hhw | hhw
  · rw [hhw, EReal.add_top_of_ne_bot (hf.fenchelConjugate.ne_bot w)]; exact le_top
  rw [← EReal.coe_toReal hfw (hf.fenchelConjugate.ne_bot w), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hf_fy
  rw [← EReal.coe_toReal hhw (TauCeti.fenchelConjugate_coe_ne_bot h (u - w)), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hh_fy
  rw [← EReal.coe_toReal hfw (hf.fenchelConjugate.ne_bot w),
    ← EReal.coe_toReal hhw (TauCeti.fenchelConjugate_coe_ne_bot h (u - w)),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [show ⟪x, w⟫_ℝ + ⟪x, u - w⟫_ℝ = ⟪x, u⟫_ℝ by rw [← inner_add_right, add_sub_cancel]]

omit [CompleteSpace H] [∀ i, CompleteSpace (G i)] in
private lemma primalConvexObj_eq_coe_of_finite (z : H) {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i)
    (h : H → ℝ) {x : H} (hfx : f x ≠ ⊤) (hgx : ∀ i, g i (L i x - r i) ≠ ⊤) :
    primalConvexObj z f g L r h x =
      (((f x).toReal + (∑ i, (g i (L i x - r i)).toReal) + (h x - ⟪x, z⟫_ℝ) : ℝ) : EReal) := by
  rw [primalConvexObj_apply, ← EReal.coe_sub]; conv_lhs => rw [← EReal.coe_toReal hfx (hf.ne_bot x)]
  have hsg : (∑ i, g i (L i x - r i)) = ((∑ i, (g i (L i x - r i)).toReal : ℝ) : EReal) := by
    rw [← sum_ereal_coe_finset]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hgx i) ((hg i).ne_bot _)).symm
  rw [hsg, ← EReal.coe_add, ← EReal.coe_add]

private lemma sum_dual_conj_eq_coe {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i))
    (r : ∀ i, G i) {v : PiLp 2 G}
    (hgv : ∀ i, TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) ≠ ⊤) :
    (∑ i, (TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) + ((⟪v i, r i⟫_ℝ : ℝ) : EReal))) =
      ((∑ i, ((TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i)).toReal +
        ⟪v i, r i⟫_ℝ) : ℝ) : EReal) := by
  rw [← sum_ereal_coe_finset]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← EReal.coe_toReal (hgv i) ((hg i).fenchelConjugate.ne_bot _)]
  rw [← EReal.coe_add]

/-- Fenchel–Rockafellar weak duality for the shifted composite primal-dual convex problem: for
every primal point $x \in H$ and every dual tuple $v \in \bigoplus_i G_i$, the sum of the shifted
primal and dual objective values is nonnegative in $\overline{\mathbb{R}}$. -/
theorem nonneg_primalConvexObj_add_dualConvexObj (z : H) {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i)
    (h : H → ℝ) (x : H) (v : PiLp 2 G) :
    0 ≤ primalConvexObj z f g L r h x + dualConvexObj z f g L r h v := by
  obtain ⟨x₀, hfx₀⟩ := hf.exists_ne_top; let s := z - ∑ i, (L i).adjoint (v i)
  have hinf_bot : infConv (TauCeti.fenchelConjugate (innerₗ H) f)
      (TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (h w : EReal))) s ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (coe_sub_le_infConv_fenchelConjugate hf h hfx₀ s)
  have hsum_g_bot : (∑ i, g i (L i x - r i)) ≠ ⊥ := sum_ereal_ne_bot_all fun i ↦ (hg i).ne_bot _
  have hp_bot : primalConvexObj z f g L r h x ≠ ⊥ := by
    rw [primalConvexObj_apply, ← EReal.coe_sub]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, hsum_g_bot⟩,
      EReal.coe_ne_bot _⟩
  have hd_term_bot : ∀ i,
      TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) + ((⟪v i, r i⟫_ℝ : ℝ) : EReal) ≠ ⊥ :=
    fun i ↦ EReal.add_ne_bot_iff.2 ⟨(hg i).fenchelConjugate.ne_bot _, EReal.coe_ne_bot _⟩
  have hd_bot : dualConvexObj z f g L r h v ≠ ⊥ := by
    rw [dualConvexObj_apply]
    exact EReal.add_ne_bot_iff.2 ⟨hinf_bot, sum_ereal_ne_bot_all hd_term_bot⟩
  rcases eq_or_ne (primalConvexObj z f g L r h x) ⊤ with hp_top | hp_top
  · rw [hp_top, EReal.top_add_of_ne_bot hd_bot]; exact le_top
  rcases eq_or_ne (dualConvexObj z f g L r h v) ⊤ with hd_top | hd_top
  · rw [hd_top, EReal.add_top_of_ne_bot hp_bot]; exact le_top
  have hfx_top : f x ≠ ⊤ := fun ht ↦ hp_top <| by
    rw [primalConvexObj_apply, ← EReal.coe_sub, ht, EReal.top_add_of_ne_bot hsum_g_bot,
      EReal.top_add_coe]
  have hgx_top : ∀ i, g i (L i x - r i) ≠ ⊤ :=
    (sum_ereal_ne_top_iff_all fun i ↦ (hg i).ne_bot _).1 fun ht ↦ hp_top <| by
      rw [primalConvexObj_apply, ← EReal.coe_sub, ht, EReal.add_top_of_ne_bot (hf.ne_bot x),
        EReal.top_add_coe]
  have hinf_top : infConv (TauCeti.fenchelConjugate (innerₗ H) f)
      (TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (h w : EReal))) s ≠ ⊤ := fun ht ↦ hd_top <| by
    rw [dualConvexObj_apply]; change infConv _ _ s + _ = ⊤
    rw [ht, EReal.top_add_of_ne_bot (sum_ereal_ne_bot_all hd_term_bot)]
  have hgv_top : ∀ i, TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i) ≠ ⊤ := fun i ht ↦
    (sum_ereal_ne_top_iff_all hd_term_bot).1 (fun hst ↦ hd_top <| by
      rw [dualConvexObj_apply]; change infConv _ _ s + _ = ⊤
      rw [hst, EReal.add_top_of_ne_bot hinf_bot]) i (by rw [ht, EReal.top_add_coe])
  have hinf_le : ⟪x, s⟫_ℝ - (f x).toReal - h x ≤
      (infConv (TauCeti.fenchelConjugate (innerₗ H) f)
        (TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (h w : EReal))) s).toReal := by
    have h1 := coe_sub_le_infConv_fenchelConjugate hf h hfx_top s
    rwa [← EReal.coe_toReal hinf_top hinf_bot, EReal.coe_le_coe_iff] at h1
  have hsum_fy := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    show ⟪L i x - r i, v i⟫_ℝ ≤ (g i (L i x - r i)).toReal +
        (TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i)).toReal by
      simpa only [innerₗ_apply_apply] using
        TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (G i)) (hgx_top i) (hgv_top i)
  have hadj_id : ⟪x, s⟫_ℝ + (∑ i, ⟪L i x - r i, v i⟫_ℝ + ∑ i, ⟪v i, r i⟫_ℝ) = ⟪x, z⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i, ⟪L i x - r i, v i⟫_ℝ + ⟪v i, r i⟫_ℝ = ⟪x, (L i).adjoint (v i)⟫_ℝ :=
      fun i ↦ by
        rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_right, real_inner_comm (r i) (v i)]
        ring
    simp_rw [hterm, ← inner_sum]; dsimp only [s]; rw [← inner_add_right, sub_add_cancel]
  have hd_eq : dualConvexObj z f g L r h v =
      (((infConv (TauCeti.fenchelConjugate (innerₗ H) f)
          (TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (h w : EReal))) s).toReal +
        ∑ i, ((TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v i)).toReal + ⟪v i, r i⟫_ℝ) : ℝ) :
        EReal) := by
    rw [dualConvexObj_apply]; change infConv _ _ s + _ = _
    conv_lhs => rw [← EReal.coe_toReal hinf_top hinf_bot]
    rw [sum_dual_conj_eq_coe hg r hgv_top, ← EReal.coe_add]
  rw [primalConvexObj_eq_coe_of_finite z hf hg L r h hfx_top hgx_top, hd_eq, ← EReal.coe_add,
    EReal.coe_nonneg]; rw [Finset.sum_add_distrib] at hsum_fy ⊢; linarith

private lemma isMinOn_univ_of_zero_add_nonneg {E : Type*} (φ : E → EReal) {c : ℝ} {x₀ : E}
    (hx₀ : φ x₀ = (c : EReal)) (h0 : ∀ x, 0 ≤ φ x + ((-c : ℝ) : EReal)) :
    IsMinOn φ Set.univ x₀ :=
  isMinOn_univ_iff.mpr fun x ↦ by
    have hx := h0 x; rw [hx₀]
    rcases eq_or_ne (φ x) ⊤ with het | het
    · rw [het]; exact le_top
    have heb : φ x ≠ ⊥ := fun hb ↦ by
      rw [hb, EReal.bot_add] at hx; exact not_le_of_gt (EReal.bot_lt_coe 0) hx
    rw [← EReal.coe_toReal het heb] at hx ⊢; rw [← EReal.coe_add, EReal.coe_nonneg] at hx
    rw [EReal.coe_le_coe_iff]; linarith

/-- Kuhn–Tucker to Fenchel–Rockafellar optimality theorem: if $(\bar{x}, \bar{v})$ satisfies the
coupled Kuhn–Tucker inclusions $z - \sum_i L_i^* \bar{v}_i \in \partial f(\bar{x}) +
\nabla h(\bar{x})$ and $L_i \bar{x} - r_i \in \partial g_i^*(\bar{v}_i)$ for all $i$, then
$\bar{x}$ solves the shifted primal convex minimization problem, $\bar{v}$ solves the shifted
Fenchel–Rockafellar dual problem, and strong zero duality gap holds. -/
theorem primal_dual_convex_sol_of_kuhn_tucker {z : H} {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i}
    {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h) (h_diff : Differentiable ℝ h)
    {x_bar : H} {v_bar : PiLp 2 G}
    (hkt1 : z - (∑ i, (L i).adjoint (v_bar i)) ∈
      opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) x_bar)
    (hkt2 : ∀ i, L i x_bar - r i ∈
      TauCeti.subdifferential (innerₗ (G i))
        (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (v_bar i)) :
    IsPrimalConvexSol z f g L r h x_bar ∧ IsDualConvexSol z f g L r h v_bar ∧
      primalConvexObj z f g L r h x_bar + dualConvexObj z f g L r h v_bar = 0 := by
  let s_bar := z - ∑ i, (L i).adjoint (v_bar i)
  obtain ⟨u_bar, hu_bar, _, rfl, hu_sum⟩ : ∃ u ∈ TauCeti.subdifferential (innerₗ H) f x_bar,
      ∃ w ∈ ofFun (gradient h) x_bar, u + w = s_bar := hkt1
  have hs_sub : s_bar - u_bar = gradient h x_bar := by rw [← hu_sum, add_sub_cancel_left]
  have hfx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu_bar
  have hfu_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hu_bar
  have hf_eq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
    (innerₗ H) hu_bar
  rw [innerₗ_apply_apply] at hf_eq
  have hh_conj_eq := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H)
    ((mem_subdifferential_coe_iff_eq_gradient h_conv h_diff).mpr hs_sub)
  rw [innerₗ_apply_apply, ← EReal.coe_sub] at hh_conj_eq
  have hinf_eq : infConv (TauCeti.fenchelConjugate (innerₗ H) f)
      (TauCeti.fenchelConjugate (innerₗ H) (fun w ↦ (h w : EReal))) s_bar =
      ((⟪x_bar, s_bar⟫_ℝ - (f x_bar).toReal - h x_bar : ℝ) : EReal) := by
    refine le_antisymm ((infConv_le_add _ _ s_bar u_bar).trans ?_)
      (coe_sub_le_infConv_fenchelConjugate hf h hfx_top s_bar)
    rw [← EReal.coe_toReal hfu_top (hf.fenchelConjugate.ne_bot u_bar), hh_conj_eq,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [show ⟪x_bar, u_bar⟫_ℝ + ⟪x_bar, s_bar - u_bar⟫_ℝ = ⟪x_bar, s_bar⟫_ℝ by
      rw [← inner_add_right, add_sub_cancel]]
  have hgv_mem : ∀ i, v_bar i ∈ TauCeti.subdifferential (innerₗ (G i)) (g i) (L i x_bar - r i) :=
    fun i ↦ (hg i).mem_subdifferential_fenchelConjugate_iff.mp (hkt2 i)
  have hgx_top : ∀ i, g i (L i x_bar - r i) ≠ ⊤ :=
    fun i ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ (G i)) (hgv_mem i)
  have hgv_top : ∀ i, TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v_bar i) ≠ ⊤ :=
    fun i ↦ TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ (G i)) (hgv_mem i)
  let p_val : ℝ := (f x_bar).toReal + (∑ i, (g i (L i x_bar - r i)).toReal) +
    (h x_bar - ⟪x_bar, z⟫_ℝ)
  have hp_val : primalConvexObj z f g L r h x_bar = (p_val : EReal) :=
    primalConvexObj_eq_coe_of_finite z hf hg L r h hfx_top hgx_top
  have hd_val : dualConvexObj z f g L r h v_bar = ((-p_val : ℝ) : EReal) := by
    rw [dualConvexObj_apply]; change infConv _ _ s_bar + _ = _
    rw [hinf_eq, sum_dual_conj_eq_coe hg r hgv_top, ← EReal.coe_add]; congr 1
    have hsum_g := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      show (TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v_bar i)).toReal + ⟪v_bar i, r i⟫_ℝ =
        ⟪x_bar, (L i).adjoint (v_bar i)⟫_ℝ - (g i (L i x_bar - r i)).toReal by
        have hi := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
          (innerₗ (G i)) (hgv_mem i)
        rw [innerₗ_apply_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (v_bar i) (r i)] at hi; linarith
    rw [hsum_g, Finset.sum_sub_distrib, ← inner_sum]; dsimp only [s_bar, p_val]
    linarith [show ⟪x_bar, z - ∑ i, (L i).adjoint (v_bar i)⟫_ℝ +
        ⟪x_bar, ∑ i, (L i).adjoint (v_bar i)⟫_ℝ = ⟪x_bar, z⟫_ℝ by
      rw [← inner_add_right, sub_add_cancel]]
  have hmin_p := isMinOn_univ_of_zero_add_nonneg (primalConvexObj z f g L r h) hp_val fun x ↦
    hd_val ▸ nonneg_primalConvexObj_add_dualConvexObj z hf hg L r h x v_bar
  have hmin_d := isMinOn_univ_of_zero_add_nonneg (dualConvexObj z f g L r h) hd_val fun v ↦ by
    have h0 := nonneg_primalConvexObj_add_dualConvexObj z hf hg L r h x_bar v
    rw [hp_val, add_comm] at h0; simpa only [neg_neg] using h0
  exact ⟨isPrimalConvexSol_iff.mpr ⟨hmin_p, hp_val ▸ EReal.coe_ne_top p_val⟩,
    isDualConvexSol_iff.mpr ⟨hmin_d, hd_val ▸ EReal.coe_ne_top (-p_val)⟩,
    by rw [hp_val, hd_val, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]⟩

end OptimalityBridge

/-! ### Main Convergence Theorems for Primal-Dual Convex Optimization -/

section MainConvexConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

omit [∀ i, CompleteSpace (G i)] in
private lemma metricSupNorm_pos_and_bounds [Nontrivial H] {α : ℝ} (hα : 0 < α)
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n))) :
    0 < primalDualMetricSupNorm U U_dual ∧ (∀ n, ‖U n‖ ≤ primalDualMetricSupNorm U U_dual) ∧
      ∀ i n, ‖U_dual i n‖ ≤ primalDualMetricSupNorm U U_dual := by
  rw [primalDualMetricSupNorm_def]
  exact ⟨hα.trans_le (((hU 0).le_opNorm.trans (norm_le_primalDualStepNorm _ _)).trans
      (le_ciSup hU_bdd 0)),
    fun n ↦ (norm_le_primalDualStepNorm _ _).trans (le_ciSup hU_bdd n),
    fun i n ↦ (norm_dual_le_primalDualStepNorm _ _ i).trans (le_ciSup hU_bdd n)⟩

private lemma isMaximalMonotone_subdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → EReal} (hφ : InGamma0 φ) :
    IsMaximalMonotone (TauCeti.subdifferential (innerₗ E) φ) :=
  isMaximalMonotone_subdifferential hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous

/-- Convergence of the decoupled variable-metric primal-dual convex optimization solver under an
explicit uniform operator-norm bound $\|U_n\| \le \mu$ and $\|U_{i,n}\| \le \mu$ with step sizes
$\gamma_n \le \lambda < (\sqrt{10}\mu\beta)^{-1}$ and summable errors. -/
theorem primalDualConvex_convergence_of_opNorm_le {z : H} {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i}
    {v₀ : ℝ} (hv₀ : 0 < v₀) {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h))) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n)) (hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ)
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * μ * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop) {a1 b1 c1 : ℕ → H} (ha1 : Summable (fun n ↦ ‖a1 n‖))
    (hb1 : Summable (fun n ↦ ‖b1 n‖)) (hc1 : Summable (fun n ↦ ‖c1 n‖)) {a2 b2 c2 : ∀ i, ℕ → G i}
    (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖)) (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖))
    (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖)) (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H)
    (p2_init : PiLp 2 G) :
    let x := primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
      p2_init
    let p2 := primalDualConvexP2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
      p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_bar : H) (v_bar : PiLp 2 G),
        IsPrimalConvexSol z f g L r h x_bar ∧ IsDualConvexSol z f g L r h v_bar ∧
        (z - (∑ i, (L i).adjoint (v_bar i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) x_bar ∧
          ∀ i, L i x_bar - r i ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (v_bar i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (v_bar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (v_bar i))) := by
  obtain ⟨hsums, x_bar, v_bar, -, -, ⟨hkt1, hkt2_p⟩, hw1, hw2⟩ :=
    primalDualInclusion_convergence_of_opNorm_le (isMaximalMonotone_subdiff hf)
      (fun i ↦ isMaximalMonotone_subdiff (hg i)) hv₀
      (isMonotoneOperator_gradient_of_convexOn h_conv h_diff) h_lip hz hα hμ hη₀_nn hη₀_sum
      hηd_nn hηd_sum hU hU_norm hU_step hUd hUd_norm hUd_step hγ_pos hγ_le hlam hγ_liminf ha1 hb1
      hc1 ha2 hb2 hc2 x₀ v₀_init p1_init p2_init
  have hkt2 := fun i ↦ (hg i).mem_subdifferential_fenchelConjugate_iff.mpr (hkt2_p i)
  obtain ⟨hp, hd, -⟩ := primal_dual_convex_sol_of_kuhn_tucker hf hg h_conv h_diff hkt1 hkt2
  have heq := fun n ↦ primalDualConvex_eq_primalDualInclusion z L r h a1 b1 c1 a2 b2 c2 x₀ v₀_init
    p1_init p2_init hf hg hα hU hUd hγ_pos n
  simp_rw [fun n ↦ (heq n).1, fun n ↦ (heq n).2.1,
    fun n ↦ (heq n).2.2.2.2.2.2.1, fun n ↦ (heq n).2.2.2.2.2.2.2.1]
  exact ⟨hsums, x_bar, v_bar, hp, hd, ⟨hkt1, hkt2⟩, hw1, hw2⟩

/-- Supremum-form convergence of the decoupled variable-metric primal-dual convex solver. -/
theorem primalDualConvex_convergence [Nontrivial H] {z : H} {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i}
    {v₀ : ℝ} (hv₀ : 0 < v₀) {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h))) {α : ℝ}
    (hα : 0 < α) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * primalDualMetricSupNorm U U_dual * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop) {a1 b1 c1 : ℕ → H} (ha1 : Summable (fun n ↦ ‖a1 n‖))
    (hb1 : Summable (fun n ↦ ‖b1 n‖)) (hc1 : Summable (fun n ↦ ‖c1 n‖)) {a2 b2 c2 : ∀ i, ℕ → G i}
    (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖)) (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖))
    (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖)) (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H)
    (p2_init : PiLp 2 G) :
    let x := primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p1 :=
      primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p2 :=
      primalDualConvexP2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_bar : H) (v_bar : PiLp 2 G),
        IsPrimalConvexSol z f g L r h x_bar ∧ IsDualConvexSol z f g L r h v_bar ∧
        (z - (∑ i, (L i).adjoint (v_bar i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) x_bar ∧
          ∀ i, L i x_bar - r i ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (v_bar i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (v_bar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (v_bar i))) :=
  let ⟨hμ, hU_le, hUd_le⟩ := metricSupNorm_pos_and_bounds hα hU hU_bdd
  primalDualConvex_convergence_of_opNorm_le hf hg hv₀ h_conv h_diff h_lip hz hα hμ hη₀_nn hη₀_sum
    hηd_nn hηd_sum hU hU_le hU_step hUd hUd_le hUd_step hγ_pos hγ_le hlam hγ_liminf ha1 hb1 hc1 ha2
    hb2 hc2 x₀ v₀_init p1_init p2_init

/-- Error-free convergence of the decoupled variable-metric primal-dual convex solver under the
relaxed step-size ceiling $\lambda < (2\mu\beta)^{-1}$. -/
theorem primalDualConvex_errorFree_convergence_of_opNorm_le {z : H} {f : H → EReal}
    (hf : InGamma0 f) {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i}
    {r : ∀ i, G i} {v₀ : ℝ} (hv₀ : 0 < v₀) {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h))) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n)) (hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ)
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (2 * μ * primalDualBeta v₀ L)) (hγ_liminf : 0 < Filter.liminf γ atTop)
    (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G) :
    let z0 : ∀ i, ℕ → G i := fun _ _ ↦ 0
    let x := primalDualConvexX z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p2 := primalDualConvexP2 z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (xStar : H) (vStar : PiLp 2 G),
        IsPrimalConvexSol z f g L r h xStar ∧ IsDualConvexSol z f g L r h vStar ∧
        (z - (∑ i, (L i).adjoint (vStar i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) xStar ∧
          ∀ i, L i xStar - r i ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (vStar i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar i))) := by
  obtain ⟨hsums, xStar, vStar, -, -, ⟨hkt1, hkt2_p⟩, hw1, hw2⟩ :=
    primalDualInclusion_errorFree_convergence_of_opNorm_le (isMaximalMonotone_subdiff hf)
      (fun i ↦ isMaximalMonotone_subdiff (hg i)) hv₀
      (isMonotoneOperator_gradient_of_convexOn h_conv h_diff) h_lip hz hα hμ hη₀_nn hη₀_sum
      hηd_nn hηd_sum hU hU_norm hU_step hUd hUd_norm hUd_step hγ_pos hγ_le hlam hγ_liminf x₀
      v₀_init p1_init p2_init
  have hkt2 := fun i ↦ (hg i).mem_subdifferential_fenchelConjugate_iff.mpr (hkt2_p i)
  obtain ⟨hp, hd, -⟩ := primal_dual_convex_sol_of_kuhn_tucker hf hg h_conv h_diff hkt1 hkt2
  have heq := fun n ↦ primalDualConvex_eq_primalDualInclusion z L r h 0 0 0 (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init hf hg hα hU hUd hγ_pos n
  simp_rw [fun n ↦ (heq n).1, fun n ↦ (heq n).2.1,
    fun n ↦ (heq n).2.2.2.2.2.2.1, fun n ↦ (heq n).2.2.2.2.2.2.2.1]
  exact ⟨hsums, xStar, vStar, hp, hd, ⟨hkt1, hkt2⟩, hw1, hw2⟩

/-- Supremum-form error-free convergence of the decoupled variable-metric convex solver. -/
theorem primalDualConvex_errorFree_convergence [Nontrivial H] {z : H} {f : H → EReal}
    (hf : InGamma0 f) {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i}
    {r : ∀ i, G i} {v₀ : ℝ} (hv₀ : 0 < v₀) {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h))) {α : ℝ}
    (hα : 0 < α) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (2 * primalDualMetricSupNorm U U_dual * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop) (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H)
    (p2_init : PiLp 2 G) :
    let z0 : ∀ i, ℕ → G i := fun _ _ ↦ 0
    let x := primalDualConvexX z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p2 := primalDualConvexP2 z f g L r h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (xStar : H) (vStar : PiLp 2 G),
        IsPrimalConvexSol z f g L r h xStar ∧ IsDualConvexSol z f g L r h vStar ∧
        (z - (∑ i, (L i).adjoint (vStar i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) xStar ∧
          ∀ i, L i xStar - r i ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (vStar i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar i))) :=
  let ⟨hμ, hU_le, hUd_le⟩ := metricSupNorm_pos_and_bounds hα hU hU_bdd
  primalDualConvex_errorFree_convergence_of_opNorm_le hf hg hv₀ h_conv h_diff h_lip hz hα hμ hη₀_nn
    hη₀_sum hηd_nn hηd_sum hU hU_le hU_step hUd hUd_le hUd_step hγ_pos hγ_le hlam hγ_liminf x₀
    v₀_init p1_init p2_init

/-! ### Unshifted ($z = 0$, $r = 0$) Specializations -/

/-- Unshifted ($z = 0$, $r = 0$) convergence of the decoupled variable-metric convex solver under
an explicit operator-norm bound $\mu$. -/
theorem primalDualConvex_convergence_unshifted_of_opNorm_le {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i} {v₀ : ℝ} (hv₀ : 0 < v₀)
    {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h) (h_diff : Differentiable ℝ h)
    (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : (0 : H) ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L 0 (gradient h))) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n)) (hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ)
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * μ * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop) {a1 b1 c1 : ℕ → H} (ha1 : Summable (fun n ↦ ‖a1 n‖))
    (hb1 : Summable (fun n ↦ ‖b1 n‖)) (hc1 : Summable (fun n ↦ ‖c1 n‖)) {a2 b2 c2 : ∀ i, ℕ → G i}
    (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖)) (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖))
    (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖)) (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H)
    (p2_init : PiLp 2 G) :
    let x := primalDualConvexX 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
      p2_init
    let p2 := primalDualConvexP2 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
      p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x₀_lim : H) (v₀_lim : PiLp 2 G),
        IsPrimalConvexSolUnshifted f g L h x₀_lim ∧ IsDualConvexSolUnshifted f g L h v₀_lim ∧
        (-(∑ i, (L i).adjoint (v₀_lim i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) x₀_lim ∧
          ∀ i, L i x₀_lim ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (v₀_lim i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀_lim)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x₀_lim))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (v₀_lim i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (v₀_lim i))) :=
by
  obtain ⟨hsums, x₀_lim, v₀_lim, hp, hd, ⟨hkt1, hkt2⟩, hw1, hw2⟩ :=
    primalDualConvex_convergence_of_opNorm_le hf hg hv₀ h_conv h_diff h_lip hz hα hμ hη₀_nn hη₀_sum
      hηd_nn hηd_sum hU hU_norm hU_step hUd hUd_norm hUd_step hγ_pos hγ_le hlam hγ_liminf ha1 hb1
      hc1 ha2 hb2 hc2 x₀ v₀_init p1_init p2_init
  rw [isPrimalConvexSol_zero_iff] at hp; rw [isDualConvexSol_zero_iff] at hd; rw [zero_sub] at hkt1
  exact ⟨hsums, x₀_lim, v₀_lim, hp, hd, ⟨hkt1, fun i ↦ by simpa using hkt2 i⟩, hw1, hw2⟩

/-- Supremum-form unshifted ($z = 0$, $r = 0$) convergence of the decoupled convex solver. -/
theorem primalDualConvex_convergence_unshifted [Nontrivial H] {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i} {v₀ : ℝ} (hv₀ : 0 < v₀)
    {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h) (h_diff : Differentiable ℝ h)
    (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : (0 : H) ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L 0 (gradient h))) {α : ℝ}
    (hα : 0 < α) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * primalDualMetricSupNorm U U_dual * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop) {a1 b1 c1 : ℕ → H} (ha1 : Summable (fun n ↦ ‖a1 n‖))
    (hb1 : Summable (fun n ↦ ‖b1 n‖)) (hc1 : Summable (fun n ↦ ‖c1 n‖)) {a2 b2 c2 : ∀ i, ℕ → G i}
    (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖)) (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖))
    (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖)) (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H)
    (p2_init : PiLp 2 G) :
    let x := primalDualConvexX 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
      p2_init
    let p2 := primalDualConvexP2 0 f g L 0 h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
      p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x₀_lim : H) (v₀_lim : PiLp 2 G),
        IsPrimalConvexSolUnshifted f g L h x₀_lim ∧ IsDualConvexSolUnshifted f g L h v₀_lim ∧
        (-(∑ i, (L i).adjoint (v₀_lim i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) x₀_lim ∧
          ∀ i, L i x₀_lim ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (v₀_lim i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀_lim)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x₀_lim))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (v₀_lim i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (v₀_lim i))) :=
  let ⟨hμ, hU_le, hUd_le⟩ := metricSupNorm_pos_and_bounds hα hU hU_bdd
  primalDualConvex_convergence_unshifted_of_opNorm_le hf hg hv₀ h_conv h_diff h_lip hz hα hμ hη₀_nn
    hη₀_sum hηd_nn hηd_sum hU hU_le hU_step hUd hUd_le hUd_step hγ_pos hγ_le hlam hγ_liminf ha1 hb1
    hc1 ha2 hb2 hc2 x₀ v₀_init p1_init p2_init

/-- Error-free unshifted ($z = 0$, $r = 0$) convergence under $\lambda < (2\mu\beta)^{-1}$. -/
theorem primalDualConvex_errorFree_convergence_unshifted_of_opNorm_le {f : H → EReal}
    (hf : InGamma0 f) {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i}
    {v₀ : ℝ} (hv₀ : 0 < v₀) {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : (0 : H) ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L 0 (gradient h))) {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n)) (hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ)
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (2 * μ * primalDualBeta v₀ L)) (hγ_liminf : 0 < Filter.liminf γ atTop)
    (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G) :
    let z0 : ∀ i, ℕ → G i := fun _ _ ↦ 0
    let x := primalDualConvexX 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p2 := primalDualConvexP2 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (xStar₀ : H) (vStar₀ : PiLp 2 G),
        IsPrimalConvexSolUnshifted f g L h xStar₀ ∧ IsDualConvexSolUnshifted f g L h vStar₀ ∧
        (-(∑ i, (L i).adjoint (vStar₀ i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) xStar₀ ∧
          ∀ i, L i xStar₀ ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (vStar₀ i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar₀)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H xStar₀))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar₀ i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar₀ i))) :=
by
  obtain ⟨hsums, xStar₀, vStar₀, hp, hd, ⟨hkt1, hkt2⟩, hw1, hw2⟩ :=
    primalDualConvex_errorFree_convergence_of_opNorm_le hf hg hv₀ h_conv h_diff h_lip hz hα hμ
      hη₀_nn hη₀_sum hηd_nn hηd_sum hU hU_norm hU_step hUd hUd_norm hUd_step hγ_pos hγ_le hlam
      hγ_liminf x₀ v₀_init p1_init p2_init
  rw [isPrimalConvexSol_zero_iff] at hp; rw [isDualConvexSol_zero_iff] at hd; rw [zero_sub] at hkt1
  exact ⟨hsums, xStar₀, vStar₀, hp, hd, ⟨hkt1, fun i ↦ by simpa using hkt2 i⟩, hw1, hw2⟩

/-- Supremum-form error-free unshifted ($z = 0$, $r = 0$) convergence of the convex solver. -/
theorem primalDualConvex_errorFree_convergence_unshifted [Nontrivial H] {f : H → EReal}
    (hf : InGamma0 f) {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i}
    {v₀ : ℝ} (hv₀ : 0 < v₀) {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (h_lip : ∀ x y : H, ‖gradient h x - gradient h y‖ ≤ v₀ * ‖x - y‖)
    (hz : (0 : H) ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L 0 (gradient h))) {α : ℝ}
    (hα : 0 < α) {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n) (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1))) {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (2 * primalDualMetricSupNorm U U_dual * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop) (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H)
    (p2_init : PiLp 2 G) :
    let z0 : ∀ i, ℕ → G i := fun _ _ ↦ 0
    let x := primalDualConvexX 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let v := primalDualConvexV 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p1 := primalDualConvexP1 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    let p2 := primalDualConvexP2 0 f g L 0 h U U_dual γ 0 0 0 z0 z0 z0 x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (xStar₀ : H) (vStar₀ : PiLp 2 G),
        IsPrimalConvexSolUnshifted f g L h xStar₀ ∧ IsDualConvexSolUnshifted f g L h vStar₀ ∧
        (-(∑ i, (L i).adjoint (vStar₀ i)) ∈
            opAdd (TauCeti.subdifferential (innerₗ H) f) (ofFun (gradient h)) xStar₀ ∧
          ∀ i, L i xStar₀ ∈ TauCeti.subdifferential (innerₗ (G i))
            (TauCeti.fenchelConjugate (innerₗ (G i)) (g i)) (vStar₀ i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar₀)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H xStar₀))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar₀ i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop (𝓝 (toWeakSpace ℝ _ (vStar₀ i))) :=
  let ⟨hμ, hU_le, hUd_le⟩ := metricSupNorm_pos_and_bounds hα hU hU_bdd
  primalDualConvex_errorFree_convergence_unshifted_of_opNorm_le hf hg hv₀ h_conv h_diff h_lip hz
    hα hμ hη₀_nn hη₀_sum hηd_nn hηd_sum hU hU_le hU_step hUd hUd_le hUd_step hγ_pos hγ_le hlam
    hγ_liminf x₀ v₀_init p1_init p2_init

end MainConvexConvergence

/-! ### Attouch–Brezis Range Qualification Conditions -/

section RangeQualification

private lemma inGamma0_coe_of_convexOn_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (h_conv : ConvexOn ℝ Set.univ φ) (h_cont : Continuous φ) :
    InGamma0 (fun x ↦ (φ x : EReal)) := by
  refine ⟨⟨fun x ↦ EReal.coe_ne_bot (φ x), ⟨0, EReal.coe_ne_top (φ 0)⟩⟩,
    (continuous_coe_real_ereal.comp h_cont).lowerSemicontinuous, ?_⟩
  rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at h₁ h₂ ⊢
  exact (h_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))

private lemma sub_gradient_mem_subdifferential_of_mem_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} (hf : InGamma0 f) {h : H → ℝ}
    (h_diff : Differentiable ℝ h) {x_bar w : H}
    (hw : w ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ f x + (h x : EReal)) x_bar) :
    w - gradient h x_bar ∈ TauCeti.subdifferential (innerₗ H) f x_bar := by
  have hft_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hw
  have hfx_bar : f x_bar ≠ ⊤ := fun ht ↦ hft_top (by rw [ht, EReal.top_add_coe])
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.ne_bot hfx_bar]
  intro y hfy; rw [innerₗ_apply_apply, inner_sub_right]
  have hd_ray : HasDerivAt (fun t : ℝ ↦ h (x_bar + t • (y - x_bar)))
      ⟪gradient h x_bar, y - x_bar⟫_ℝ 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ x_bar + t • (y - x_bar)) (y - x_bar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x_bar)).const_add x_bar
    have hf0 : HasFDerivAt h (innerSL ℝ (gradient h x_bar)) (x_bar + (0 : ℝ) • (y - x_bar)) := by
      simpa using hasFDerivAt_innerSL_gradient h_diff x_bar
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hp
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (f x_bar).toReal - (f y).toReal + ⟪y - x_bar, w⟫_ℝ ≤
      t⁻¹ • (h (x_bar + (0 + t) • (y - x_bar)) - h (x_bar + (0 : ℝ) • (y - x_bar))) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    let xt := (1 - t) • x_bar + t • y
    have hxt_eq : x_bar + t • (y - x_bar) = xt := by
      simp only [xt, sub_smul, one_smul, smul_sub]; abel
    have hf_xt : f xt ≤ (((1 - t) * (f x_bar).toReal + t * (f y).toReal : ℝ) : EReal) := by
      simpa [xt] using hf.convex_epigraph (x := (x_bar, (f x_bar).toReal)) (y := (y, (f y).toReal))
        (by simp [EReal.coe_toReal hfx_bar (hf.ne_bot x_bar)])
        (by simp [EReal.coe_toReal hfy (hf.ne_bot y)])
        (a := 1 - t) (b := t) (by linarith) ht0.le (by ring)
    have hsub_xt := (TauCeti.add_le_of_mem_subdifferential (innerₗ H) hw xt).trans
      (add_le_add hf_xt (le_rfl : (h xt : EReal) ≤ (h xt : EReal)))
    have hxt_sub : xt - x_bar = t • (y - x_bar) := by rw [← hxt_eq, add_sub_cancel_left]
    conv_lhs at hsub_xt => rw [← EReal.coe_toReal hfx_bar (hf.ne_bot x_bar)]
    rw [innerₗ_apply_apply, hxt_sub, real_inner_smul_left, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_xt
    simp only [zero_add, zero_smul, add_zero, hxt_eq, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left
      (show t * ((f x_bar).toReal - (f y).toReal + ⟪y - x_bar, w⟫_ℝ) ≤ h xt - h x_bar by linarith)
      (inv_pos.2 ht0).le
    rwa [inv_mul_cancel_left₀ ht0.ne'] at hmul
  have hlim_le := ge_of_tendsto hd_ray.tendsto_slope_zero_right hev
  rw [real_inner_comm (y - x_bar) (gradient h x_bar)] at hlim_le; linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

/-- Strong-relative-interior Attouch–Brezis range qualification criterion: if the shifted primal
convex problem admits a solution and $(r_i)_i \in \mathrm{sri}(
\mathrm{compositeDomainDiff}(f,g,L))$, then
$z \in \mathrm{ran}(\partial f + \sum_i L_i^* (\partial g_i)(L_i \cdot - r_i) + \nabla h)$.
-/
theorem range_qualification_of_mem_strongRelInterior {z : H} {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i}
    {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h) (h_diff : Differentiable ℝ h)
    (hsol : ∃ x_bar : H, IsPrimalConvexSol z f g L r h x_bar)
    (hqual : WithLp.toLp 2 r ∈ strongRelInterior (compositeDomainDiff f g L)) :
    z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h)) := by
  obtain ⟨x_bar, hx_bar⟩ := hsol
  obtain ⟨hmin, _⟩ := isPrimalConvexSol_iff.mp hx_bar
  let f_tot : H → EReal := fun x ↦ f x + (h x : EReal)
  obtain ⟨x₀, hfx₀⟩ := hf.exists_ne_top
  have hh_gamma0 := inGamma0_coe_of_convexOn_continuous h_conv h_diff.continuous
  have hf_tot := hf.add_of_exists_ne_top hh_gamma0 ⟨x₀, hfx₀, EReal.coe_ne_top (h x₀)⟩
  have hdom_eq : compositeDomainDiff f_tot g L = compositeDomainDiff f g L := by
    ext w; simp only [mem_compositeDomainDiff_iff]
    exact exists_congr fun x ↦ and_congr_left fun _ ↦
      ⟨fun hft hfx ↦ hft (by dsimp only [f_tot]; rw [hfx, EReal.top_add_coe]),
        fun hfx ↦ EReal.add_ne_top hfx (EReal.coe_ne_top (h x))⟩
  have hobj_eq : (fun x ↦ f_tot x + (∑ i, g i (L i x - (WithLp.toLp 2 r) i)) - (⟪x, z⟫_ℝ : EReal)) =
      primalConvexObj z f g L r h := by
    ext x; rw [primalConvexObj_apply]
    change (f x + (h x : EReal)) + (∑ i, g i (L i x - r i)) - (⟪x, z⟫_ℝ : EReal) =
      f x + (∑ i, g i (L i x - r i)) + ((h x : EReal) - (⟪x, z⟫_ℝ : EReal))
    have hsg_bot : (∑ i, g i (L i x - r i)) ≠ ⊥ := sum_ereal_ne_bot_all fun i ↦ (hg i).ne_bot _
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.top_add_coe, EReal.top_add_of_ne_bot hsg_bot, sub_eq_add_neg,
        ← EReal.coe_neg, EReal.top_add_coe, ← EReal.coe_sub, EReal.top_add_coe]
    rcases eq_or_ne (∑ i, g i (L i x - r i)) ⊤ with hsg | hsg
    · rw [hsg, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨hf.ne_bot x, EReal.coe_ne_bot _⟩),
        EReal.add_top_of_ne_bot (hf.ne_bot x), sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe,
        ← EReal.coe_sub, EReal.top_add_coe]
    rw [← EReal.coe_toReal hfx (hf.ne_bot x), ← EReal.coe_toReal hsg hsg_bot,
      sub_eq_add_neg, ← EReal.coe_sub, ← EReal.coe_neg]
    simp only [← EReal.coe_add]; congr 1; ring
  obtain ⟨v, hv_sub, hz_sub⟩ := attouch_brezis_sum_comp_hilbert_of_isMinOn
    hf_tot hg L (WithLp.toLp 2 r) (hdom_eq.symm ▸ hqual) (hobj_eq.symm ▸ hmin)
  rw [mem_operatorRange_compositeInclusionOp_iff]
  exact ⟨x_bar, isPrimalInclusionSol_iff.mpr ⟨(z - ∑ i, (L i).adjoint (v i)) - gradient h x_bar,
    sub_gradient_mem_subdifferential_of_mem_add hf h_diff hz_sub, fun i ↦ v i, hv_sub, by abel⟩⟩

/-- Full-domain Attouch–Brezis range qualification criterion ($g_i(y) \ne +\infty$ for all $i,y$).
-/
theorem range_qualification_of_forall_ne_top {z : H} {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) (hg_dom : ∀ i y, g i y ≠ ⊤)
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (hsol : ∃ x_bar : H, IsPrimalConvexSol z f g L r h x_bar) :
    z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h)) :=
  range_qualification_of_mem_strongRelInterior hf hg h_conv h_diff hsol
    (mem_strongRelInterior_compositeDomainDiff_of_forall_ne_top L hf hg_dom (WithLp.toLp 2 r)).2

/-- Unshifted ($z = 0$, $r = 0$) full-domain Attouch–Brezis range qualification criterion. -/
theorem range_qualification_unshifted_of_forall_ne_top {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) (hg_dom : ∀ i y, g i y ≠ ⊤)
    {L : ∀ i, H →L[ℝ] G i} {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h)
    (h_diff : Differentiable ℝ h) (hsol : ∃ x_bar : H, IsPrimalConvexSolUnshifted f g L h x_bar) :
    (0 : H) ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L 0 (gradient h)) :=
  range_qualification_of_forall_ne_top hf hg hg_dom h_conv h_diff
    (let ⟨x_bar, hx⟩ := hsol; ⟨x_bar, isPrimalConvexSol_zero_iff.mpr hx⟩)

/-- Finite-dimensional relative-interior Attouch–Brezis range qualification criterion. -/
theorem range_qualification_of_mem_intrinsicInterior [FiniteDimensional ℝ H]
    [∀ i, FiniteDimensional ℝ (G i)] {z : H} {f : H → EReal} (hf : InGamma0 f)
    {g : ∀ i, G i → EReal} (hg : ∀ i, InGamma0 (g i)) {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i}
    {h : H → ℝ} (h_conv : ConvexOn ℝ Set.univ h) (h_diff : Differentiable ℝ h)
    (hsol : ∃ x_bar : H, IsPrimalConvexSol z f g L r h x_bar)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x : H | f x ≠ ⊤},
      ∀ i, L i x₀ - r i ∈ intrinsicInterior ℝ {y : G i | g i y ≠ ⊤}) :
    z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h)) :=
  range_qualification_of_mem_strongRelInterior hf hg h_conv h_diff hsol
    (mem_strongRelInterior_compositeDomainDiff_of_mem_intrinsicInterior
      L hf hg (WithLp.toLp 2 r) hri)

end RangeQualification

/-! ### Unshifted Display Counterexample and Intended-Domain Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := ((hasFDerivAt_id x).norm_sq).const_mul (2⁻¹ : ℝ)
  have heq : (2⁻¹ : ℝ) • (2 • innerSL ℝ x ∘SL ContinuousLinearMap.id ℝ E) =
      InnerProductSpace.toDual ℝ E x := by ext y; simp [smul_eq_mul]
  exact heq ▸ hd

private lemma differentiable_and_gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    ConvexOn ℝ Set.univ (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) ∧
      Differentiable ℝ (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) ∧
      (∀ x : E, gradient (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) x = x) ∧
      ∀ x y : E, ‖gradient (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) x -
        gradient (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) y‖ ≤ 1 * ‖x - y‖ := by
  have hconv : ConvexOn ℝ Set.univ (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) := by
    simpa only [one_div] using TauCeti.convexOn_half_mul_norm_sq (H := E) (L := 1) zero_le_one
  have hdiff : Differentiable ℝ (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) :=
    fun x ↦ (hasGradientAt_half_norm_sq x).differentiableAt
  have hgrad : ∀ x : E, gradient (fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2) x = x :=
    fun x ↦ (hasGradientAt_half_norm_sq x).gradient
  exact ⟨hconv, hdiff, hgrad, fun x y ↦ by rw [hgrad x, hgrad y, one_mul]⟩

private lemma sqrt_ten_lt_four : Real.sqrt 10 < 4 :=
  (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- Concrete Hilbert-space counterexample (`H = ℝ`, `ι = Fin 1`, `G _ = ℝ`, $f \equiv 0$,
$g_0 = h = \frac{1}{2}\|\cdot\|^2$, $L_0 = \mathrm{Id} \ne 0$, $z = 2$, $r_0 = 1$,
$U_n = U_{0,n} = \mathrm{Id}$, $\gamma_n = 1/10$, zero errors) satisfying all standing assumptions
of Problem 2 and the primal-dual convergence theorem whose iterates converge to
$(\bar{x}, \bar{v}) = (3/2, 1/2)$, solving `IsPrimalConvexSol` and `IsDualConvexSol` while failing
both literal unshifted displays (`¬ IsPrimalConvexSolUnshifted` and `¬ IsDualConvexSolUnshifted`).
-/
theorem primal_dual_unshifted_display_counterexample :
    let G : Fin 1 → Type := fun _ ↦ ℝ
    let z : ℝ := 2
    let f : ℝ → EReal := fun _ ↦ 0
    let g : ∀ i : Fin 1, G i → EReal := fun _ ↦ halfNormSq
    let L : ∀ i : Fin 1, ℝ →L[ℝ] G i := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let r : ∀ i : Fin 1, G i := fun _ ↦ 1
    let h : ℝ → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2
    let U : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let U_dual : ∀ i : Fin 1, ℕ → G i →L[ℝ] G i := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let γ : ℕ → ℝ := fun _ ↦ 1 / 10
    InGamma0 f ∧ (∀ i, InGamma0 (g i)) ∧ ConvexOn ℝ Set.univ h ∧ Differentiable ℝ h ∧
      (∀ x y : ℝ, ‖gradient h x - gradient h y‖ ≤ 1 * ‖x - y‖) ∧ L 0 ≠ 0 ∧
      z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ ℝ) f)
        (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h)) ∧
      (1 / 10 : ℝ) < 1 / (Real.sqrt 10 * 1 * primalDualBeta 1 L) ∧
      ∀ (x₀ p1_init : ℝ) (v₀_init p2_init : PiLp 2 G),
        let x := primalDualConvexX z f g L r h U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
        let v := primalDualConvexV z f g L r h U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
        ∃ (x_bar : ℝ) (v_bar : PiLp 2 G),
          Tendsto x atTop (𝓝 x_bar) ∧ (∀ i, Tendsto (fun n ↦ v n i) atTop (𝓝 (v_bar i))) ∧
          IsPrimalConvexSol z f g L r h x_bar ∧ IsDualConvexSol z f g L r h v_bar ∧
          ¬ IsPrimalConvexSolUnshifted f g L h x_bar ∧
          ¬ IsDualConvexSolUnshifted f g L h v_bar := by
  intro G z f g L r h U U_dual γ
  have hf : InGamma0 f := (show f = charIndicator (Set.univ : Set ℝ) by ext x; simp [f]) ▸
    inGamma0_charIndicator_iff.mpr ⟨⟨0, mem_univ 0⟩, isClosed_univ, convex_univ⟩
  have hg : ∀ i, InGamma0 (g i) := fun _ ↦ inGamma0_halfNormSq
  obtain ⟨hconv, hdiff, hgrad, hlip⟩ := differentiable_and_gradient_half_norm_sq (E := ℝ)
  have hL0 : L 0 ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [L] using DFunLike.congr_fun h0 1)
  have hz : z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ ℝ) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h)) := by
    rw [mem_operatorRange_compositeInclusionOp_iff]
    refine ⟨3 / 2, isPrimalInclusionSol_iff.mpr ⟨0, ?_, fun _ ↦ 1 / 2, fun _ ↦ ?_, ?_⟩⟩
    · rw [TauCeti.mem_subdifferential_iff]; simp [f]
    · change (1 / 2 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) halfNormSq (3 / 2 - 1)
      rw [subdifferential_halfNormSq]; norm_num
    · rw [Fin.sum_univ_one, hgrad (3 / 2)]; dsimp only [z, L]
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]; norm_num
  have hbeta : primalDualBeta 1 L = 2 := by
    rw [primalDualBeta_def, Fin.sum_univ_one]; simp only [L, ContinuousLinearMap.norm_id]; norm_num
  have hsqrt10 := sqrt_ten_lt_four
  have hstep_lt : (1 / 10 : ℝ) < 1 / (Real.sqrt 10 * 1 * primalDualBeta 1 L) := by
    rw [hbeta, lt_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hf, hg, hconv, hdiff, hlip, hL0, hz, hstep_lt, fun x₀ p1_init v₀_init p2_init ↦ ?_⟩
  have hlam1 : (1 / 10 : ℝ) < 1 / (2 * 1 * primalDualBeta 1 L) := by rw [hbeta]; norm_num
  have hγ_liminf : 0 < Filter.liminf γ atTop := by
    rw [(tendsto_const_nhds (x := (1 / 10 : ℝ))).liminf_eq]; norm_num
  obtain ⟨-, x_bar, v_bar, hp_sol, hd_sol, ⟨hkt1, hkt2⟩, ⟨hx_w, -⟩, hv_w⟩ :=
    primalDualConvex_errorFree_convergence_of_opNorm_le hf hg zero_lt_one hconv hdiff hlip hz
      zero_lt_one zero_lt_one (fun _ ↦ le_rfl) summable_zero (fun _ _ ↦ le_rfl)
      (fun _ ↦ summable_zero) (fun _ ↦ inPosSelfAdjointCone_id)
      (fun _ ↦ by simp [ContinuousLinearMap.norm_id]) (fun _ ↦ by simp [one_smul])
      (fun _ _ ↦ inPosSelfAdjointCone_id)
      (fun _ _ ↦ by simp [ContinuousLinearMap.norm_id])
      (fun _ _ ↦ by simp [one_smul]) (fun _ ↦ by norm_num [γ]) (fun _ ↦ le_rfl)
      hlam1 hγ_liminf x₀ v₀_init p1_init p2_init
  obtain ⟨u, hu_f, _, rfl, hu_eq⟩ : ∃ u ∈ TauCeti.subdifferential (innerₗ ℝ) f x_bar,
      ∃ w ∈ ofFun (gradient h) x_bar, u + w = z - ∑ i, (L i).adjoint (v_bar i) := hkt1
  have hu0 : u = 0 := by
    have hineq := ((TauCeti.mem_subdifferential_iff (innerₗ ℝ)).mp hu_f).2.2 (x_bar + u)
    simp only [f, zero_add, add_sub_cancel_left, innerₗ_apply_apply, RCLike.inner_apply,
      conj_trivial, EReal.coe_nonpos] at hineq
    nlinarith
  rw [hu0, zero_add, hgrad x_bar, Fin.sum_univ_one] at hu_eq
  dsimp only [z, L] at hu_eq
  rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hu_eq
  have hkt1_eq : (2 : ℝ) - v_bar 0 = x_bar := hu_eq.symm
  have hkt2_0 := hkt2 0
  change x_bar - 1 ∈ TauCeti.subdifferential (innerₗ ℝ)
    (TauCeti.fenchelConjugate (innerₗ ℝ) halfNormSq) (v_bar 0) at hkt2_0
  rw [fenchelConjugate_halfNormSq, subdifferential_halfNormSq, mem_singleton_iff] at hkt2_0
  have hx_bar : x_bar = 3 / 2 := by linarith [hkt1_eq, hkt2_0]
  have hv_bar0 : (v_bar 0 : ℝ) = 1 / 2 := by linarith [hkt1_eq, hkt2_0]
  have hnot_primal : ¬ IsPrimalConvexSolUnshifted f g L h x_bar := fun hp ↦ by
    obtain ⟨hmin, _⟩ := isPrimalConvexSolUnshifted_iff.mp hp
    have hle := isMinOn_univ_iff.mp hmin 0
    rw [primalConvexObjUnshifted_apply, primalConvexObjUnshifted_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, hx_bar] at hle
    simp only [f, g, L, h, ContinuousLinearMap.id_apply, halfNormSq_apply, Real.norm_eq_abs,
      sq_abs] at hle; norm_num at hle
  have hnot_dual : ¬ IsDualConvexSolUnshifted f g L h v_bar := fun hd ↦ by
    obtain ⟨hmin, _⟩ := isDualConvexSolUnshifted_iff.mp hd
    have hinf_nn : 0 ≤ infConv (TauCeti.fenchelConjugate (innerₗ ℝ) f)
        (TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (h x : EReal)))
        (-∑ i, (L i).adjoint (v_bar i)) :=
      le_infConv_iff.mpr fun w ↦ add_nonneg
        (by simpa [f] using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) f 0 w)
        (by
          simpa [h] using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
            (fun x : ℝ ↦ (h x : EReal)) 0 (-∑ i, (L i).adjoint (v_bar i) - w))
    have hd_vbar : ((1 / 8 : ℝ) : EReal) ≤ dualConvexObjUnshifted f g L h v_bar := by
      rw [dualConvexObjUnshifted_apply]
      have hsum_v : ∑ i, TauCeti.fenchelConjugate (innerₗ (G i)) (g i) (v_bar i) =
          ((1 / 8 : ℝ) : EReal) := by
        rw [Fin.sum_univ_one]; change TauCeti.fenchelConjugate (innerₗ ℝ) halfNormSq (v_bar 0) = _
        rw [fenchelConjugate_halfNormSq, hv_bar0, halfNormSq_apply, Real.norm_eq_abs, sq_abs]
        norm_num
      rw [hsum_v]; simpa using add_le_add_left hinf_nn ((1 / 8 : ℝ) : EReal)
    have hd_0 : dualConvexObjUnshifted f g L h 0 ≤ 0 := by
      rw [dualConvexObjUnshifted_apply]
      have hsum0 : (-∑ i : Fin 1, (L i).adjoint ((0 : PiLp 2 G) i)) = 0 := by simp
      have hg0 : ∑ i : Fin 1,
          TauCeti.fenchelConjugate (innerₗ (G i)) (g i) ((0 : PiLp 2 G) i) = 0 := by
        rw [Fin.sum_univ_one]; change TauCeti.fenchelConjugate (innerₗ ℝ) halfNormSq 0 = 0
        rw [fenchelConjugate_halfNormSq, halfNormSq_zero]
      rw [hsum0, hg0, add_zero]
      have hf0 : TauCeti.fenchelConjugate (innerₗ ℝ) f 0 ≤ 0 :=
        TauCeti.fenchelConjugate_le (innerₗ ℝ) (a := (0 : EReal)) fun _ ↦ by simp [f]
      have hh0 : TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (h x : EReal)) 0 ≤ 0 :=
        TauCeti.fenchelConjugate_le (innerₗ ℝ) (a := (0 : EReal)) fun x ↦ by
          rw [innerₗ_apply_apply, inner_zero_right, ← EReal.coe_sub, EReal.coe_nonpos]
          change 0 - (2⁻¹ : ℝ) * ‖x‖ ^ 2 ≤ 0; linarith [sq_nonneg ‖x‖]
      exact (infConv_le_add _ _ 0 0).trans (by simpa using add_le_add hf0 hh0)
    have hcontr := (hd_vbar.trans (isMinOn_univ_iff.mp hmin 0)).trans hd_0
    norm_num at hcontr
  exact ⟨x_bar, v_bar, tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_w,
    fun i ↦ tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hv_w i).1,
    hp_sol, hd_sol, hnot_primal, hnot_dual⟩

/-- Non-degenerate intended-domain witness instantiating `primalDualConvex_convergence` and
`range_qualification_of_forall_ne_top` on $H = \mathbb{R}^2$, $\iota = \mathrm{Fin}\,1$,
$G_0 = \mathbb{R}^2$ with nonsmooth $f = \iota_{\overline{B}(0,1)}$, nonsmooth $g_0 = \|\cdot\|$,
smooth $h = \frac{1}{2}\|\cdot\|^2$, nonzero $L_0 = \mathrm{Id}$, nonzero shifts $z, r_0 \ne 0$,
time-varying metrics, non-constant step sizes, and nonzero summable errors. -/
theorem primalDualConvex_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let G : Fin 1 → Type := fun _ ↦ H
    let e₀ : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
    let z : H := e₀
    let f : H → EReal := charIndicator (Metric.closedBall 0 1)
    let g : ∀ i : Fin 1, G i → EReal := fun _ y ↦ (‖y‖ : EReal)
    let L : ∀ i : Fin 1, H →L[ℝ] G i := fun _ ↦ ContinuousLinearMap.id ℝ H
    let r : ∀ i : Fin 1, G i := fun _ ↦ e₀
    let h : H → ℝ := fun x ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2
    let U : ℕ → H →L[ℝ] H := fun n ↦ (1 + (2⁻¹ : ℝ) ^ (n + 1)) • ContinuousLinearMap.id ℝ H
    let U_dual : ∀ i : Fin 1, ℕ → G i →L[ℝ] G i :=
      fun _ n ↦ (1 + (2⁻¹ : ℝ) ^ (n + 2)) • ContinuousLinearMap.id ℝ H
    let γ : ℕ → ℝ := fun n ↦ 1 / 20 - (1 / 40) * (2⁻¹ : ℝ) ^ n
    let a1 : ℕ → H := fun n ↦ (2⁻¹ : ℝ) ^ n • e₀
    let b1 : ℕ → H := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₀
    let c1 : ℕ → H := fun n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₀
    let a2 : ∀ i : Fin 1, ℕ → G i := fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₀
    let b2 : ∀ i : Fin 1, ℕ → G i := fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₀
    let c2 : ∀ i : Fin 1, ℕ → G i := fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 3) • e₀
    InGamma0 f ∧ (∀ i, InGamma0 (g i)) ∧ ConvexOn ℝ Set.univ h ∧ Differentiable ℝ h ∧
      L 0 ≠ 0 ∧ z ≠ 0 ∧ r 0 ≠ 0 ∧ U 0 ≠ U 1 ∧ U_dual 0 0 ≠ U_dual 0 1 ∧ a1 0 ≠ 0 ∧ a2 0 0 ≠ 0 ∧
      z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
        (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h)) ∧
      ∀ (x₀ p1_init : H) (v₀_init p2_init : PiLp 2 G),
        let x := primalDualConvexX z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
          p2_init
        let v := primalDualConvexV z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
          p2_init
        let p1 := primalDualConvexP1 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
          p2_init
        let p2 := primalDualConvexP2 z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init
          p2_init
        (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
          ∃ (x_bar : H) (v_bar : PiLp 2 G),
            IsPrimalConvexSol z f g L r h x_bar ∧ IsDualConvexSol z f g L r h v_bar ∧
            (Tendsto x atTop (𝓝 x_bar) ∧ Tendsto p1 atTop (𝓝 x_bar)) ∧
            ∀ i, Tendsto (fun n ↦ v n i) atTop (𝓝 (v_bar i)) ∧
              Tendsto (fun n ↦ p2 n i) atTop (𝓝 (v_bar i)) := by
  intro H G e₀ z f g L r h U U_dual γ a1 b1 c1 a2 b2 c2
  have hf : InGamma0 f := inGamma0_charIndicator_iff.mpr
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall, convex_closedBall 0 1⟩
  have hg : ∀ i, InGamma0 (g i) :=
    fun _ ↦ inGamma0_coe_of_convexOn_continuous convexOn_univ_norm continuous_norm
  obtain ⟨hconv, hdiff, _, hlip⟩ := differentiable_and_gradient_half_norm_sq (E := H)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hL0 : L 0 ≠ 0 := fun h0 ↦ he₀_ne (by simpa [L] using DFunLike.congr_fun h0 e₀)
  have hne_smul {c₁ c₂ : ℝ} (hc : c₁ - c₂ ≠ 0) (heq : c₁ • ContinuousLinearMap.id ℝ H =
      c₂ • ContinuousLinearMap.id ℝ H) : False := by
    have hv := DFunLike.congr_fun heq e₀; simp only [smul_apply, ContinuousLinearMap.id_apply] at hv
    exact he₀_ne ((smul_eq_zero.mp (by rw [sub_smul, hv, sub_self])).resolve_left hc)
  have hU01 : U 0 ≠ U 1 := fun h0 ↦ hne_smul (by norm_num) h0
  have hUd01 : U_dual 0 0 ≠ U_dual 0 1 := fun h0 ↦ hne_smul (by norm_num) h0
  have ha1_0 : a1 0 ≠ 0 := by simpa [a1] using he₀_ne
  have ha2_0 : a2 0 0 ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have hsol_ex : ∃ x_bar : H, IsPrimalConvexSol z f g L r h x_bar := by
    let φ : H → ℝ := fun x ↦ ‖x - e₀‖ + (h x - ⟪x, z⟫_ℝ)
    obtain ⟨x_bar, hx_mem, hx_min⟩ := (isCompact_closedBall (0 : H) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ ((continuous_id.sub continuous_const).norm.add
        (hdiff.continuous.sub (continuous_id.inner continuous_const))).continuousOn
    have hobj_mem : ∀ x ∈ Metric.closedBall (0 : H) 1,
        primalConvexObj z f g L r h x = (φ x : EReal) := fun x hx ↦ by
      rw [primalConvexObj_apply, Fin.sum_univ_one]
      change f x + g 0 (L 0 x - r 0) + ((h x : EReal) - (⟪x, z⟫_ℝ : EReal)) = _
      dsimp only [f, g, L, r]; rw [charIndicator_of_mem hx, zero_add, ContinuousLinearMap.id_apply,
        ← EReal.coe_sub, ← EReal.coe_add]
    refine ⟨x_bar, isPrimalConvexSol_iff.mpr
      ⟨isMinOn_univ_iff.mpr fun x ↦ ?_, hobj_mem x_bar hx_mem ▸ EReal.coe_ne_top _⟩⟩
    by_cases hx : x ∈ Metric.closedBall (0 : H) 1
    · rw [hobj_mem x_bar hx_mem, hobj_mem x hx, EReal.coe_le_coe_iff]
      exact isMinOn_iff.mp hx_min x hx
    · rw [hobj_mem x_bar hx_mem, primalConvexObj_apply, Fin.sum_univ_one]
      change (φ x_bar : EReal) ≤ f x + g 0 (L 0 x - r 0) + ((h x : EReal) - (⟪x, z⟫_ℝ : EReal))
      dsimp only [f, g, L, r]; rw [charIndicator_of_notMem hx, ContinuousLinearMap.id_apply,
        EReal.top_add_coe, ← EReal.coe_sub, EReal.top_add_coe]; exact le_top
  have hz : z ∈ operatorRange (compositeInclusionOp (TauCeti.subdifferential (innerₗ H) f)
      (fun i ↦ TauCeti.subdifferential (innerₗ (G i)) (g i)) L r (gradient h)) :=
    range_qualification_of_forall_ne_top hf hg (fun _ y ↦ EReal.coe_ne_top ‖y‖) hconv hdiff hsol_ex
  have hgeom : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpow_sum (k : ℕ) : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + k)) :=
    (hgeom.mul_right ((2⁻¹ : ℝ) ^ k)).congr fun n ↦ (pow_add 2⁻¹ n k).symm
  have hcone (k n : ℕ) :
      InPosSelfAdjointCone 1 ((1 + (2⁻¹ : ℝ) ^ (n + k)) • ContinuousLinearMap.id ℝ H) :=
    ((inPosSelfAdjointCone_id (H := H)).smul (by positivity)).mono
      (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + k) by positivity])
  have hnorm_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
      ‖(1 + (2⁻¹ : ℝ) ^ (n + k)) • ContinuousLinearMap.id ℝ H‖ ≤ 3 / 2 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
    have hp := pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (by omega : 1 ≤ n + k)
    norm_num at hp; linarith
  have hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)) :=
    ⟨3 / 2, by
      rintro _ ⟨n, rfl⟩
      exact primalDualStepNorm_le (hnorm_le 1 le_rfl n) (fun _ ↦ hnorm_le 2 (by omega) n)⟩
  have hstep_gen (k n : ℕ) (x : H) :
      ⟪((1 + (2⁻¹ : ℝ) ^ (n + k)) • ContinuousLinearMap.id ℝ H) x, x⟫_ℝ ≤
        ⟪((1 + (2⁻¹ : ℝ) ^ (n + k)) •
          ((1 + (2⁻¹ : ℝ) ^ (n + 1 + k)) • ContinuousLinearMap.id ℝ H)) x, x⟫_ℝ := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hc : (1 + (2⁻¹ : ℝ) ^ (n + k)) ≤
        (1 + (2⁻¹ : ℝ) ^ (n + k)) * (1 + (2⁻¹ : ℝ) ^ (n + 1 + k)) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1 + k) by positivity])
    nlinarith [sq_nonneg ‖x‖]
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by
    dsimp only [γ]; linarith [pow_le_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (n := n)]
  have hγ_le : ∀ n, γ n ≤ 1 / 20 :=
    fun n ↦ by dsimp only [γ]; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity]
  have hbeta : primalDualBeta 1 L = 2 := by
    rw [primalDualBeta_def, Fin.sum_univ_one]; simp only [L, ContinuousLinearMap.norm_id]; norm_num
  have hlam : (1 / 20 : ℝ) <
      1 / (Real.sqrt 10 * primalDualMetricSupNorm U U_dual * primalDualBeta 1 L) := by
    have hsup_le : primalDualMetricSupNorm U U_dual ≤ 3 / 2 := by
      rw [primalDualMetricSupNorm_def]
      exact ciSup_le fun n ↦
        primalDualStepNorm_le (hnorm_le 1 le_rfl n) (fun _ ↦ hnorm_le 2 (by omega) n)
    have hsup_pos : 0 < primalDualMetricSupNorm U U_dual :=
      (metricSupNorm_pos_and_bounds zero_lt_one (hcone 1) hU_bdd).1
    rw [hbeta, lt_div_iff₀ (by positivity)]; nlinarith [sqrt_ten_lt_four]
  have hγ_liminf : 0 < Filter.liminf γ atTop := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 40 : ℝ) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 40 : ℝ)
    rw [((tendsto_const_nhds (x := (1 / 20 : ℝ))).sub h0).liminf_eq]; norm_num
  have herr_sum (k : ℕ) : Summable (fun n ↦ ‖(2⁻¹ : ℝ) ^ (n + k) • e₀‖) :=
    (hpow_sum k).congr fun n ↦ by simp [norm_smul, he₀_norm]
  refine ⟨hf, hg, hconv, hdiff, hL0, he₀_ne, he₀_ne, hU01, hUd01, ha1_0, ha2_0, hz,
    fun x₀ p1_init v₀_init p2_init ↦ ?_⟩
  obtain ⟨hsums, x_bar, v_bar, hprimal, hdual, -, ⟨hx_w, hp1_w⟩, hdual_w⟩ :=
    primalDualConvex_convergence (H := H) (G := G) (z := z) (f := f) (g := g) (L := L) (r := r)
      (h := h) (U := U) (U_dual := U_dual) (γ := γ) (a1 := a1) (b1 := b1) (c1 := c1)
      (a2 := a2) (b2 := b2) (c2 := c2) hf hg zero_lt_one hconv hdiff hlip hz zero_lt_one
      (fun _ ↦ by positivity) (hpow_sum 1) (fun _ _ ↦ by positivity) (fun _ ↦ hpow_sum 2)
      (hcone 1) (fun n x ↦ hstep_gen 1 n x) (fun _ ↦ hcone 2) (fun _ n x ↦ hstep_gen 2 n x)
      hU_bdd hγ_pos hγ_le hlam hγ_liminf (herr_sum 0) (herr_sum 1) (herr_sum 2)
      (fun _ ↦ herr_sum 1) (fun _ ↦ herr_sum 2) (fun _ ↦ herr_sum 3) x₀ v₀_init p1_init p2_init
  exact ⟨hsums, x_bar, v_bar, hprimal, hdual,
    ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_w,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp1_w⟩,
    fun i ↦ ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).1,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).2⟩⟩

end CounterexampleAndWitness

end Papers.arxiv_2207_11107
