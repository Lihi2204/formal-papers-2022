module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cody Karcher and Robert Haimes, "A Method of Sequential Log-Convex Programming for Engineering
Design", arXiv:2201.08436 (v1), https://arxiv.org/abs/2201.08436. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Papers.arxiv_2201_08436.Subproblem

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Reduced Lagrangian, Damped BFGS Update, Relaxed Subproblem, and SLCP Algorithm

Formalization of Sections 3.2 and 4 of Cody Karcher and Robert Haimes,
*A Method of Sequential Log-Convex Programming for Engineering Design*
(`arXiv:2201.08436v1`, `slcp.tex`):

1. **Full vs. Reduced Lagrangian (Section 3.2, Equation `\ref{reducedLagrangian}`)**:
   defines the full log-space Lagrangian `fullLagrangian` (including posynomial and monomial
   multipliers) and the SLCP Reduced Lagrangian `reducedLagrangian` (excluding exact posynomial and
   monomial constraints), proves their Fréchet derivative formulas, proves that
   `reducedLagrangian` equals `logTransform P.obj` on purely GP-compatible problems (no black-box
   constraints), and characterizes the exact difference between the full and reduced Lagrangians.
2. **Modified Damped BFGS Update (Section 4, Equation `\ref{modifiedBFGS}`)**:
   specializes Powell's `0.2`-damped BFGS update (`Optimization.dampedBfgsUpdate (1 / 5)`) to the
   Reduced Lagrangian gradient difference `z_k = ∇L_R(y_{k+1}, μ_{k+1}) - ∇L_R(y_k, μ_{k+1})` and
   step `s_k = α_k d_y`, proving exact equivalence with Equation `\ref{modifiedBFGS}`, hereditary
   positive definiteness (`posDef_slcpBfgsUpdate`), symmetry, secant equation, determinant lower
   bound `(1 / 5) * B.det ≤ (slcpBfgsUpdate B s z).det`, and strict descent.
3. **Relaxed SLCP Subproblem (Section 4, Equation `\ref{slcp_sp_relaxed}`)**:
   defines the slack-relaxed objective with quadratic penalty `K * ∑ σ_i^2`, proves global
   convexity (for `B.PosSemidef` and `0 ≤ K`) and strict convexity (for `B.PosDef` and `0 < K`),
   proves that the relaxed feasible set is convex and **unconditionally nonempty** (for every
   `yₖ`, `d`, there exists an explicit slack tuple making `(d, σ)` feasible, resolving inconsistent
   constraints), and shows exact embedding of unrelaxed feasible steps at `σ = 0`.
4. **Algorithm 1 (`\label{alg:slcp}`) State Transition**:
   models the algorithmic state `(y, μ, B)` and proves invariant preservation along iterations:
   `coordExp y_k ∈ positiveOrthant ι` and hereditary positive definiteness of `B_k` from `B_0 = I`,
   together with unconditional existence and uniqueness of the relaxed SLCP subproblem solution
   at each iteration (`existsUnique_isRelaxedSLCPSubOpt_of_posDef`).

## Main declarations

- `Papers.arxiv_2201_08436.SLCPProblem.fullLagrangian`,
  `Papers.arxiv_2201_08436.SLCPProblem.reducedLagrangian`,
  `Papers.arxiv_2201_08436.SLCPProblem.reducedLagrangian_eq_logTransform_obj_of_isEmpty`,
  `Papers.arxiv_2201_08436.SLCPProblem.fullLagrangian_sub_reducedLagrangian`,
  `Papers.arxiv_2201_08436.SLCPProblem.hasFDerivAt_reducedLagrangian`.
- `Papers.arxiv_2201_08436.SLCPProblem.slcpDampingTheta`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpDampedVec`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpBfgsUpdate`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpDampingTheta_eq_piecewise`,
  `Papers.arxiv_2201_08436.SLCPProblem.posDef_slcpBfgsUpdate`,
  `Papers.arxiv_2201_08436.SLCPProblem.isSymm_slcpBfgsUpdate`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpBfgsUpdate_mulVec`,
  `Papers.arxiv_2201_08436.SLCPProblem.det_slcpBfgsUpdate_ge`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpBfgsUpdate_descent`.
- `Papers.arxiv_2201_08436.SLCPProblem.RelaxedSlack`,
  `Papers.arxiv_2201_08436.SLCPProblem.relaxedSubproblemObj`,
  `Papers.arxiv_2201_08436.SLCPProblem.IsRelaxedSLCPFeasible`,
  `Papers.arxiv_2201_08436.SLCPProblem.relaxedSLCPFeasibleSet`,
  `Papers.arxiv_2201_08436.SLCPProblem.isClosed_relaxedSLCPFeasibleSet`,
  `Papers.arxiv_2201_08436.SLCPProblem.convexOn_univ_relaxedSubproblemObj`,
  `Papers.arxiv_2201_08436.SLCPProblem.strictConvexOn_univ_relaxedSubproblemObj`,
  `Papers.arxiv_2201_08436.SLCPProblem.convex_relaxedSLCPFeasibleSet`,
  `Papers.arxiv_2201_08436.SLCPProblem.exists_isRelaxedSLCPFeasible`,
  `Papers.arxiv_2201_08436.SLCPProblem.isRelaxedSLCPFeasible_zero_iff`,
  `Papers.arxiv_2201_08436.SLCPProblem.IsRelaxedSLCPSubOpt`,
  `Papers.arxiv_2201_08436.SLCPProblem.eq_of_isRelaxedSLCPSubOpt_of_posDef`,
  `Papers.arxiv_2201_08436.SLCPProblem.existsUnique_isRelaxedSLCPSubOpt_of_posDef`,
  `Papers.arxiv_2201_08436.SLCPProblem.IsRelaxedSLCPFeasibleIneqMono`,
  `Papers.arxiv_2201_08436.SLCPProblem.relaxed_monomial_ineq_weaker_than_eq_witness`.
- `Papers.arxiv_2201_08436.SLCPProblem.SLCPState`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpInit`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpInit_posDef`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpStep`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpStep_posDef`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpStep_primal_mem_positiveOrthant`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpNextState`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpNextState_invariants`.

## Source correspondence

- `slcp.tex` (`arXiv:2201.08436v1`):
  - Sec. 3.2, Eq. `\ref{reducedLagrangian}`: `fullLagrangian`, `reducedLagrangian`,
    `reducedLagrangian_eq_logTransform_obj_of_isEmpty`, `hasFDerivAt_reducedLagrangian`.
  - Sec. 4, Eq. `\ref{modifiedBFGS}`: `slcpDampingTheta`, `slcpDampedVec`, `slcpBfgsUpdate`,
    `slcpDampingTheta_eq_piecewise`, `posDef_slcpBfgsUpdate`, `det_slcpBfgsUpdate_ge`,
    `slcpBfgsUpdate_descent`.
  - Sec. 4, Eq. `\ref{slcp_sp_relaxed}`: `RelaxedSlack`, `relaxedSubproblemObj`,
    `IsRelaxedSLCPFeasible`, `convexOn_univ_relaxedSubproblemObj`,
    `convex_relaxedSLCPFeasibleSet`, `exists_isRelaxedSLCPFeasible`,
    `isRelaxedSLCPFeasible_zero_iff`, `existsUnique_isRelaxedSLCPSubOpt_of_posDef`.
  - Sec. 4, Algorithm 1 (`\label{alg:slcp}`): `SLCPState`, `slcpInit`, `slcpInit_posDef`,
    `slcpStep`, `slcpStep_posDef`, `slcpStep_primal_mem_positiveOrthant`,
    `slcpNextState`, `slcpNextState_invariants`.
-/

@[expose] public section

open Matrix Set BigOperators Optimization

namespace Papers.arxiv_2201_08436

namespace SLCPProblem

/-! ### 1. Full and Reduced Lagrangians (Section 3.2) -/

section Lagrangians

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ιIneq] [Fintype ιEq]

/-- The **Reduced Lagrangian** $\mathcal{L}_R(y, \mu_g, \mu_h)$ of `P` in log-space
(Equation `\ref{reducedLagrangian}`): omits the exactly represented posynomial and monomial
constraints, retaining only the objective and the linearized general constraints `ineqCon` and
`eqCon`. -/
noncomputable def reducedLagrangian (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (μIneq : ιIneq → ℝ) (μEq : ιEq → ℝ) (y : ι → ℝ) : ℝ :=
  logTransform P.obj y +
    (∑ i : ιIneq, μIneq i * logTransform (P.ineqCon i) y) +
    (∑ j : ιEq, μEq j * logTransform (P.eqCon j) y)

/-- Definitional unfolding of `SLCPProblem.reducedLagrangian`. -/
lemma reducedLagrangian_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (μIneq : ιIneq → ℝ) (μEq : ιEq → ℝ) (y : ι → ℝ) :
    P.reducedLagrangian μIneq μEq y =
      logTransform P.obj y +
        (∑ i : ιIneq, μIneq i * logTransform (P.ineqCon i) y) +
        (∑ j : ιEq, μEq j * logTransform (P.eqCon j) y) := rfl

/-- On a purely GP-compatible problem (no general black-box constraints), the Reduced Lagrangian
reduces identically to the log-transformed objective `logTransform P.obj y`, containing zero
constraint curvature terms. -/
theorem reducedLagrangian_eq_logTransform_obj_of_isEmpty [IsEmpty ιIneq] [IsEmpty ιEq]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (μIneq : ιIneq → ℝ) (μEq : ιEq → ℝ) (y : ι → ℝ) :
    P.reducedLagrangian μIneq μEq y = logTransform P.obj y := by
  simp [reducedLagrangian_def]

/-- Fréchet derivative of the Reduced Lagrangian `P.reducedLagrangian μIneq μEq` at `y`. -/
theorem hasFDerivAt_reducedLagrangian [Finite ι] (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (μIneq : ιIneq → ℝ) (μEq : ιEq → ℝ) {y : ι → ℝ}
    {Lf : (ι → ℝ) →L[ℝ] ℝ} {Lg : ιIneq → (ι → ℝ) →L[ℝ] ℝ} {Lh : ιEq → (ι → ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt (logTransform P.obj) Lf y)
    (hg : ∀ i, HasFDerivAt (logTransform (P.ineqCon i)) (Lg i) y)
    (hh : ∀ j, HasFDerivAt (logTransform (P.eqCon j)) (Lh j) y) :
    HasFDerivAt (P.reducedLagrangian μIneq μEq)
      (Lf + (∑ i : ιIneq, μIneq i • Lg i) + (∑ j : ιEq, μEq j • Lh j)) y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : P.reducedLagrangian μIneq μEq =
      fun z ↦ logTransform P.obj z +
        (∑ i : ιIneq, μIneq i * logTransform (P.ineqCon i) z) +
        (∑ j : ιEq, μEq j * logTransform (P.eqCon j) z) := rfl
  rw [heq]
  have h1 : HasFDerivAt (fun z ↦ ∑ i : ιIneq, μIneq i * logTransform (P.ineqCon i) z)
      (∑ i : ιIneq, μIneq i • Lg i) y :=
    HasFDerivAt.fun_sum fun i _ ↦ (hg i).const_mul (μIneq i)
  have h2 : HasFDerivAt (fun z ↦ ∑ j : ιEq, μEq j * logTransform (P.eqCon j) z)
      (∑ j : ιEq, μEq j • Lh j) y :=
    HasFDerivAt.fun_sum fun j _ ↦ (hh j).const_mul (μEq j)
  exact (hf.add h1).add h2

/-- The **full log-space Lagrangian** $\mathcal{L}(y, \mu_p, \mu_m, \mu_g, \mu_h)$ including
posynomial and monomial multipliers (Section 3.2). -/
noncomputable def fullLagrangian [Fintype ι] [∀ r, Fintype (κPosy r)]
    [Fintype ιPosy] [Fintype ιMono]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (μPosy : ιPosy → ℝ) (μMono : ιMono → ℝ) (μIneq : ιIneq → ℝ) (μEq : ιEq → ℝ)
    (y : ι → ℝ) : ℝ :=
  P.reducedLagrangian μIneq μEq y +
    (∑ r : ιPosy, μPosy r * logTransform (P.posyCon r).eval y) +
    (∑ s : ιMono, μMono s * logTransform (P.monoCon s).eval y)

/-- Definitional unfolding of `SLCPProblem.fullLagrangian`. -/
lemma fullLagrangian_def [Fintype ι] [∀ r, Fintype (κPosy r)]
    [Fintype ιPosy] [Fintype ιMono]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (μPosy : ιPosy → ℝ) (μMono : ιMono → ℝ) (μIneq : ιIneq → ℝ) (μEq : ιEq → ℝ)
    (y : ι → ℝ) :
    P.fullLagrangian μPosy μMono μIneq μEq y =
      P.reducedLagrangian μIneq μEq y +
        (∑ r : ιPosy, μPosy r * logTransform (P.posyCon r).eval y) +
        (∑ s : ιMono, μMono s * logTransform (P.monoCon s).eval y) := rfl

/-- Exact difference between the full Lagrangian and the Reduced Lagrangian: the omitted terms are
precisely the posynomial and monomial log-space constraint contributions. -/
theorem fullLagrangian_sub_reducedLagrangian [Fintype ι] [∀ r, Fintype (κPosy r)]
    [Fintype ιPosy] [Fintype ιMono]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (μPosy : ιPosy → ℝ) (μMono : ιMono → ℝ) (μIneq : ιIneq → ℝ) (μEq : ιEq → ℝ)
    (y : ι → ℝ) :
    P.fullLagrangian μPosy μMono μIneq μEq y - P.reducedLagrangian μIneq μEq y =
      (∑ r : ιPosy, μPosy r * logTransform (P.posyCon r).eval y) +
        (∑ s : ιMono, μMono s * logTransform (P.monoCon s).eval y) := by
  rw [fullLagrangian_def]
  ring

end Lagrangians

/-! ### 2. Modified Damped BFGS Update (Section 4, Equation `\ref{modifiedBFGS}`) -/

section DampedBFGS

variable {ι : Type*} [Fintype ι]

/-- Powell's `0.2`-damping scalar $\theta_k$ in Equation `\ref{modifiedBFGS}`. -/
noncomputable def slcpDampingTheta (B : Matrix ι ι ℝ) (s z : ι → ℝ) : ℝ :=
  powellDampingTheta (1 / 5) B s z

/-- Definitional unfolding of `SLCPProblem.slcpDampingTheta`. -/
lemma slcpDampingTheta_def (B : Matrix ι ι ℝ) (s z : ι → ℝ) :
    slcpDampingTheta B s z = powellDampingTheta (1 / 5) B s z := rfl

/-- Piecewise formula matching Equation `\ref{modifiedBFGS}` verbatim:
$\theta_k = 1$ if $s^\top z \ge 0.2 s^\top B s$, and
$\theta_k = (0.8 s^\top B s) / (s^\top B s - s^\top z)$ otherwise. -/
theorem slcpDampingTheta_eq_piecewise (B : Matrix ι ι ℝ) (s z : ι → ℝ) :
    slcpDampingTheta B s z =
      if (1 / 5 : ℝ) * (s ⬝ᵥ (B *ᵥ s)) ≤ s ⬝ᵥ z then 1
      else ((4 / 5 : ℝ) * (s ⬝ᵥ (B *ᵥ s))) / (s ⬝ᵥ (B *ᵥ s) - s ⬝ᵥ z) := by
  rw [slcpDampingTheta_def, powellDampingTheta_def, dotProduct_comm z s]
  split_ifs with h
  · rfl
  · congr 1
    ring

/-- Powell's damped gradient difference vector $r_k = \theta_k z_k + (1 - \theta_k) B_k s_k$
in Equation `\ref{modifiedBFGS}`. -/
noncomputable def slcpDampedVec (B : Matrix ι ι ℝ) (s z : ι → ℝ) : ι → ℝ :=
  powellDampedVec (1 / 5) B s z

/-- Definitional unfolding of `SLCPProblem.slcpDampedVec`. -/
lemma slcpDampedVec_def (B : Matrix ι ι ℝ) (s z : ι → ℝ) :
    slcpDampedVec B s z =
      slcpDampingTheta B s z • z + (1 - slcpDampingTheta B s z) • (B *ᵥ s) := rfl

/-- The modified damped BFGS Hessian update $\mathbf{B}_{k+1}$ in Equation `\ref{modifiedBFGS}`:
$B_{k+1} = B_k - \frac{B_k s_k s_k^\top B_k}{s_k^\top B_k s_k}
+ \frac{r_k r_k^\top}{s_k^\top r_k}$. -/
noncomputable def slcpBfgsUpdate (B : Matrix ι ι ℝ) (s z : ι → ℝ) : Matrix ι ι ℝ :=
  dampedBfgsUpdate (1 / 5) B s z

/-- Definitional unfolding of `SLCPProblem.slcpBfgsUpdate`. -/
lemma slcpBfgsUpdate_def (B : Matrix ι ι ℝ) (s z : ι → ℝ) :
    slcpBfgsUpdate B s z = dampedBfgsUpdate (1 / 5) B s z := rfl

/-- Symmetry preservation of `slcpBfgsUpdate`. -/
theorem isSymm_slcpBfgsUpdate {B : Matrix ι ι ℝ} (hB : B.IsSymm) (s z : ι → ℝ) :
    (slcpBfgsUpdate B s z).IsSymm :=
  isSymm_dampedBfgsUpdate (1 / 5) hB s z

/-- **Hereditary positive definiteness of the SLCP damped BFGS update**: if `B.PosDef` and
`s ≠ 0`, then `(slcpBfgsUpdate B s z).PosDef` regardless of the sign of `s ⬝ᵥ z`, ensuring the
next SLCP subproblem remains strictly convex. -/
theorem posDef_slcpBfgsUpdate {B : Matrix ι ι ℝ} (hB : B.PosDef) {s : ι → ℝ} (hs : s ≠ 0)
    (z : ι → ℝ) : (slcpBfgsUpdate B s z).PosDef :=
  posDef_dampedBfgsUpdate hB (by norm_num) (by norm_num) hs z

/-- Damped secant equation: `slcpBfgsUpdate B s z *ᵥ s = slcpDampedVec B s z`. -/
theorem slcpBfgsUpdate_mulVec {B : Matrix ι ι ℝ} (hB : B.PosDef) {s : ι → ℝ} (hs : s ≠ 0)
    (z : ι → ℝ) : slcpBfgsUpdate B s z *ᵥ s = slcpDampedVec B s z :=
  dampedBfgsUpdate_mulVec hB (by norm_num) (by norm_num) hs z

/-- Damped curvature lower bound: `(1 / 5) * (s ⬝ᵥ (B *ᵥ s)) ≤ s ⬝ᵥ (slcpBfgsUpdate B s z *ᵥ s)`. -/
theorem slcpBfgsUpdate_curvature_ge {B : Matrix ι ι ℝ} (hB : B.PosDef) {s : ι → ℝ} (hs : s ≠ 0)
    (z : ι → ℝ) : (1 / 5 : ℝ) * (s ⬝ᵥ (B *ᵥ s)) ≤ s ⬝ᵥ (slcpBfgsUpdate B s z *ᵥ s) :=
  mul_dotProduct_le_dotProduct_dampedBfgsUpdate_mulVec hB (by norm_num) (by norm_num) hs z

/-- Determinant lower bound for `slcpBfgsUpdate`: `(1 / 5) * B.det ≤ (slcpBfgsUpdate B s z).det`. -/
theorem det_slcpBfgsUpdate_ge [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s : ι → ℝ} (hs : s ≠ 0) (z : ι → ℝ) :
    (1 / 5 : ℝ) * B.det ≤ (slcpBfgsUpdate B s z).det :=
  det_dampedBfgsUpdate_ge hB (by norm_num) (by norm_num) hs z

/-- Strict descent of the damped BFGS Newton direction for any nonzero gradient `g`. -/
theorem slcpBfgsUpdate_descent [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s g : ι → ℝ} (hs : s ≠ 0) (z : ι → ℝ) (hg : g ≠ 0) :
    g ⬝ᵥ (-((slcpBfgsUpdate B s z)⁻¹ *ᵥ g)) < 0 :=
  dampedBfgsUpdate_descent hB (by norm_num) (by norm_num) hs z hg

end DampedBFGS

/-! ### 3. Slack-Relaxed SLCP Subproblem (Section 4, Equation `\ref{slcp_sp_relaxed}`) -/

/-- Slack vector bundle `(σPosy, σMono, σIneq, σEq)` for the relaxed SLCP subproblem
(Equation `\ref{slcp_sp_relaxed}`). -/
abbrev RelaxedSlack (ιPosy ιMono ιIneq ιEq : Type*) : Type _ :=
  (ιPosy → ℝ) × (ιMono → ℝ) × (ιIneq → ℝ) × (ιEq → ℝ)

section RelaxedObjective

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ι] [Fintype ιPosy] [Fintype ιMono] [Fintype ιIneq] [Fintype ιEq]

/-- Squared-slack penalty term `∑ σ_i^2` across all four constraint families. -/
def slackPenaltySq (σ : RelaxedSlack ιPosy ιMono ιIneq ιEq) : ℝ :=
  (∑ r : ιPosy, (σ.1 r) ^ 2) +
    (∑ s : ιMono, (σ.2.1 s) ^ 2) +
    (∑ i : ιIneq, (σ.2.2.1 i) ^ 2) +
    (∑ j : ιEq, (σ.2.2.2 j) ^ 2)

/-- Definitional unfolding of `SLCPProblem.slackPenaltySq`. -/
lemma slackPenaltySq_def (σ : RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    slackPenaltySq σ =
      (∑ r : ιPosy, (σ.1 r) ^ 2) +
        (∑ s : ιMono, (σ.2.1 s) ^ 2) +
        (∑ i : ιIneq, (σ.2.2.1 i) ^ 2) +
        (∑ j : ιEq, (σ.2.2.2 j) ^ 2) := rfl

@[simp, grind =]
lemma slackPenaltySq_zero :
    slackPenaltySq (0 : RelaxedSlack ιPosy ιMono ιIneq ιEq) = 0 := by
  simp [slackPenaltySq_def]

/-- `slackPenaltySq` is nonnegative everywhere. -/
theorem slackPenaltySq_nonneg (σ : RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    0 ≤ slackPenaltySq σ := by
  rw [slackPenaltySq_def]
  exact add_nonneg
    (add_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Objective of the relaxed SLCP subproblem (Equation `\ref{slcp_sp_relaxed}`):
`P.subproblemObj B yₖ d + K * slackPenaltySq σ`. -/
noncomputable def relaxedSubproblemObj (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (K : ℝ) (yₖ : ι → ℝ)
    (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) : ℝ :=
  P.subproblemObj B yₖ u.1 + K * slackPenaltySq u.2

/-- Definitional unfolding of `SLCPProblem.relaxedSubproblemObj`. -/
lemma relaxedSubproblemObj_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (K : ℝ) (yₖ : ι → ℝ)
    (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    P.relaxedSubproblemObj B K yₖ u = P.subproblemObj B yₖ u.1 + K * slackPenaltySq u.2 := rfl

@[simp, grind =]
lemma relaxedSubproblemObj_zero_slack (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (K : ℝ) (yₖ d : ι → ℝ) :
    P.relaxedSubproblemObj B K yₖ (d, 0) = P.subproblemObj B yₖ d := by
  simp [relaxedSubproblemObj_def]

private lemma sum_sq_convexOn_univ {α : Type*} [Fintype α] :
    ConvexOn ℝ Set.univ (fun v : α → ℝ ↦ ∑ i : α, (v i) ^ 2) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : 0 ≤ a * b * (v₁ i - v₂ i) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * (v₁ i) ^ 2 + b * (v₂ i) ^ 2 - (a * v₁ i + b * v₂ i) ^ 2 =
      a * b * (v₁ i - v₂ i) ^ 2 := by
    have ha1 : a = 1 - b := by linarith
    rw [ha1]; ring
  linarith

private lemma sum_sq_strictConvexOn_univ {α : Type*} [Fintype α] :
    StrictConvexOn ℝ Set.univ (fun v : α → ℝ ↦ ∑ i : α, (v i) ^ 2) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ hne a b ha hb hab ↦ ?_⟩
  have hex : ∃ i₀ : α, v₁ i₀ ≠ v₂ i₀ := Function.ne_iff.mp hne
  obtain ⟨i₀, hi₀⟩ := hex
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hsq : 0 ≤ a * b * (v₁ i - v₂ i) ^ 2 :=
      mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
    have hid : a * (v₁ i) ^ 2 + b * (v₂ i) ^ 2 - (a * v₁ i + b * v₂ i) ^ 2 =
        a * b * (v₁ i - v₂ i) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    linarith
  · have hsq : 0 < a * b * (v₁ i₀ - v₂ i₀) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
    have hid : a * (v₁ i₀) ^ 2 + b * (v₂ i₀) ^ 2 - (a * v₁ i₀ + b * v₂ i₀) ^ 2 =
        a * b * (v₁ i₀ - v₂ i₀) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    linarith

/-- **Convexity of the relaxed SLCP subproblem objective**: for `B.PosSemidef` and `0 ≤ K`,
`P.relaxedSubproblemObj B K yₖ` is convex on `Set.univ`. -/
theorem convexOn_univ_relaxedSubproblemObj (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {K : ℝ} (hK : 0 ≤ K) (yₖ : ι → ℝ) :
    ConvexOn ℝ Set.univ (P.relaxedSubproblemObj B K yₖ) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [relaxedSubproblemObj_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul]
  have hobj : P.subproblemObj B yₖ (a • u₁.1 + b • u₂.1) ≤
      a * P.subproblemObj B yₖ u₁.1 + b * P.subproblemObj B yₖ u₂.1 := by
    simpa only [smul_eq_mul] using
      (P.convexOn_univ_subproblemObj hB yₖ).2 (Set.mem_univ u₁.1) (Set.mem_univ u₂.1) ha hb hab
  have h1 : (∑ r, (a • u₁.2.1 + b • u₂.2.1) r ^ 2) ≤
      a * (∑ r, u₁.2.1 r ^ 2) + b * (∑ r, u₂.2.1 r ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιPosy)).2 (Set.mem_univ u₁.2.1) (Set.mem_univ u₂.2.1) ha hb hab
  have h2 : (∑ s, (a • u₁.2.2.1 + b • u₂.2.2.1) s ^ 2) ≤
      a * (∑ s, u₁.2.2.1 s ^ 2) + b * (∑ s, u₂.2.2.1 s ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιMono)).2
        (Set.mem_univ u₁.2.2.1) (Set.mem_univ u₂.2.2.1) ha hb hab
  have h3 : (∑ i, (a • u₁.2.2.2.1 + b • u₂.2.2.2.1) i ^ 2) ≤
      a * (∑ i, u₁.2.2.2.1 i ^ 2) + b * (∑ i, u₂.2.2.2.1 i ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιIneq)).2
        (Set.mem_univ u₁.2.2.2.1) (Set.mem_univ u₂.2.2.2.1) ha hb hab
  have h4 : (∑ j, (a • u₁.2.2.2.2 + b • u₂.2.2.2.2) j ^ 2) ≤
      a * (∑ j, u₁.2.2.2.2 j ^ 2) + b * (∑ j, u₂.2.2.2.2 j ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιEq)).2
        (Set.mem_univ u₁.2.2.2.2) (Set.mem_univ u₂.2.2.2.2) ha hb hab
  have hpen :
      slackPenaltySq (a • u₁.2 + b • u₂.2) ≤ a * slackPenaltySq u₁.2 + b * slackPenaltySq u₂.2 := by
    simp only [slackPenaltySq_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    linarith
  have hKpen : K * slackPenaltySq (a • u₁.2 + b • u₂.2) ≤
      a * (K * slackPenaltySq u₁.2) + b * (K * slackPenaltySq u₂.2) := by
    calc
      K * slackPenaltySq (a • u₁.2 + b • u₂.2)
        ≤ K * (a * slackPenaltySq u₁.2 + b * slackPenaltySq u₂.2) :=
          mul_le_mul_of_nonneg_left hpen hK
      _ = a * (K * slackPenaltySq u₁.2) + b * (K * slackPenaltySq u₂.2) := by ring
  linarith

/-- **Strict convexity of the relaxed SLCP subproblem objective**: for `B.PosDef` and `0 < K`,
`P.relaxedSubproblemObj B K yₖ` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_univ_relaxedSubproblemObj (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {K : ℝ} (hK : 0 < K) (yₖ : ι → ℝ) :
    StrictConvexOn ℝ Set.univ (P.relaxedSubproblemObj B K yₖ) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [relaxedSubproblemObj_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul]
  have hobj_le : P.subproblemObj B yₖ (a • u₁.1 + b • u₂.1) ≤
      a * P.subproblemObj B yₖ u₁.1 + b * P.subproblemObj B yₖ u₂.1 := by
    simpa only [smul_eq_mul] using
      (P.convexOn_univ_subproblemObj hB.posSemidef yₖ).2
        (Set.mem_univ u₁.1) (Set.mem_univ u₂.1) ha.le hb.le hab
  have h1 : (∑ r, (a • u₁.2.1 + b • u₂.2.1) r ^ 2) ≤
      a * (∑ r, u₁.2.1 r ^ 2) + b * (∑ r, u₂.2.1 r ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιPosy)).2
        (Set.mem_univ u₁.2.1) (Set.mem_univ u₂.2.1) ha.le hb.le hab
  have h2 : (∑ s, (a • u₁.2.2.1 + b • u₂.2.2.1) s ^ 2) ≤
      a * (∑ s, u₁.2.2.1 s ^ 2) + b * (∑ s, u₂.2.2.1 s ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιMono)).2
        (Set.mem_univ u₁.2.2.1) (Set.mem_univ u₂.2.2.1) ha.le hb.le hab
  have h3 : (∑ i, (a • u₁.2.2.2.1 + b • u₂.2.2.2.1) i ^ 2) ≤
      a * (∑ i, u₁.2.2.2.1 i ^ 2) + b * (∑ i, u₂.2.2.2.1 i ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιIneq)).2
        (Set.mem_univ u₁.2.2.2.1) (Set.mem_univ u₂.2.2.2.1) ha.le hb.le hab
  have h4 : (∑ j, (a • u₁.2.2.2.2 + b • u₂.2.2.2.2) j ^ 2) ≤
      a * (∑ j, u₁.2.2.2.2 j ^ 2) + b * (∑ j, u₂.2.2.2.2 j ^ 2) := by
    simpa only [smul_eq_mul] using
      (sum_sq_convexOn_univ (α := ιEq)).2
        (Set.mem_univ u₁.2.2.2.2) (Set.mem_univ u₂.2.2.2.2) ha.le hb.le hab
  have hpen_le :
      slackPenaltySq (a • u₁.2 + b • u₂.2) ≤ a * slackPenaltySq u₁.2 + b * slackPenaltySq u₂.2 := by
    simp only [slackPenaltySq_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    linarith
  by_cases hd : u₁.1 ≠ u₂.1
  · have hobj_lt : P.subproblemObj B yₖ (a • u₁.1 + b • u₂.1) <
        a * P.subproblemObj B yₖ u₁.1 + b * P.subproblemObj B yₖ u₂.1 := by
      simpa only [smul_eq_mul] using
        (P.strictConvexOn_univ_subproblemObj hB yₖ).2
          (Set.mem_univ u₁.1) (Set.mem_univ u₂.1) hd ha hb hab
    have hKpen : K * slackPenaltySq (a • u₁.2 + b • u₂.2) ≤
        a * (K * slackPenaltySq u₁.2) + b * (K * slackPenaltySq u₂.2) := by
      nlinarith
    linarith
  · push Not at hd
    have hs : u₁.2 ≠ u₂.2 := fun hs_eq ↦ hne (Prod.ext hd hs_eq)
    have hpen_lt : slackPenaltySq (a • u₁.2 + b • u₂.2) <
        a * slackPenaltySq u₁.2 + b * slackPenaltySq u₂.2 := by
      simp only [slackPenaltySq_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
      by_cases hc1 : u₁.2.1 ≠ u₂.2.1
      · have h1s : (∑ r, (a • u₁.2.1 + b • u₂.2.1) r ^ 2) <
            a * (∑ r, u₁.2.1 r ^ 2) + b * (∑ r, u₂.2.1 r ^ 2) := by
          simpa only [smul_eq_mul] using
            (sum_sq_strictConvexOn_univ (α := ιPosy)).2
              (Set.mem_univ u₁.2.1) (Set.mem_univ u₂.2.1) hc1 ha hb hab
        linarith
      · push Not at hc1
        by_cases hc2 : u₁.2.2.1 ≠ u₂.2.2.1
        · have h2s : (∑ s, (a • u₁.2.2.1 + b • u₂.2.2.1) s ^ 2) <
              a * (∑ s, u₁.2.2.1 s ^ 2) + b * (∑ s, u₂.2.2.1 s ^ 2) := by
            simpa only [smul_eq_mul] using
              (sum_sq_strictConvexOn_univ (α := ιMono)).2
                (Set.mem_univ u₁.2.2.1) (Set.mem_univ u₂.2.2.1) hc2 ha hb hab
          linarith
        · push Not at hc2
          by_cases hc3 : u₁.2.2.2.1 ≠ u₂.2.2.2.1
          · have h3s : (∑ i, (a • u₁.2.2.2.1 + b • u₂.2.2.2.1) i ^ 2) <
                a * (∑ i, u₁.2.2.2.1 i ^ 2) + b * (∑ i, u₂.2.2.2.1 i ^ 2) := by
              simpa only [smul_eq_mul] using
                (sum_sq_strictConvexOn_univ (α := ιIneq)).2
                  (Set.mem_univ u₁.2.2.2.1) (Set.mem_univ u₂.2.2.2.1) hc3 ha hb hab
            linarith
          · push Not at hc3
            have hc4 : u₁.2.2.2.2 ≠ u₂.2.2.2.2 := fun h4eq ↦
              hs (Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 h4eq)))
            have h4s : (∑ j, (a • u₁.2.2.2.2 + b • u₂.2.2.2.2) j ^ 2) <
                a * (∑ j, u₁.2.2.2.2 j ^ 2) + b * (∑ j, u₂.2.2.2.2 j ^ 2) := by
              simpa only [smul_eq_mul] using
                (sum_sq_strictConvexOn_univ (α := ιEq)).2
                  (Set.mem_univ u₁.2.2.2.2) (Set.mem_univ u₂.2.2.2.2) hc4 ha hb hab
            linarith
    have hKpen : K * slackPenaltySq (a • u₁.2 + b • u₂.2) <
        a * (K * slackPenaltySq u₁.2) + b * (K * slackPenaltySq u₂.2) := by
      nlinarith
    linarith

end RelaxedObjective

section RelaxedFeasibility

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ι] [∀ r, Fintype (κPosy r)]

/-- Feasibility of `(d, σ)` for the slack-relaxed SLCP subproblem
(Equation `\ref{slcp_sp_relaxed}`): `log p_r(e^{yₖ + d}) ≤ σ_p(r)`,
`log m_s(e^{yₖ + d}) = σ_m(s)`, `logLinearization g_i yₖ d ≤ σ_g(i)`, and
`logLinearization h_j yₖ d = σ_h(j)`. -/
def IsRelaxedSLCPFeasible (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ : ι → ℝ) (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) : Prop :=
  (∀ r, logTransform (P.posyCon r).eval (yₖ + u.1) ≤ u.2.1 r) ∧
    (∀ s, logTransform (P.monoCon s).eval (yₖ + u.1) = u.2.2.1 s) ∧
    (∀ i, logLinearization (P.ineqCon i) yₖ u.1 ≤ u.2.2.2.1 i) ∧
    (∀ j, logLinearization (P.eqCon j) yₖ u.1 = u.2.2.2.2 j)

/-- Definitional unfolding of `SLCPProblem.IsRelaxedSLCPFeasible`. -/
lemma isRelaxedSLCPFeasible_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ : ι → ℝ) (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    P.IsRelaxedSLCPFeasible yₖ u =
      ((∀ r, logTransform (P.posyCon r).eval (yₖ + u.1) ≤ u.2.1 r) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + u.1) = u.2.2.1 s) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ u.1 ≤ u.2.2.2.1 i) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ u.1 = u.2.2.2.2 j)) := rfl

@[simp, grind =]
lemma isRelaxedSLCPFeasible_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ : ι → ℝ) (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    P.IsRelaxedSLCPFeasible yₖ u ↔
      (∀ r, logTransform (P.posyCon r).eval (yₖ + u.1) ≤ u.2.1 r) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + u.1) = u.2.2.1 s) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ u.1 ≤ u.2.2.2.1 i) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ u.1 = u.2.2.2.2 j) := Iff.rfl

/-- The relaxed SLCP feasible set `{(d, σ) | P.IsRelaxedSLCPFeasible yₖ (d, σ)}`. -/
def relaxedSLCPFeasibleSet (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    Set ((ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :=
  {u | P.IsRelaxedSLCPFeasible yₖ u}

/-- Definitional unfolding of `SLCPProblem.relaxedSLCPFeasibleSet`. -/
lemma relaxedSLCPFeasibleSet_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    P.relaxedSLCPFeasibleSet yₖ = {u | P.IsRelaxedSLCPFeasible yₖ u} := rfl

@[simp, grind =]
lemma mem_relaxedSLCPFeasibleSet_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {yₖ : ι → ℝ} {u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq} :
    u ∈ P.relaxedSLCPFeasibleSet yₖ ↔ P.IsRelaxedSLCPFeasible yₖ u := Iff.rfl

/-- Setting all slacks to `0` recovers the exact unrelaxed SLCP feasibility predicate. -/
theorem isRelaxedSLCPFeasible_zero_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ d : ι → ℝ) :
    P.IsRelaxedSLCPFeasible yₖ (d, 0) ↔ P.IsSLCPSubFeasible yₖ d := by
  rfl

/-- **Unconditional feasibility of the relaxed SLCP subproblem**: for every iterate `yₖ` and
every trial step `d` (even when the unrelaxed constraints are inconsistent), there exists an
explicit slack vector `σ` making `(d, σ)` feasible for the relaxed subproblem. -/
theorem exists_isRelaxedSLCPFeasible (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ d : ι → ℝ) :
    ∃ σ : RelaxedSlack ιPosy ιMono ιIneq ιEq, P.IsRelaxedSLCPFeasible yₖ (d, σ) :=
  ⟨(fun r ↦ logTransform (P.posyCon r).eval (yₖ + d),
    fun s ↦ logTransform (P.monoCon s).eval (yₖ + d),
    fun i ↦ logLinearization (P.ineqCon i) yₖ d,
    fun j ↦ logLinearization (P.eqCon j) yₖ d),
    ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, fun _ ↦ le_rfl, fun _ ↦ rfl⟩⟩

/-- **Convexity of the relaxed SLCP feasible set**: when every posynomial inequality has nonempty
term index type, `P.relaxedSLCPFeasibleSet yₖ` is convex. -/
theorem convex_relaxedSLCPFeasibleSet [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    Convex ℝ (P.relaxedSLCPFeasibleSet yₖ) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rcases hu₁ with ⟨hp₁, hm₁, hg₁, hh₁⟩
  rcases hu₂ with ⟨hp₂, hm₂, hg₂, hh₂⟩
  refine ⟨fun r ↦ ?_, fun s ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, logTransform_apply]
    have hcomb : yₖ + (a • u₁.1 + b • u₂.1) = a • (yₖ + u₁.1) + b • (yₖ + u₂.1) := by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        yₖ k + (a * u₁.1 k + b * u₂.1 k)
          = (a + b) * yₖ k + (a * u₁.1 k + b * u₂.1 k) := by rw [hab, one_mul]
        _ = a * (yₖ k + u₁.1 k) + b * (yₖ k + u₂.1 k) := by ring
    rw [hcomb]
    have hc : Real.log ((P.posyCon r).eval (coordExp (a • (yₖ + u₁.1) + b • (yₖ + u₂.1)))) ≤
        a * Real.log ((P.posyCon r).eval (coordExp (yₖ + u₁.1))) +
          b * Real.log ((P.posyCon r).eval (coordExp (yₖ + u₂.1))) := by
      simpa only [smul_eq_mul] using (P.posyCon r).convexOn_univ_log_eval_coordExp.2
        (Set.mem_univ (yₖ + u₁.1)) (Set.mem_univ (yₖ + u₂.1)) ha hb hab
    have h1 : a * Real.log ((P.posyCon r).eval (coordExp (yₖ + u₁.1))) ≤ a * u₁.2.1 r :=
      mul_le_mul_of_nonneg_left (hp₁ r) ha
    have h2 : b * Real.log ((P.posyCon r).eval (coordExp (yₖ + u₂.1))) ≤ b * u₂.2.1 r :=
      mul_le_mul_of_nonneg_left (hp₂ r) hb
    linarith
  · have hm1s := hm₁ s
    have hm2s := hm₂ s
    simp only [logTransform_apply, Monomial.log_eval_coordExp, dotProduct_add] at hm1s hm2s
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, logTransform_apply, Monomial.log_eval_coordExp]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      (P.monoCon s).exp ⬝ᵥ yₖ +
          (a * ((P.monoCon s).exp ⬝ᵥ u₁.1) + b * ((P.monoCon s).exp ⬝ᵥ u₂.1)) +
          Real.log (P.monoCon s).coeff
        = (a + b) * ((P.monoCon s).exp ⬝ᵥ yₖ + Real.log (P.monoCon s).coeff) +
            a * ((P.monoCon s).exp ⬝ᵥ u₁.1) + b * ((P.monoCon s).exp ⬝ᵥ u₂.1) := by
          rw [hab, one_mul]; ring
      _ = a * ((P.monoCon s).exp ⬝ᵥ yₖ + (P.monoCon s).exp ⬝ᵥ u₁.1 +
              Real.log (P.monoCon s).coeff) +
            b * ((P.monoCon s).exp ⬝ᵥ yₖ + (P.monoCon s).exp ⬝ᵥ u₂.1 +
              Real.log (P.monoCon s).coeff) := by
          ring
      _ = a * u₁.2.2.1 s + b * u₂.2.2.1 s := by rw [hm1s, hm2s]
  · have hg1i := hg₁ i
    have hg2i := hg₂ i
    simp only [logLinearization_def] at hg1i hg2i
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, logLinearization_def]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hg1i ha
    have h2 := mul_le_mul_of_nonneg_left hg2i hb
    have hcomb : logTransform (P.ineqCon i) yₖ +
        (a * fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₁.1 +
          b * fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₂.1) =
        a * (logTransform (P.ineqCon i) yₖ + fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₁.1) +
        b * (logTransform (P.ineqCon i) yₖ + fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₂.1) := by
      calc
        logTransform (P.ineqCon i) yₖ +
            (a * fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₁.1 +
              b * fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₂.1)
          = (a + b) * logTransform (P.ineqCon i) yₖ +
              (a * fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₁.1 +
                b * fderiv ℝ (logTransform (P.ineqCon i)) yₖ u₂.1) := by
            rw [hab, one_mul]
        _ = _ := by ring
    linarith
  · have hh1j := hh₁ j
    have hh2j := hh₂ j
    simp only [logLinearization_def] at hh1j hh2j
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, logLinearization_def]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      logTransform (P.eqCon j) yₖ +
          (a * fderiv ℝ (logTransform (P.eqCon j)) yₖ u₁.1 +
            b * fderiv ℝ (logTransform (P.eqCon j)) yₖ u₂.1)
        = (a + b) * logTransform (P.eqCon j) yₖ +
            (a * fderiv ℝ (logTransform (P.eqCon j)) yₖ u₁.1 +
              b * fderiv ℝ (logTransform (P.eqCon j)) yₖ u₂.1) := by
          rw [hab, one_mul]
      _ = a * (logTransform (P.eqCon j) yₖ + fderiv ℝ (logTransform (P.eqCon j)) yₖ u₁.1) +
          b * (logTransform (P.eqCon j) yₖ + fderiv ℝ (logTransform (P.eqCon j)) yₖ u₂.1) := by
          ring
      _ = a * u₁.2.2.2.2 j + b * u₂.2.2.2.2 j := by rw [hh1j, hh2j]

/-- Closedness of the relaxed SLCP subproblem feasible set `P.relaxedSLCPFeasibleSet yₖ`. -/
theorem isClosed_relaxedSLCPFeasibleSet [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    IsClosed (P.relaxedSLCPFeasibleSet yₖ) := by
  have hset : P.relaxedSLCPFeasibleSet yₖ =
      ((⋂ r : ιPosy, {u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq |
          (P.posyCon r).eval (coordExp (yₖ + u.1)) ≤ Real.exp (u.2.1 r)}) ∩
        (⋂ s : ιMono, {u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq |
          (P.monoCon s).exp ⬝ᵥ (yₖ + u.1) + Real.log (P.monoCon s).coeff = u.2.2.1 s})) ∩
      ((⋂ i : ιIneq, {u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq |
          logLinearization (P.ineqCon i) yₖ u.1 ≤ u.2.2.2.1 i}) ∩
        (⋂ j : ιEq, {u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq |
          logLinearization (P.eqCon j) yₖ u.1 = u.2.2.2.2 j})) := by
    ext u
    simp only [mem_relaxedSLCPFeasibleSet_iff, isRelaxedSLCPFeasible_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, logTransform_apply, Posynomial.log_eval_coordExp_le_iff,
      Monomial.log_eval_coordExp, and_assoc]
  rw [hset]
  have hcont_lin (f : (ι → ℝ) → ℝ) :
      Continuous fun u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq ↦
        logLinearization f yₖ u.1 :=
    continuous_const.add ((fderiv ℝ (logTransform f) yₖ).continuous.comp continuous_fst)
  have hcont_add_dot (a : ι → ℝ) :
      Continuous fun u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq ↦ a ⬝ᵥ (yₖ + u.1) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_const.add ((continuous_apply i).comp continuous_fst))
  refine ((isClosed_iInter fun r ↦ ?_).inter (isClosed_iInter fun s ↦ ?_)).inter
    ((isClosed_iInter fun i ↦ ?_).inter (isClosed_iInter fun j ↦ ?_))
  · have hcp :
        Continuous fun u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq ↦
          (P.posyCon r).eval (coordExp (yₖ + u.1)) := by
      simp_rw [Posynomial.eval_coordExp]
      exact continuous_finsetSum _ fun k _ ↦
        Real.continuous_exp.comp ((hcont_add_dot ((P.posyCon r).terms k).exp).add continuous_const)
    exact isClosed_le hcp (Real.continuous_exp.comp ((continuous_apply r).comp
      (continuous_fst.comp continuous_snd)))
  · exact isClosed_eq ((hcont_add_dot (P.monoCon s).exp).add continuous_const)
      ((continuous_apply s).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  · exact isClosed_le (hcont_lin (P.ineqCon i))
      ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  · exact isClosed_eq (hcont_lin (P.eqCon j))
      ((continuous_apply j).comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))

end RelaxedFeasibility

section RelaxedOptimality

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ι] [Fintype ιPosy] [Fintype ιMono] [Fintype ιIneq] [Fintype ιEq]
variable [∀ r, Fintype (κPosy r)]

/-- Global optimality of `(d*, σ*)` for the slack-relaxed SLCP subproblem
(Equation `\ref{slcp_sp_relaxed}`) at iterate `yₖ`, Hessian matrix `B`, and penalty `K`. -/
def IsRelaxedSLCPSubOpt (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (K : ℝ) (yₖ : ι → ℝ)
    (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) : Prop :=
  P.IsRelaxedSLCPFeasible yₖ u ∧
    ∀ u', P.IsRelaxedSLCPFeasible yₖ u' →
      P.relaxedSubproblemObj B K yₖ u ≤ P.relaxedSubproblemObj B K yₖ u'

/-- Definitional unfolding of `SLCPProblem.IsRelaxedSLCPSubOpt`. -/
lemma isRelaxedSLCPSubOpt_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (K : ℝ) (yₖ : ι → ℝ)
    (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    P.IsRelaxedSLCPSubOpt B K yₖ u =
      (P.IsRelaxedSLCPFeasible yₖ u ∧
        ∀ u', P.IsRelaxedSLCPFeasible yₖ u' →
          P.relaxedSubproblemObj B K yₖ u ≤ P.relaxedSubproblemObj B K yₖ u') := rfl

@[simp, grind =]
lemma isRelaxedSLCPSubOpt_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (K : ℝ) (yₖ : ι → ℝ)
    (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    P.IsRelaxedSLCPSubOpt B K yₖ u ↔
      P.IsRelaxedSLCPFeasible yₖ u ∧
        ∀ u', P.IsRelaxedSLCPFeasible yₖ u' →
          P.relaxedSubproblemObj B K yₖ u ≤ P.relaxedSubproblemObj B K yₖ u' :=
  Iff.rfl

/-- **Uniqueness of the relaxed SLCP subproblem minimizer**: whenever `B.PosDef` and `0 < K`,
Equation `\ref{slcp_sp_relaxed}` has at most one optimal pair `(d*, σ*)`. -/
theorem eq_of_isRelaxedSLCPSubOpt_of_posDef [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {K : ℝ} (hK : 0 < K) {yₖ : ι → ℝ}
    {u₁ u₂ : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq}
    (h₁ : P.IsRelaxedSLCPSubOpt B K yₖ u₁) (h₂ : P.IsRelaxedSLCPSubOpt B K yₖ u₂) :
    u₁ = u₂ := by
  by_contra hne
  have hmid_feas : P.IsRelaxedSLCPFeasible yₖ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) :=
    P.convex_relaxedSLCPFeasibleSet yₖ h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt : P.relaxedSubproblemObj B K yₖ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) <
      (1 / 2 : ℝ) * P.relaxedSubproblemObj B K yₖ u₁ +
        (1 / 2 : ℝ) * P.relaxedSubproblemObj B K yₖ u₂ := by
    simpa only [smul_eq_mul] using
      (P.strictConvexOn_univ_relaxedSubproblemObj hB hK yₖ).2
        (Set.mem_univ u₁) (Set.mem_univ u₂) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : P.relaxedSubproblemObj B K yₖ u₁ = P.relaxedSubproblemObj B K yₖ u₂ :=
    le_antisymm (h₁.2 u₂ h₂.1) (h₂.2 u₁ h₁.1)
  have hle : P.relaxedSubproblemObj B K yₖ u₁ ≤
      P.relaxedSubproblemObj B K yₖ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) :=
    h₁.2 _ hmid_feas
  linarith

private lemma continuous_slackPenaltySq :
    Continuous (slackPenaltySq (ιPosy := ιPosy) (ιMono := ιMono) (ιIneq := ιIneq) (ιEq := ιEq)) :=
  ((continuous_finsetSum _ fun r _ ↦ ((continuous_apply r).comp continuous_fst).pow 2).add
    (continuous_finsetSum _ fun s _ ↦
      ((continuous_apply s).comp (continuous_fst.comp continuous_snd)).pow 2)).add
    (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).pow 2) |>.add
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).pow 2)

private lemma mem_closedBall_of_sum_sq_le {β : Type*} [Fintype β] {R : ℝ} (hR : 0 ≤ R)
    (v : β → ℝ) (hv : ∑ k : β, (v k) ^ 2 ≤ R ^ 2) : v ∈ Metric.closedBall (0 : β → ℝ) R := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro k
  have hk_sq : (v k) ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg (v m)) (Finset.mem_univ k)).trans hv
  have hsqrt := Real.sqrt_le_sqrt hk_sq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR] at hsqrt
  simpa only [Real.norm_eq_abs] using hsqrt

/-- **Unconditional existence and uniqueness of the relaxed SLCP subproblem minimizer**
(Algorithm 1 line 361, Equation `\ref{slcp_sp_relaxed}`): for any iterate `yₖ`, positive definite
`B`, and penalty `K > 0`, the relaxed subproblem admits a unique global minimizer `(d*, σ*)`. -/
theorem existsUnique_isRelaxedSLCPSubOpt_of_posDef [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {K : ℝ} (hK : 0 < K) (yₖ : ι → ℝ) :
    ∃! u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq, P.IsRelaxedSLCPSubOpt B K yₖ u := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := P.exists_isRelaxedSLCPFeasible yₖ 0
  let u₀ : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq := (0, σ₀)
  let α : ℝ := P.relaxedSubproblemObj B K yₖ u₀
  let g : ι → ℝ := fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1)
  have hobj_eq (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
      P.relaxedSubproblemObj B K yₖ u =
        logTransform P.obj yₖ + qpObj B g u.1 + K * slackPenaltySq u.2 := by
    rw [relaxedSubproblemObj_def, P.subproblemObj_eq_add_qpObj B yₖ u.1]
  have hcont_obj : Continuous (P.relaxedSubproblemObj B K yₖ) := by
    have heq : P.relaxedSubproblemObj B K yₖ = fun u ↦
        logTransform P.obj yₖ + qpObj B g u.1 + K * slackPenaltySq u.2 := funext hobj_eq
    rw [heq]
    exact (continuous_const.add ((continuous_qpObj B g).comp continuous_fst)).add
      (continuous_const.mul (continuous_slackPenaltySq.comp continuous_snd))
  obtain ⟨μ, hμ, hlb⟩ := exists_quadratic_lower_bound_qpObj_of_posDef hB g
  have hdot_nn (d : ι → ℝ) : 0 ≤ d ⬝ᵥ d :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (d i)
  have hqp_lb (d : ι → ℝ) : -(g ⬝ᵥ g) / μ ≤ qpObj B g d := by
    have h1 := hlb d
    have h2 : 0 ≤ (μ / 4) * (d ⬝ᵥ d) := mul_nonneg (by positivity) (hdot_nn d)
    linarith
  let R : ℝ := Real.sqrt (max 0 ((α - logTransform P.obj yₖ + (g ⬝ᵥ g) / μ) / K))
  let D : Set (ι → ℝ) := {d : ι → ℝ | qpObj B g d ≤ α - logTransform P.obj yₖ}
  let Box : Set ((ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :=
    D ×ˢ (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R ×ˢ
      Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R)
  have hBox_compact : IsCompact Box :=
    (isCompact_qpSublevel_of_posDef hB g _).prod
      ((isCompact_closedBall 0 R).prod ((isCompact_closedBall 0 R).prod
        ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R))))
  let S : Set ((ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :=
    P.relaxedSLCPFeasibleSet yₖ ∩ {u | P.relaxedSubproblemObj B K yₖ u ≤ α}
  have hS_sub : S ⊆ Box := by
    intro u ⟨_, hu_le⟩
    have hval : P.relaxedSubproblemObj B K yₖ u ≤ α := hu_le
    rw [hobj_eq] at hval
    have hpen_nn : 0 ≤ K * slackPenaltySq u.2 := mul_nonneg hK.le (slackPenaltySq_nonneg u.2)
    have hD : u.1 ∈ D := show qpObj B g u.1 ≤ α - logTransform P.obj yₖ by linarith
    have hpen_bound : slackPenaltySq u.2 ≤ (α - logTransform P.obj yₖ + (g ⬝ᵥ g) / μ) / K := by
      rw [le_div_iff₀ hK]
      have hqlb := hqp_lb u.1
      have hneg : -(g ⬝ᵥ g) / μ = -((g ⬝ᵥ g) / μ) := neg_div _ _
      linarith [mul_comm K (slackPenaltySq u.2)]
    have hR2 : max 0 ((α - logTransform P.obj yₖ + (g ⬝ᵥ g) / μ) / K) = R ^ 2 :=
      (Real.sq_sqrt (le_max_left _ _)).symm
    have hpen_le_R2 : slackPenaltySq u.2 ≤ R ^ 2 := by
      rw [← hR2]; exact hpen_bound.trans (le_max_right _ _)
    rw [slackPenaltySq_def] at hpen_le_R2
    have h1 : 0 ≤ ∑ r : ιPosy, (u.2.1 r) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ s : ιMono, (u.2.2.1 s) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∑ i : ιIneq, (u.2.2.2.1 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h4 : 0 ≤ ∑ j : ιEq, (u.2.2.2.2 j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb1 : ∑ r : ιPosy, (u.2.1 r) ^ 2 ≤ R ^ 2 := by linarith
    have hb2 : ∑ s : ιMono, (u.2.2.1 s) ^ 2 ≤ R ^ 2 := by linarith
    have hb3 : ∑ i : ιIneq, (u.2.2.2.1 i) ^ 2 ≤ R ^ 2 := by linarith
    have hb4 : ∑ j : ιEq, (u.2.2.2.2 j) ^ 2 ≤ R ^ 2 := by linarith
    exact ⟨hD, mem_closedBall_of_sum_sq_le (Real.sqrt_nonneg _) u.2.1 hb1,
      mem_closedBall_of_sum_sq_le (Real.sqrt_nonneg _) u.2.2.1 hb2,
      mem_closedBall_of_sum_sq_le (Real.sqrt_nonneg _) u.2.2.2.1 hb3,
      mem_closedBall_of_sum_sq_le (Real.sqrt_nonneg _) u.2.2.2.2 hb4⟩
  have hS_closed : IsClosed S :=
    (P.isClosed_relaxedSLCPFeasibleSet yₖ).inter (isClosed_le hcont_obj continuous_const)
  have hS_compact : IsCompact S := hBox_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨u₀, hσ₀, show P.relaxedSubproblemObj B K yₖ u₀ ≤ α from le_rfl⟩
  obtain ⟨uStar, huStarS, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont_obj.continuousOn
  have huStar_opt : P.IsRelaxedSLCPSubOpt B K yₖ uStar := by
    refine ⟨huStarS.1, fun u' hu' ↦ ?_⟩
    by_cases hle : P.relaxedSubproblemObj B K yₖ u' ≤ α
    · exact hmin ⟨hu', hle⟩
    · push Not at hle
      exact huStarS.2.trans hle.le
  exact ⟨uStar, huStar_opt, fun u' hu' ↦ P.eq_of_isRelaxedSLCPSubOpt_of_posDef hB hK hu' huStar_opt⟩

end RelaxedOptimality

section RelaxedErrataWitness

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ι] [∀ r, Fintype (κPosy r)]

/-- Literal-inequality variant of Equation `\ref{slcp_sp_relaxed}` where the monomial constraint
is written with `≤ σ_m` rather than `= σ_m`. -/
def IsRelaxedSLCPFeasibleIneqMono (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ : ι → ℝ) (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) : Prop :=
  (∀ r, logTransform (P.posyCon r).eval (yₖ + u.1) ≤ u.2.1 r) ∧
    (∀ s, logTransform (P.monoCon s).eval (yₖ + u.1) ≤ u.2.2.1 s) ∧
    (∀ i, logLinearization (P.ineqCon i) yₖ u.1 ≤ u.2.2.2.1 i) ∧
    (∀ j, logLinearization (P.eqCon j) yₖ u.1 = u.2.2.2.2 j)

/-- Definitional unfolding of `SLCPProblem.IsRelaxedSLCPFeasibleIneqMono`. -/
lemma isRelaxedSLCPFeasibleIneqMono_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ : ι → ℝ) (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    P.IsRelaxedSLCPFeasibleIneqMono yₖ u =
      ((∀ r, logTransform (P.posyCon r).eval (yₖ + u.1) ≤ u.2.1 r) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + u.1) ≤ u.2.2.1 s) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ u.1 ≤ u.2.2.2.1 i) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ u.1 = u.2.2.2.2 j)) := rfl

@[simp, grind =]
lemma isRelaxedSLCPFeasibleIneqMono_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ : ι → ℝ) (u : (ι → ℝ) × RelaxedSlack ιPosy ιMono ιIneq ιEq) :
    P.IsRelaxedSLCPFeasibleIneqMono yₖ u ↔
      (∀ r, logTransform (P.posyCon r).eval (yₖ + u.1) ≤ u.2.1 r) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + u.1) ≤ u.2.2.1 s) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ u.1 ≤ u.2.2.2.1 i) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ u.1 = u.2.2.2.2 j) := Iff.rfl

/-- Counterexample witnessing that writing `A_m (d + log x_k) + b_m ≤ σ_i` instead of `= σ_i`
in Equation `\ref{slcp_sp_relaxed}` allows infeasible steps with zero slack penalty: for the
1-variable monomial `m(x) = x = 1` at `y₀ = 0`, `(d, σ) = (-1, 0)` satisfies the inequality form
with `slackPenaltySq 0 = 0`, while violating `IsRelaxedSLCPFeasible` and primal feasibility
`m(e^{y₀ + d}) = 1`. -/
theorem relaxed_monomial_ineq_weaker_than_eq_witness :
    ∃ (P : SLCPProblem (Fin 1) Empty (Fin 1) Empty Empty (fun _ ↦ Fin 1))
      (y₀ d : Fin 1 → ℝ),
      P.IsRelaxedSLCPFeasibleIneqMono y₀ (d, 0) ∧
      slackPenaltySq (0 : RelaxedSlack Empty (Fin 1) Empty Empty) = 0 ∧
      ¬ P.IsRelaxedSLCPFeasible y₀ (d, 0) ∧
      ¬ P.IsFeasible (coordExp (y₀ + d)) := by
  let m : Monomial (Fin 1) := ⟨1, zero_lt_one, ![1]⟩
  let P : SLCPProblem (Fin 1) Empty (Fin 1) Empty Empty (fun _ ↦ Fin 1) :=
    ⟨fun x ↦ x 0, isEmptyElim, fun _ ↦ m, isEmptyElim, isEmptyElim⟩
  let y₀ : Fin 1 → ℝ := 0
  let d : Fin 1 → ℝ := ![-1]
  refine ⟨P, y₀, d, ?_, slackPenaltySq_zero, ?_, ?_⟩
  · refine ⟨isEmptyElim, fun s ↦ ?_, isEmptyElim, isEmptyElim⟩
    fin_cases s
    simp [P, m, y₀, d, logTransform_apply, Monomial.log_eval_coordExp, dotProduct]
  · intro h
    have hm := h.2.1 0
    simp [P, m, y₀, d, logTransform_apply, Monomial.log_eval_coordExp, dotProduct] at hm
  · intro h
    have hm := h.2.2.1 0
    rw [Monomial.eval_coordExp_eq_one_iff] at hm
    simp [P, m, y₀, d, dotProduct] at hm

end RelaxedErrataWitness

/-! ### 4. SLCP Iteration State and Invariants (Algorithm 1, `\label{alg:slcp}`) -/

section AlgorithmStateBasic

variable {ι ιIneq ιEq : Type*}

/-- Algorithmic state of Algorithm 1 (`\label{alg:slcp}`): log-space iterate `y`, general
constraint multipliers `(μIneq, μEq)`, and Reduced-Lagrangian Hessian approximation `B`. -/
@[ext]
structure SLCPState (ι ιIneq ιEq : Type*) where
  /-- Current log-space iterate $y_k = \log x_k$. -/
  y : ι → ℝ
  /-- Log-space Lagrange multipliers for general inequalities $g_i$. -/
  μIneq : ιIneq → ℝ
  /-- Log-space Lagrange multipliers for general equalities $h_j$. -/
  μEq : ιEq → ℝ
  /-- Current quasi-Newton approximation $B_k$ to $\nabla^2 \mathcal{L}_R(y_k, \mu_k)$. -/
  B : Matrix ι ι ℝ

/-- Initialization of Algorithm 1 (lines 3–5): `y₀ = coordLog x₀`, multipliers `1`, and `B₀ = 1`. -/
noncomputable def slcpInit [DecidableEq ι] (x₀ : ι → ℝ) : SLCPState ι ιIneq ιEq :=
  ⟨coordLog x₀, fun _ ↦ 1, fun _ ↦ 1, (1 : Matrix ι ι ℝ)⟩

/-- The initial Hessian matrix `B₀ = 1` of Algorithm 1 is positive definite. -/
theorem slcpInit_posDef [DecidableEq ι] (x₀ : ι → ℝ) :
    (slcpInit (ιIneq := ιIneq) (ιEq := ιEq) x₀).B.PosDef :=
  Matrix.PosDef.one

/-- Primal point `x = coordExp state.y` recovered from an `SLCPState` always lies in
`positiveOrthant ι`. -/
theorem SLCPState.primal_mem_positiveOrthant (st : SLCPState ι ιIneq ιEq) :
    coordExp st.y ∈ positiveOrthant ι :=
  coordExp_mem_positiveOrthant st.y

end AlgorithmStateBasic

section AlgorithmStateStep

variable {ι ιIneq ιEq : Type*} [Fintype ι]

/-- One iteration of Algorithm 1 (lines 13–15 and 29): updates `y`, multipliers, and `B` via the
modified damped BFGS update (`slcpBfgsUpdate`) using step `s = α • d_y` and reduced Lagrangian
gradient difference `z`. -/
noncomputable def slcpStep (st : SLCPState ι ιIneq ιEq) (α : ℝ)
    (dY : ι → ℝ) (dμIneq : ιIneq → ℝ) (dμEq : ιEq → ℝ) (z : ι → ℝ) :
    SLCPState ι ιIneq ιEq :=
  ⟨st.y + α • dY, st.μIneq + α • dμIneq, st.μEq + α • dμEq,
    slcpBfgsUpdate st.B (α • dY) z⟩

/-- Hereditary positive definiteness of `B` across any non-degenerate step (`α ≠ 0`, `dY ≠ 0`) of
Algorithm 1. -/
theorem slcpStep_posDef {st : SLCPState ι ιIneq ιEq} (hB : st.B.PosDef)
    {α : ℝ} (hα : α ≠ 0) {dY : ι → ℝ} (hd : dY ≠ 0)
    (dμIneq : ιIneq → ℝ) (dμEq : ιEq → ℝ) (z : ι → ℝ) :
    (slcpStep st α dY dμIneq dμEq z).B.PosDef :=
  posDef_slcpBfgsUpdate hB (smul_ne_zero hα hd) z

/-- Primal positivity invariant across every step of Algorithm 1:
`coordExp (slcpStep ...).y ∈ positiveOrthant ι`. -/
theorem slcpStep_primal_mem_positiveOrthant (st : SLCPState ι ιIneq ιEq) (α : ℝ)
    (dY : ι → ℝ) (dμIneq : ιIneq → ℝ) (dμEq : ιEq → ℝ) (z : ι → ℝ) :
    coordExp (slcpStep st α dY dμIneq dμEq z).y ∈ positiveOrthant ι :=
  coordExp_mem_positiveOrthant _

/-- Next state of Algorithm 1 obtained by solving the relaxed SLCP subproblem
(`existsUnique_isRelaxedSLCPSubOpt_of_posDef`) for `(d*, σ*)`, updating `y` and `μ`, and
applying Powell's `0.2`-damped BFGS update with Reduced Lagrangian gradient difference `z`. -/
noncomputable def slcpNextState [DecidableEq ι]
    {ιPosy ιMono : Type*} {κPosy : ιPosy → Type*}
    [Fintype ιPosy] [Fintype ιMono] [Fintype ιIneq] [Fintype ιEq]
    [∀ r, Fintype (κPosy r)] [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (st : SLCPState ι ιIneq ιEq) (hB : st.B.PosDef) {K : ℝ} (hK : 0 < K)
    (α : ℝ) (dμIneq : ιIneq → ℝ) (dμEq : ιEq → ℝ) : SLCPState ι ιIneq ιEq :=
  let uStar := (P.existsUnique_isRelaxedSLCPSubOpt_of_posDef hB hK st.y).choose
  let y' := st.y + α • uStar.1
  let z : ι → ℝ := fun i ↦
    fderiv ℝ (P.reducedLagrangian (st.μIneq + α • dμIneq) (st.μEq + α • dμEq)) y'
      (Pi.single i 1) -
    fderiv ℝ (P.reducedLagrangian (st.μIneq + α • dμIneq) (st.μEq + α • dμEq)) st.y
      (Pi.single i 1)
  slcpStep st α uStar.1 dμIneq dμEq z

/-- **Algorithm 1 step invariants**: starting from positive definite `st.B`, `slcpNextState`
obtains the unique minimizer `(d*, σ*)` of `P.IsRelaxedSLCPSubOpt st.B K st.y` and, whenever
`α ≠ 0` and `d* ≠ 0`, preserves `st'.B.PosDef`, `st'.B.IsSymm`, `(1 / 5) * st.B.det ≤ st'.B.det`,
and `coordExp st'.y ∈ positiveOrthant ι`. -/
theorem slcpNextState_invariants [DecidableEq ι]
    {ιPosy ιMono : Type*} {κPosy : ιPosy → Type*}
    [Fintype ιPosy] [Fintype ιMono] [Fintype ιIneq] [Fintype ιEq]
    [∀ r, Fintype (κPosy r)] [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (st : SLCPState ι ιIneq ιEq) (hB : st.B.PosDef) {K α : ℝ} (hK : 0 < K) (hα : α ≠ 0)
    (dμIneq : ιIneq → ℝ) (dμEq : ιEq → ℝ)
    (hd : (P.existsUnique_isRelaxedSLCPSubOpt_of_posDef hB hK st.y).choose.1 ≠ 0) :
    let st' := P.slcpNextState st hB hK α dμIneq dμEq
    P.IsRelaxedSLCPSubOpt st.B K st.y
        (P.existsUnique_isRelaxedSLCPSubOpt_of_posDef hB hK st.y).choose ∧
      st'.B.PosDef ∧
      st'.B.IsSymm ∧
      (1 / 5 : ℝ) * st.B.det ≤ st'.B.det ∧
      coordExp st'.y ∈ positiveOrthant ι := by
  have hspec := (P.existsUnique_isRelaxedSLCPSubOpt_of_posDef hB hK st.y).choose_spec.1
  have hs : α • (P.existsUnique_isRelaxedSLCPSubOpt_of_posDef hB hK st.y).choose.1 ≠ 0 :=
    smul_ne_zero hα hd
  exact ⟨hspec,
    posDef_slcpBfgsUpdate hB hs _,
    isSymm_slcpBfgsUpdate hB.isHermitian.isSymm _ _,
    det_slcpBfgsUpdate_ge hB hs _,
    coordExp_mem_positiveOrthant _⟩

end AlgorithmStateStep

end SLCPProblem

end Papers.arxiv_2201_08436
