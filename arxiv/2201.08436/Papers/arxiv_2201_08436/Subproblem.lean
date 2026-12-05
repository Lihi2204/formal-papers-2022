module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cody Karcher and Robert Haimes, "A Method of Sequential Log-Convex Programming for Engineering
Design", arXiv:2201.08436 (v1), https://arxiv.org/abs/2201.08436. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.GeometricProgramming.LogTransform
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# SLCP and LSQP Subproblems, Convexity, and Feasibility Comparison

Formalization of Sections 2.3 and 3.1 of Cody Karcher and Robert Haimes,
*A Method of Sequential Log-Convex Programming for Engineering Design*
(`arXiv:2201.08436v1`, `slcp.tex`):

1. **Structured Nonlinear Program (`SLCPProblem`)**: minimizes $f(x)$ over the positive orthant
   subject to posynomial inequalities $p_r(x) \le 1$, monomial equalities $m_s(x) = 1$, general
   inequalities $g_i(x) \le 1$, and general equalities $h_j(x) = 1$ (Equations `\ref{nlpsf}`,
   `\ref{NLP_logtransformed}`, and `\ref{slcpStructure}`).
2. **Exact primal / log-space equivalence**: under $x = \exp(y)$ (`coordExp y`), primal
   feasibility and optimality of `SLCPProblem` coincide with the log-transformed problem
   minimizing $\log f(e^y)$ subject to $\log p_r(e^y) \le 0$, $\log m_s(e^y) = 0$,
   $\log g_i(e^y) \le 0$, and $\log h_j(e^y) = 0$.
3. **LSQP and SLCP subproblems**: constructs the quadratic log-space subproblem objective
   $\log f(x_k) + D(\log(f \circ \exp))(y_k)(d) + \tfrac{1}{2} d^\top B d$, the LSQP subproblem
   (Equation `\ref{lsqp_sp}`), and the SLCP subproblem (Equation `\ref{slcpSubproblem_nbb}`)
   with exact log-sum-exp posynomial constraints and affine monomial constraints.
4. **Convexity, reduction to LSQP, and feasibility tightness**: proves global convexity of the
   SLCP subproblem objective (`PosSemidef`) and feasible set, strict convexity (`PosDef`),
   uniqueness of the SLCP subproblem minimizer when $B \succ 0$, exact equivalence between the
   SLCP and LSQP feasible sets when no posynomial constraints are present (Section 3.3), and the
   inclusion `SLCP feasible ⊆ LSQP feasible` (explaining why SLCP prevents posynomial constraint
   overshoot as in Section 5).

## Main declarations

- `Papers.arxiv_2201_08436.SLCPProblem`, `Papers.arxiv_2201_08436.SLCPProblem.IsFeasible`,
  `Papers.arxiv_2201_08436.SLCPProblem.IsLogFeasible`,
  `Papers.arxiv_2201_08436.SLCPProblem.isFeasible_coordExp_iff`,
  `Papers.arxiv_2201_08436.SLCPProblem.IsPrimalOpt`,
  `Papers.arxiv_2201_08436.SLCPProblem.IsLogOpt`,
  `Papers.arxiv_2201_08436.SLCPProblem.isPrimalOpt_coordExp_iff`.
- `Papers.arxiv_2201_08436.SLCPProblem.subproblemObj`,
  `Papers.arxiv_2201_08436.SLCPProblem.subproblemObj_def`,
  `Papers.arxiv_2201_08436.SLCPProblem.subproblemObj_eq_hadamard`,
  `Papers.arxiv_2201_08436.SLCPProblem.convexOn_univ_subproblemObj`,
  `Papers.arxiv_2201_08436.SLCPProblem.strictConvexOn_univ_subproblemObj`.
- `Papers.arxiv_2201_08436.SLCPProblem.IsLSQPSubFeasible`,
  `Papers.arxiv_2201_08436.SLCPProblem.lsqpSubFeasibleSet`,
  `Papers.arxiv_2201_08436.SLCPProblem.convex_lsqpSubFeasibleSet`.
- `Papers.arxiv_2201_08436.SLCPProblem.IsSLCPSubFeasible`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpSubFeasibleSet`,
  `Papers.arxiv_2201_08436.SLCPProblem.isClosed_slcpSubFeasibleSet`,
  `Papers.arxiv_2201_08436.SLCPProblem.convex_slcpSubFeasibleSet`,
  `Papers.arxiv_2201_08436.SLCPProblem.isSLCPSubFeasible_iff_of_isEmpty_posy`,
  `Papers.arxiv_2201_08436.SLCPProblem.isLSQPSubFeasible_of_isSLCPSubFeasible`,
  `Papers.arxiv_2201_08436.SLCPProblem.slcpSubFeasibleSet_subset_lsqpSubFeasibleSet`.
- `Papers.arxiv_2201_08436.SLCPProblem.IsSLCPSubOpt`,
  `Papers.arxiv_2201_08436.SLCPProblem.eq_of_isSLCPSubOpt_of_posDef`,
  `Papers.arxiv_2201_08436.SLCPProblem.exists_isSLCPSubOpt_of_posDef`,
  `Papers.arxiv_2201_08436.SLCPProblem.existsUnique_isSLCPSubOpt_of_posDef`.
- `Papers.arxiv_2201_08436.SLCPProblem.IsSLCPSubFeasibleIneqMono`,
  `Papers.arxiv_2201_08436.SLCPProblem.monomial_ineq_weaker_than_eq_witness`.

## Source correspondence

- `slcp.tex` (`arXiv:2201.08436v1`):
  - Sec. 2.3, Eqs. `\ref{nlpsf}`, `\ref{NLP_logtransformed}`, `\ref{lsqp_sp}`, `\ref{posyLog}`:
    `SLCPProblem.IsFeasible`, `SLCPProblem.IsLogFeasible`, `SLCPProblem.isFeasible_coordExp_iff`,
    `SLCPProblem.subproblemObj`, `SLCPProblem.subproblemObj_eq_hadamard`,
    `SLCPProblem.IsLSQPSubFeasible`.
  - Sec. 3.1, Eqs. `\ref{slcpStructure}`, `\ref{slcpSubproblem_nbb}`:
    `SLCPProblem`, `SLCPProblem.IsSLCPSubFeasible`, `SLCPProblem.convex_slcpSubFeasibleSet`,
    `SLCPProblem.convexOn_univ_subproblemObj`, `SLCPProblem.eq_of_isSLCPSubOpt_of_posDef`,
    `SLCPProblem.existsUnique_isSLCPSubOpt_of_posDef`.
  - Sec. 3.3 (reduction to LSQP when no posynomial constraints are present):
    `SLCPProblem.isSLCPSubFeasible_iff_of_isEmpty_posy`.
  - Sec. 5 (posynomial constraint tightening / overshoot prevention):
    `SLCPProblem.isLSQPSubFeasible_of_isSLCPSubFeasible`,
    `SLCPProblem.slcpSubFeasibleSet_subset_lsqpSubFeasibleSet`.
-/

@[expose] public section

open Matrix Set BigOperators Optimization

namespace Papers.arxiv_2201_08436

/-- A structured nonlinear program for Sequential Log-Convex Programming
(Equation `\ref{slcpStructure}`): minimize `obj x` on `positiveOrthant ι` subject to posynomial
inequalities `posyCon r ≤ 1`, monomial equalities `monoCon s = 1`, general black-box inequalities
`ineqCon i ≤ 1`, and general black-box equalities `eqCon j = 1`. -/
@[ext]
structure SLCPProblem (ι ιPosy ιMono ιIneq ιEq : Type*) (κPosy : ιPosy → Type*) where
  /-- Objective function $f(x)$. -/
  obj : (ι → ℝ) → ℝ
  /-- Exact posynomial inequality constraints $p_r(x) \le 1$. -/
  posyCon : (r : ιPosy) → Posynomial ι (κPosy r)
  /-- Exact monomial equality constraints $m_s(x) = 1$. -/
  monoCon : ιMono → Monomial ι
  /-- General (black-box) inequality constraints $g_i(x) \le 1$. -/
  ineqCon : ιIneq → (ι → ℝ) → ℝ
  /-- General (black-box) equality constraints $h_j(x) = 1$. -/
  eqCon : ιEq → (ι → ℝ) → ℝ

namespace SLCPProblem

/-! ### 1. Primal and Log-Transformed Problem Equivalence -/

section PrimalLogEquiv

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ι] [∀ r, Fintype (κPosy r)]

/-- Primal feasibility of `x : ι → ℝ` for `P` (Equation `\ref{slcpStructure}`). -/
def IsFeasible (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (x : ι → ℝ) : Prop :=
  x ∈ positiveOrthant ι ∧
    (∀ r, (P.posyCon r).eval x ≤ 1) ∧
    (∀ s, (P.monoCon s).eval x = 1) ∧
    (∀ i, P.ineqCon i x ≤ 1) ∧
    (∀ j, P.eqCon j x = 1)

/-- Definitional unfolding of `SLCPProblem.IsFeasible`. -/
lemma isFeasible_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (x : ι → ℝ) :
    P.IsFeasible x =
      (x ∈ positiveOrthant ι ∧
        (∀ r, (P.posyCon r).eval x ≤ 1) ∧
        (∀ s, (P.monoCon s).eval x = 1) ∧
        (∀ i, P.ineqCon i x ≤ 1) ∧
        (∀ j, P.eqCon j x = 1)) := rfl

@[simp, grind =]
lemma isFeasible_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (x : ι → ℝ) :
    P.IsFeasible x ↔
      x ∈ positiveOrthant ι ∧
        (∀ r, (P.posyCon r).eval x ≤ 1) ∧
        (∀ s, (P.monoCon s).eval x = 1) ∧
        (∀ i, P.ineqCon i x ≤ 1) ∧
        (∀ j, P.eqCon j x = 1) := Iff.rfl

/-- Log-space feasibility of `y : ι → ℝ` for `P` (Equation `\ref{NLP_logtransformed}`):
`log p_r(e^y) ≤ 0`, `log m_s(e^y) = 0`, `log g_i(e^y) ≤ 0`, `log h_j(e^y) = 0`. -/
def IsLogFeasible (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (y : ι → ℝ) : Prop :=
  (∀ r, logTransform (P.posyCon r).eval y ≤ 0) ∧
    (∀ s, logTransform (P.monoCon s).eval y = 0) ∧
    (∀ i, logTransform (P.ineqCon i) y ≤ 0) ∧
    (∀ j, logTransform (P.eqCon j) y = 0)

/-- Definitional unfolding of `SLCPProblem.IsLogFeasible`. -/
lemma isLogFeasible_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (y : ι → ℝ) :
    P.IsLogFeasible y =
      ((∀ r, logTransform (P.posyCon r).eval y ≤ 0) ∧
        (∀ s, logTransform (P.monoCon s).eval y = 0) ∧
        (∀ i, logTransform (P.ineqCon i) y ≤ 0) ∧
        (∀ j, logTransform (P.eqCon j) y = 0)) := rfl

@[simp, grind =]
lemma isLogFeasible_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (y : ι → ℝ) :
    P.IsLogFeasible y ↔
      (∀ r, logTransform (P.posyCon r).eval y ≤ 0) ∧
        (∀ s, logTransform (P.monoCon s).eval y = 0) ∧
        (∀ i, logTransform (P.ineqCon i) y ≤ 0) ∧
        (∀ j, logTransform (P.eqCon j) y = 0) := Iff.rfl

/-- Primal feasibility at `coordExp y` is equivalent to log-space feasibility at `y` when all
general constraint functions `ineqCon` and `eqCon` are strictly positive at `coordExp y`. -/
theorem isFeasible_coordExp_iff [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) {y : ι → ℝ}
    (hg : ∀ i, 0 < P.ineqCon i (coordExp y))
    (hh : ∀ j, 0 < P.eqCon j (coordExp y)) :
    P.IsFeasible (coordExp y) ↔ P.IsLogFeasible y := by
  simp only [isFeasible_iff, isLogFeasible_iff, logTransform_apply,
    coordExp_mem_positiveOrthant, true_and]
  refine and_congr (forall_congr' fun r ↦ (P.posyCon r).eval_coordExp_le_one_iff y) <|
    and_congr (forall_congr' fun s ↦ ?_) <|
    and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [Monomial.log_eval_coordExp, (P.monoCon s).eval_coordExp_eq_one_iff]
  · rw [Real.log_nonpos_iff (hg i).le]
  · rw [Real.log_eq_zero]
    constructor
    · intro h; exact Or.inr (Or.inl h)
    · rintro (h0 | h1 | hm1)
      · linarith [hh j]
      · exact h1
      · linarith [hh j]

/-- Primal global optimality for `SLCPProblem`. -/
def IsPrimalOpt (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (x : ι → ℝ) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x'

/-- Definitional unfolding of `SLCPProblem.IsPrimalOpt`. -/
lemma isPrimalOpt_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (x : ι → ℝ) :
    P.IsPrimalOpt x = (P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x') := rfl

@[simp, grind =]
lemma isPrimalOpt_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (x : ι → ℝ) :
    P.IsPrimalOpt x ↔ P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x' := Iff.rfl

/-- Log-space global optimality for `SLCPProblem`. -/
def IsLogOpt (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (y : ι → ℝ) : Prop :=
  P.IsLogFeasible y ∧
    ∀ y', P.IsLogFeasible y' → logTransform P.obj y ≤ logTransform P.obj y'

/-- Definitional unfolding of `SLCPProblem.IsLogOpt`. -/
lemma isLogOpt_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (y : ι → ℝ) :
    P.IsLogOpt y =
      (P.IsLogFeasible y ∧
        ∀ y', P.IsLogFeasible y' → logTransform P.obj y ≤ logTransform P.obj y') := rfl

@[simp, grind =]
lemma isLogOpt_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (y : ι → ℝ) :
    P.IsLogOpt y ↔
      P.IsLogFeasible y ∧
        ∀ y', P.IsLogFeasible y' → logTransform P.obj y ≤ logTransform P.obj y' := Iff.rfl

/-- Equivalence of primal and log-space optimality on the positive orthant under strict positivity
of `obj`, `ineqCon`, and `eqCon` on `positiveOrthant ι`. -/
theorem isPrimalOpt_coordExp_iff [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (hf : ∀ x ∈ positiveOrthant ι, 0 < P.obj x)
    (hg : ∀ i, ∀ x ∈ positiveOrthant ι, 0 < P.ineqCon i x)
    (hh : ∀ j, ∀ x ∈ positiveOrthant ι, 0 < P.eqCon j x)
    (y : ι → ℝ) :
    P.IsPrimalOpt (coordExp y) ↔ P.IsLogOpt y := by
  have hfeas (z : ι → ℝ) : P.IsFeasible (coordExp z) ↔ P.IsLogFeasible z :=
    P.isFeasible_coordExp_iff (fun i ↦ hg i _ (coordExp_mem_positiveOrthant z))
      (fun j ↦ hh j _ (coordExp_mem_positiveOrthant z))
  simp only [isPrimalOpt_iff, isLogOpt_iff, hfeas y]
  refine and_congr_right fun _ ↦ ⟨fun h y' hy' ↦ ?_, fun h x' hx' ↦ ?_⟩
  · exact Real.log_le_log (hf _ (coordExp_mem_positiveOrthant y))
      (h (coordExp y') ((hfeas y').mpr hy'))
  · have hx'pos : x' ∈ positiveOrthant ι := hx'.1
    have hlog_feas : P.IsLogFeasible (coordLog x') := by
      rw [← hfeas, coordExp_coordLog hx'pos]; exact hx'
    have hle := h (coordLog x') hlog_feas
    simp only [logTransform_apply, coordExp_coordLog hx'pos] at hle
    exact (Real.log_le_log_iff (hf _ (coordExp_mem_positiveOrthant y)) (hf x' hx'pos)).mp hle

end PrimalLogEquiv

/-! ### 2. Quadratic Log-Space Subproblem Objective -/

section SubproblemObjective

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ι]

/-- The quadratic log-space subproblem objective at iterate `yₖ` with Hessian approximation `B`
(Equations `\ref{lsqp_sp}` and `\ref{slcpSubproblem_nbb}`):
`log f(e^{yₖ}) + D(log(f ∘ exp))(yₖ)(d) + (1/2) dᵀ B d`. -/
noncomputable def subproblemObj (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (yₖ d : ι → ℝ) : ℝ :=
  logLinearization P.obj yₖ d + (1 / 2 : ℝ) * (d ⬝ᵥ (B *ᵥ d))

/-- Definitional unfolding of `SLCPProblem.subproblemObj`. -/
lemma subproblemObj_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (yₖ d : ι → ℝ) :
    P.subproblemObj B yₖ d =
      logLinearization P.obj yₖ d + (1 / 2 : ℝ) * (d ⬝ᵥ (B *ᵥ d)) := rfl

@[simp, grind =]
lemma subproblemObj_zero (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (yₖ : ι → ℝ) :
    P.subproblemObj B yₖ 0 = logTransform P.obj yₖ := by
  simp [subproblemObj_def]

/-- `subproblemObj` equals a constant shift of `Optimization.qpObj B g d` with gradient
`g i = fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1)`. -/
theorem subproblemObj_eq_add_qpObj [DecidableEq ι]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (B : Matrix ι ι ℝ) (yₖ d : ι → ℝ) :
    P.subproblemObj B yₖ d =
      logTransform P.obj yₖ +
        qpObj B (fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1)) d := by
  rw [subproblemObj_def, logLinearization_def, qpObj_def]
  have hlin : fderiv ℝ (logTransform P.obj) yₖ d =
      (fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1)) ⬝ᵥ d := by
    have hd : d = ∑ i : ι, d i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hd]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hlin]
  ring

/-- Explicit Hadamard-product form of `SLCPProblem.subproblemObj` at `xₖ = coordExp yₖ`
(Equations `\ref{lsqp_sp}` and `\ref{slcpSubproblem_nbb}`): when `P.obj` has Fréchet derivative
`L` at `coordExp yₖ` and `P.obj (coordExp yₖ) ≠ 0`,
`P.subproblemObj B yₖ d = log f(xₖ) + (1 / f(xₖ)) * (xₖ ⊙ ∇f(xₖ)) ⬝ᵥ d + (1 / 2) * dᵀ B d`. -/
theorem subproblemObj_eq_hadamard [DecidableEq ι]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (B : Matrix ι ι ℝ)
    {L : (ι → ℝ) →L[ℝ] ℝ} {yₖ : ι → ℝ}
    (hf : HasFDerivAt P.obj L (coordExp yₖ)) (hf0 : P.obj (coordExp yₖ) ≠ 0) (d : ι → ℝ) :
    P.subproblemObj B yₖ d =
      Real.log (P.obj (coordExp yₖ)) +
        (1 / P.obj (coordExp yₖ)) * ((fun i ↦ coordExp yₖ i * L (Pi.single i 1)) ⬝ᵥ d) +
        (1 / 2 : ℝ) * (d ⬝ᵥ (B *ᵥ d)) := by
  rw [subproblemObj_def, logLinearization_eq_of_hasFDerivAt hf hf0 d]

/-- **Convexity of the SLCP / LSQP subproblem objective**: whenever `B.PosSemidef`,
`d ↦ P.subproblemObj B yₖ d` is convex on `Set.univ`. -/
theorem convexOn_univ_subproblemObj (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (yₖ : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun d ↦ P.subproblemObj B yₖ d) := by
  classical
  have hconv := convexOn_qpObj_of_posSemidef hB
    (fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1))
  have hconst : ConvexOn ℝ Set.univ (fun _ : ι → ℝ ↦ logTransform P.obj yₖ) :=
    convexOn_const _ convex_univ
  have heq : (fun d ↦ P.subproblemObj B yₖ d) =
      fun d ↦ logTransform P.obj yₖ +
        qpObj B (fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1)) d :=
    funext fun d ↦ P.subproblemObj_eq_add_qpObj B yₖ d
  rw [heq]
  exact hconst.add hconv

/-- **Strict convexity of the SLCP / LSQP subproblem objective**: whenever `B.PosDef`,
`d ↦ P.subproblemObj B yₖ d` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_univ_subproblemObj (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (yₖ : ι → ℝ) :
    StrictConvexOn ℝ Set.univ (fun d ↦ P.subproblemObj B yₖ d) := by
  classical
  have hsc := strictConvexOn_qpObj_of_posDef hB
    (fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1))
  have hconst : ConvexOn ℝ Set.univ (fun _ : ι → ℝ ↦ logTransform P.obj yₖ) :=
    convexOn_const _ convex_univ
  have heq : (fun d ↦ P.subproblemObj B yₖ d) =
      fun d ↦ logTransform P.obj yₖ +
        qpObj B (fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1)) d :=
    funext fun d ↦ P.subproblemObj_eq_add_qpObj B yₖ d
  rw [heq]
  exact hconst.add_strictConvexOn hsc

end SubproblemObjective

/-! ### 3. LSQP and SLCP Subproblem Feasibility and Convexity -/

private lemma convex_logLinearization_le_zero {ι : Type*} (f : (ι → ℝ) → ℝ) (yₖ : ι → ℝ) :
    Convex ℝ {d : ι → ℝ | logLinearization f yₖ d ≤ 0} := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, logLinearization_def] at hd₁ hd₂ ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * (logTransform f yₖ + fderiv ℝ (logTransform f) yₖ d₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha hd₁
  have h2 : b * (logTransform f yₖ + fderiv ℝ (logTransform f) yₖ d₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb hd₂
  have hcomb : logTransform f yₖ +
      (a * fderiv ℝ (logTransform f) yₖ d₁ + b * fderiv ℝ (logTransform f) yₖ d₂) =
      a * (logTransform f yₖ + fderiv ℝ (logTransform f) yₖ d₁) +
      b * (logTransform f yₖ + fderiv ℝ (logTransform f) yₖ d₂) := by
    calc
      logTransform f yₖ +
          (a * fderiv ℝ (logTransform f) yₖ d₁ + b * fderiv ℝ (logTransform f) yₖ d₂)
        = (a + b) * logTransform f yₖ +
            (a * fderiv ℝ (logTransform f) yₖ d₁ + b * fderiv ℝ (logTransform f) yₖ d₂) := by
          rw [hab, one_mul]
      _ = _ := by ring
  linarith

private lemma convex_logLinearization_eq_zero {ι : Type*} (f : (ι → ℝ) → ℝ) (yₖ : ι → ℝ) :
    Convex ℝ {d : ι → ℝ | logLinearization f yₖ d = 0} := by
  intro d₁ hd₁ d₂ hd₂ a b _ _ hab
  simp only [Set.mem_ofPred_eq, logLinearization_def] at hd₁ hd₂ ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : fderiv ℝ (logTransform f) yₖ d₁ = -logTransform f yₖ := by linarith
  have h2 : fderiv ℝ (logTransform f) yₖ d₂ = -logTransform f yₖ := by linarith
  rw [h1, h2]
  calc
    logTransform f yₖ + (a * -logTransform f yₖ + b * -logTransform f yₖ)
      = (1 - (a + b)) * logTransform f yₖ := by ring
    _ = 0 := by rw [hab]; ring

section SubproblemFeasibility

variable {ι ιPosy ιMono ιIneq ιEq : Type*} {κPosy : ιPosy → Type*}
variable [Fintype ι] [∀ r, Fintype (κPosy r)]

/-- Feasibility of step `d` in the **LSQP subproblem** at `yₖ` (Equation `\ref{lsqp_sp}`),
where all constraints (including posynomials and monomials) are linearized in log-space. -/
def IsLSQPSubFeasible (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) : Prop :=
  (∀ r, logLinearization (P.posyCon r).eval yₖ d ≤ 0) ∧
    (∀ s, logLinearization (P.monoCon s).eval yₖ d = 0) ∧
    (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
    (∀ j, logLinearization (P.eqCon j) yₖ d = 0)

/-- Definitional unfolding of `SLCPProblem.IsLSQPSubFeasible`. -/
lemma isLSQPSubFeasible_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) :
    P.IsLSQPSubFeasible yₖ d =
      ((∀ r, logLinearization (P.posyCon r).eval yₖ d ≤ 0) ∧
        (∀ s, logLinearization (P.monoCon s).eval yₖ d = 0) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ d = 0)) := rfl

@[simp, grind =]
lemma isLSQPSubFeasible_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) :
    P.IsLSQPSubFeasible yₖ d ↔
      (∀ r, logLinearization (P.posyCon r).eval yₖ d ≤ 0) ∧
        (∀ s, logLinearization (P.monoCon s).eval yₖ d = 0) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ d = 0) := Iff.rfl

/-- The LSQP subproblem feasible set `{d | P.IsLSQPSubFeasible yₖ d}`. -/
def lsqpSubFeasibleSet (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    Set (ι → ℝ) :=
  {d | P.IsLSQPSubFeasible yₖ d}

/-- Definitional unfolding of `SLCPProblem.lsqpSubFeasibleSet`. -/
lemma lsqpSubFeasibleSet_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    P.lsqpSubFeasibleSet yₖ = {d | P.IsLSQPSubFeasible yₖ d} := rfl

@[simp, grind =]
lemma mem_lsqpSubFeasibleSet_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {yₖ d : ι → ℝ} : d ∈ P.lsqpSubFeasibleSet yₖ ↔ P.IsLSQPSubFeasible yₖ d := Iff.rfl

/-- Feasibility of step `d` in the **SLCP subproblem** at `yₖ`
(Equation `\ref{slcpSubproblem_nbb}`): posynomial inequalities and monomial equalities are
enforced directly in log-space, while general inequalities and equalities are linearized in
log-space. -/
def IsSLCPSubFeasible (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) : Prop :=
  (∀ r, logTransform (P.posyCon r).eval (yₖ + d) ≤ 0) ∧
    (∀ s, logTransform (P.monoCon s).eval (yₖ + d) = 0) ∧
    (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
    (∀ j, logLinearization (P.eqCon j) yₖ d = 0)

/-- Definitional unfolding of `SLCPProblem.IsSLCPSubFeasible`. -/
lemma isSLCPSubFeasible_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) :
    P.IsSLCPSubFeasible yₖ d =
      ((∀ r, logTransform (P.posyCon r).eval (yₖ + d) ≤ 0) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + d) = 0) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ d = 0)) := rfl

@[simp, grind =]
lemma isSLCPSubFeasible_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) :
    P.IsSLCPSubFeasible yₖ d ↔
      (∀ r, logTransform (P.posyCon r).eval (yₖ + d) ≤ 0) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + d) = 0) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ d = 0) := Iff.rfl

/-- The SLCP subproblem feasible set `{d | P.IsSLCPSubFeasible yₖ d}`. -/
def slcpSubFeasibleSet (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    Set (ι → ℝ) :=
  {d | P.IsSLCPSubFeasible yₖ d}

/-- Definitional unfolding of `SLCPProblem.slcpSubFeasibleSet`. -/
lemma slcpSubFeasibleSet_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    P.slcpSubFeasibleSet yₖ = {d | P.IsSLCPSubFeasible yₖ d} := rfl

@[simp, grind =]
lemma mem_slcpSubFeasibleSet_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    {yₖ d : ι → ℝ} : d ∈ P.slcpSubFeasibleSet yₖ ↔ P.IsSLCPSubFeasible yₖ d := Iff.rfl

/-- **Convexity of the LSQP subproblem feasible set**. -/
theorem convex_lsqpSubFeasibleSet (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    Convex ℝ (P.lsqpSubFeasibleSet yₖ) := by
  have hset : P.lsqpSubFeasibleSet yₖ =
      ((⋂ r, {d | logLinearization (P.posyCon r).eval yₖ d ≤ 0}) ∩
        (⋂ s, {d | logLinearization (P.monoCon s).eval yₖ d = 0})) ∩
      ((⋂ i, {d | logLinearization (P.ineqCon i) yₖ d ≤ 0}) ∩
        (⋂ j, {d | logLinearization (P.eqCon j) yₖ d = 0})) := by
    ext d; simp [mem_lsqpSubFeasibleSet_iff, isLSQPSubFeasible_iff, and_assoc]
  rw [hset]
  exact ((convex_iInter fun r ↦ convex_logLinearization_le_zero _ yₖ).inter
      (convex_iInter fun s ↦ convex_logLinearization_eq_zero _ yₖ)).inter
    ((convex_iInter fun i ↦ convex_logLinearization_le_zero _ yₖ).inter
      (convex_iInter fun j ↦ convex_logLinearization_eq_zero _ yₖ))

/-- **Convexity of the SLCP subproblem feasible set** (Sections 2.3 and 3.1): inserting exact
log-transformed posynomial constraints leaves the subproblem convex. -/
theorem convex_slcpSubFeasibleSet [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    Convex ℝ (P.slcpSubFeasibleSet yₖ) := by
  have hposy (r : ιPosy) :
      Convex ℝ {d : ι → ℝ | logTransform (P.posyCon r).eval (yₖ + d) ≤ 0} := by
    intro d₁ hd₁ d₂ hd₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, logTransform_apply] at hd₁ hd₂ ⊢
    have hcomb : yₖ + (a • d₁ + b • d₂) = a • (yₖ + d₁) + b • (yₖ + d₂) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        yₖ i + (a * d₁ i + b * d₂ i)
          = (a + b) * yₖ i + (a * d₁ i + b * d₂ i) := by rw [hab, one_mul]
        _ = a * (yₖ i + d₁ i) + b * (yₖ i + d₂ i) := by ring
    rw [hcomb]
    exact (P.posyCon r).convex_sublevel_log_eval_coordExp 0 hd₁ hd₂ ha hb hab
  have hmono (s : ιMono) :
      Convex ℝ {d : ι → ℝ | logTransform (P.monoCon s).eval (yₖ + d) = 0} := by
    have heq : {d : ι → ℝ | logTransform (P.monoCon s).eval (yₖ + d) = 0} =
        {d : ι → ℝ | logLinearization (P.monoCon s).eval yₖ d = 0} := by
      ext d
      simp [logTransform_apply, (P.monoCon s).logLinearization_eq]
    rw [heq]
    exact convex_logLinearization_eq_zero _ yₖ
  have hset : P.slcpSubFeasibleSet yₖ =
      ((⋂ r, {d | logTransform (P.posyCon r).eval (yₖ + d) ≤ 0}) ∩
        (⋂ s, {d | logTransform (P.monoCon s).eval (yₖ + d) = 0})) ∩
      ((⋂ i, {d | logLinearization (P.ineqCon i) yₖ d ≤ 0}) ∩
        (⋂ j, {d | logLinearization (P.eqCon j) yₖ d = 0})) := by
    ext d; simp [mem_slcpSubFeasibleSet_iff, isSLCPSubFeasible_iff, and_assoc]
  rw [hset]
  exact ((convex_iInter hposy).inter (convex_iInter hmono)).inter
    ((convex_iInter fun i ↦ convex_logLinearization_le_zero _ yₖ).inter
      (convex_iInter fun j ↦ convex_logLinearization_eq_zero _ yₖ))

/-- **SLCP reduces to LSQP in the absence of posynomial constraints** (Section 3.3): because
log-space linearization is globally exact on monomials, when `ιPosy` is empty the SLCP and LSQP
subproblems have identical feasible sets. -/
theorem isSLCPSubFeasible_iff_of_isEmpty_posy [IsEmpty ιPosy]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) :
    P.IsSLCPSubFeasible yₖ d ↔ P.IsLSQPSubFeasible yₖ d := by
  simp only [isSLCPSubFeasible_iff, isLSQPSubFeasible_iff, IsEmpty.forall_iff, true_and,
    logTransform_apply]
  refine and_congr (forall_congr' fun s ↦ ?_) Iff.rfl
  rw [(P.monoCon s).logLinearization_eq]

/-- **Tightness of SLCP over LSQP** (Section 5): every SLCP-feasible step `d` is automatically
LSQP-feasible, because the exact log-transformed posynomial constraint dominates its tangent
linearization. -/
theorem isLSQPSubFeasible_of_isSLCPSubFeasible [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) {yₖ d : ι → ℝ}
    (h : P.IsSLCPSubFeasible yₖ d) : P.IsLSQPSubFeasible yₖ d := by
  rcases h with ⟨hposy, hmono, hineq, heq⟩
  refine ⟨fun r ↦ (P.posyCon r).logLinearization_le_zero_of_log_eval_le_zero (hposy r),
    fun s ↦ ?_, hineq, heq⟩
  rw [(P.monoCon s).logLinearization_eq]
  exact hmono s

/-- Set-inclusion form: `P.slcpSubFeasibleSet yₖ ⊆ P.lsqpSubFeasibleSet yₖ`. -/
theorem slcpSubFeasibleSet_subset_lsqpSubFeasibleSet [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    P.slcpSubFeasibleSet yₖ ⊆ P.lsqpSubFeasibleSet yₖ :=
  fun _ hd ↦ P.isLSQPSubFeasible_of_isSLCPSubFeasible hd

/-- Closedness of the SLCP subproblem feasible set `P.slcpSubFeasibleSet yₖ`. -/
theorem isClosed_slcpSubFeasibleSet [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ : ι → ℝ) :
    IsClosed (P.slcpSubFeasibleSet yₖ) := by
  have hset : P.slcpSubFeasibleSet yₖ =
      ((⋂ r : ιPosy, {d : ι → ℝ | (P.posyCon r).eval (coordExp (yₖ + d)) ≤ 1}) ∩
        (⋂ s : ιMono, {d : ι → ℝ |
          (P.monoCon s).exp ⬝ᵥ (yₖ + d) + Real.log (P.monoCon s).coeff = 0})) ∩
      ((⋂ i : ιIneq, {d : ι → ℝ | logLinearization (P.ineqCon i) yₖ d ≤ 0}) ∩
        (⋂ j : ιEq, {d : ι → ℝ | logLinearization (P.eqCon j) yₖ d = 0})) := by
    ext d
    simp only [mem_slcpSubFeasibleSet_iff, isSLCPSubFeasible_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, logTransform_apply, Posynomial.eval_coordExp_le_one_iff,
      Monomial.log_eval_coordExp, and_assoc]
  rw [hset]
  have hcont_lin (f : (ι → ℝ) → ℝ) : Continuous fun d : ι → ℝ ↦ logLinearization f yₖ d :=
    continuous_const.add (fderiv ℝ (logTransform f) yₖ).continuous
  have hcont_add_dot (a : ι → ℝ) : Continuous fun d : ι → ℝ ↦ a ⬝ᵥ (yₖ + d) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_const.add (continuous_apply i))
  refine ((isClosed_iInter fun r ↦ ?_).inter (isClosed_iInter fun s ↦ ?_)).inter
    ((isClosed_iInter fun i ↦ ?_).inter (isClosed_iInter fun j ↦ ?_))
  · have hcp : Continuous fun d : ι → ℝ ↦ (P.posyCon r).eval (coordExp (yₖ + d)) := by
      simp_rw [Posynomial.eval_coordExp]
      exact continuous_finsetSum _ fun k _ ↦
        Real.continuous_exp.comp ((hcont_add_dot ((P.posyCon r).terms k).exp).add continuous_const)
    exact isClosed_le hcp continuous_const
  · exact isClosed_eq ((hcont_add_dot (P.monoCon s).exp).add continuous_const) continuous_const
  · exact isClosed_le (hcont_lin (P.ineqCon i)) continuous_const
  · exact isClosed_eq (hcont_lin (P.eqCon j)) continuous_const

/-! ### 4. Optimality and Uniqueness of the SLCP Subproblem -/

/-- Global optimality of step `d*` for the SLCP subproblem at `yₖ` with Hessian matrix `B`. -/
def IsSLCPSubOpt (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (yₖ d : ι → ℝ) : Prop :=
  P.IsSLCPSubFeasible yₖ d ∧
    ∀ d', P.IsSLCPSubFeasible yₖ d' → P.subproblemObj B yₖ d ≤ P.subproblemObj B yₖ d'

/-- Definitional unfolding of `SLCPProblem.IsSLCPSubOpt`. -/
lemma isSLCPSubOpt_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (yₖ d : ι → ℝ) :
    P.IsSLCPSubOpt B yₖ d =
      (P.IsSLCPSubFeasible yₖ d ∧
        ∀ d', P.IsSLCPSubFeasible yₖ d' → P.subproblemObj B yₖ d ≤ P.subproblemObj B yₖ d') := rfl

@[simp, grind =]
lemma isSLCPSubOpt_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (B : Matrix ι ι ℝ) (yₖ d : ι → ℝ) :
    P.IsSLCPSubOpt B yₖ d ↔
      P.IsSLCPSubFeasible yₖ d ∧
        ∀ d', P.IsSLCPSubFeasible yₖ d' → P.subproblemObj B yₖ d ≤ P.subproblemObj B yₖ d' :=
  Iff.rfl

/-- **Uniqueness of the SLCP subproblem minimizer**: whenever `B.PosDef`, the strictly convex
SLCP subproblem has at most one optimal step `d*`. -/
theorem eq_of_isSLCPSubOpt_of_posDef [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {yₖ d₁ d₂ : ι → ℝ} (h₁ : P.IsSLCPSubOpt B yₖ d₁) (h₂ : P.IsSLCPSubOpt B yₖ d₂) :
    d₁ = d₂ := by
  by_contra hne
  have hmid_feas : P.IsSLCPSubFeasible yₖ ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) :=
    P.convex_slcpSubFeasibleSet yₖ h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hsc := P.strictConvexOn_univ_subproblemObj hB yₖ
  have hlt : P.subproblemObj B yₖ ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) <
      (1 / 2 : ℝ) * P.subproblemObj B yₖ d₁ + (1 / 2 : ℝ) * P.subproblemObj B yₖ d₂ := by
    have h := hsc.2 (Set.mem_univ d₁) (Set.mem_univ d₂) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa only [smul_eq_mul] using h
  have heq_val : P.subproblemObj B yₖ d₁ = P.subproblemObj B yₖ d₂ :=
    le_antisymm (h₁.2 d₂ h₂.1) (h₂.2 d₁ h₁.1)
  have hle_mid : P.subproblemObj B yₖ d₁ ≤
      P.subproblemObj B yₖ ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) :=
    h₁.2 _ hmid_feas
  linarith

/-- **Existence of an SLCP subproblem minimizer**: whenever `B.PosDef` and the SLCP subproblem
feasible set at `yₖ` is nonempty, `P.IsSLCPSubOpt B yₖ` admits a global minimizer. -/
theorem exists_isSLCPSubOpt_of_posDef [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (yₖ : ι → ℝ) (hfeas : ∃ d₀ : ι → ℝ, P.IsSLCPSubFeasible yₖ d₀) :
    ∃ d : ι → ℝ, P.IsSLCPSubOpt B yₖ d := by
  classical
  obtain ⟨d₀, hd₀⟩ := hfeas
  let g : ι → ℝ := fun i ↦ fderiv ℝ (logTransform P.obj) yₖ (Pi.single i 1)
  let α : ℝ := P.subproblemObj B yₖ d₀
  have hobj_eq (d : ι → ℝ) : P.subproblemObj B yₖ d = logTransform P.obj yₖ + qpObj B g d :=
    P.subproblemObj_eq_add_qpObj B yₖ d
  have hcont : Continuous (P.subproblemObj B yₖ) := by
    have heq : P.subproblemObj B yₖ = fun d ↦ logTransform P.obj yₖ + qpObj B g d := funext hobj_eq
    rw [heq]
    exact continuous_const.add (continuous_qpObj B g)
  let S : Set (ι → ℝ) := P.slcpSubFeasibleSet yₖ ∩ {d | P.subproblemObj B yₖ d ≤ α}
  have hS_sub : S ⊆ {d : ι → ℝ | qpObj B g d ≤ α - logTransform P.obj yₖ} := by
    intro d ⟨_, hd_le⟩
    have hval : P.subproblemObj B yₖ d ≤ α := hd_le
    rw [hobj_eq] at hval
    change qpObj B g d ≤ α - logTransform P.obj yₖ
    linarith
  have hS_closed : IsClosed S :=
    (P.isClosed_slcpSubFeasibleSet yₖ).inter (isClosed_le hcont continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_qpSublevel_of_posDef hB g _).of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨d₀, hd₀, show P.subproblemObj B yₖ d₀ ≤ α from le_rfl⟩
  obtain ⟨dStar, hdStarS, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨dStar, hdStarS.1, fun d' hd' ↦ ?_⟩
  by_cases hle : P.subproblemObj B yₖ d' ≤ α
  · exact hmin ⟨hd', hle⟩
  · push Not at hle
    exact (show P.subproblemObj B yₖ dStar ≤ α from hdStarS.2).trans hle.le

/-- **Existence and uniqueness of the SLCP subproblem minimizer**: whenever `B.PosDef` and the
SLCP subproblem feasible set at `yₖ` is nonempty, there exists a unique optimal step `d*`. -/
theorem existsUnique_isSLCPSubOpt_of_posDef [∀ r, Nonempty (κPosy r)]
    (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (yₖ : ι → ℝ) (hfeas : ∃ d₀ : ι → ℝ, P.IsSLCPSubFeasible yₖ d₀) :
    ∃! d : ι → ℝ, P.IsSLCPSubOpt B yₖ d := by
  obtain ⟨dStar, hdStar⟩ := P.exists_isSLCPSubOpt_of_posDef hB yₖ hfeas
  exact ⟨dStar, hdStar, fun _ hd ↦ P.eq_of_isSLCPSubOpt_of_posDef hB hd hdStar⟩

/-! ### 5. Source Erratum Witness: Monomial Equality vs. Inequality -/

/-- Literal-inequality variant of Equation `\ref{slcpSubproblem_nbb}` where the monomial constraint
is written as `A_m (d + log x_k) + b_m ≤ 0` rather than `= 0`. -/
def IsSLCPSubFeasibleIneqMono (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy) (yₖ d : ι → ℝ) :
    Prop :=
  (∀ r, logTransform (P.posyCon r).eval (yₖ + d) ≤ 0) ∧
    (∀ s, logTransform (P.monoCon s).eval (yₖ + d) ≤ 0) ∧
    (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
    (∀ j, logLinearization (P.eqCon j) yₖ d = 0)

/-- Definitional unfolding of `SLCPProblem.IsSLCPSubFeasibleIneqMono`. -/
lemma isSLCPSubFeasibleIneqMono_def (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ d : ι → ℝ) :
    P.IsSLCPSubFeasibleIneqMono yₖ d =
      ((∀ r, logTransform (P.posyCon r).eval (yₖ + d) ≤ 0) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + d) ≤ 0) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ d = 0)) := rfl

@[simp, grind =]
lemma isSLCPSubFeasibleIneqMono_iff (P : SLCPProblem ι ιPosy ιMono ιIneq ιEq κPosy)
    (yₖ d : ι → ℝ) :
    P.IsSLCPSubFeasibleIneqMono yₖ d ↔
      (∀ r, logTransform (P.posyCon r).eval (yₖ + d) ≤ 0) ∧
        (∀ s, logTransform (P.monoCon s).eval (yₖ + d) ≤ 0) ∧
        (∀ i, logLinearization (P.ineqCon i) yₖ d ≤ 0) ∧
        (∀ j, logLinearization (P.eqCon j) yₖ d = 0) := Iff.rfl

/-- Counterexample witnessing that writing the log-transformed monomial equality constraint
`m(x) = 1` as an inequality `A_m (d + log x_k) + b_m ≤ 0` in Equation `\ref{slcpSubproblem_nbb}`
strictly relaxes the constraint and admits infeasible points: for the 1-variable monomial
$m(x) = x = 1$ at $y_0 = 0$, the step $d = -1$ satisfies $\log m(e^{y_0 + d}) = -1 \le 0$ but
violates $\log m(e^{y_0 + d}) = 0$ (corresponding to $x = e^{-1} \ne 1$). -/
theorem monomial_ineq_weaker_than_eq_witness :
    ∃ (P : SLCPProblem (Fin 1) Empty (Fin 1) Empty Empty (fun _ ↦ Fin 1))
      (y₀ d : Fin 1 → ℝ),
      P.IsSLCPSubFeasibleIneqMono y₀ d ∧
      ¬ P.IsSLCPSubFeasible y₀ d ∧
      ¬ P.IsFeasible (coordExp (y₀ + d)) := by
  let m : Monomial (Fin 1) := ⟨1, zero_lt_one, ![1]⟩
  let P : SLCPProblem (Fin 1) Empty (Fin 1) Empty Empty (fun _ ↦ Fin 1) :=
    ⟨fun x ↦ x 0, fun e ↦ Empty.elim e, fun _ ↦ m, fun e ↦ Empty.elim e, fun e ↦ Empty.elim e⟩
  let y₀ : Fin 1 → ℝ := 0
  let d : Fin 1 → ℝ := ![-1]
  refine ⟨P, y₀, d, ?_, ?_, ?_⟩
  · refine ⟨fun e ↦ Empty.elim e, fun s ↦ ?_, fun e ↦ Empty.elim e, fun e ↦ Empty.elim e⟩
    fin_cases s
    simp [P, m, y₀, d, logTransform_apply, Monomial.log_eval_coordExp, dotProduct]
  · intro h
    have hm := h.2.1 0
    simp [P, m, y₀, d, logTransform_apply, Monomial.log_eval_coordExp, dotProduct] at hm
  · intro h
    have hm := h.2.2.1 0
    rw [Monomial.eval_coordExp_eq_one_iff] at hm
    simp [P, m, y₀, d, dotProduct] at hm

end SubproblemFeasibility

end SLCPProblem

end Papers.arxiv_2201_08436
