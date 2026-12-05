module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2211_16300.Identification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flexible Tube Parameterization, Offline Multiplier LPs, and Coordinate Hyperboxes

This module formalizes the flexible tube (FT) robust adaptive MPC ingredients from
Anilkumar Parsi, Diyou Liu, Andrea Iannelli, and Roy S. Smith,
*"Dual adaptive MPC using an exact set-membership reformulation"* (`arXiv:2211.16300v1`),
covering Section 3.3.2 (Flexible tube parameterization, Proposition 2, Equations (18)–(21)),
Section 3.4(b) (Flexible terminal invariant set conditions, Proposition 3(b), Equation (25)),
Section 4.2.2 (Flexible predicted state tubes, Corollary 2.1, Equations (35)–(36)), and the
dimension-parametric coordinate hyperbox vertex-to-halfspace representation used in Section 4.2.2
(line 434) and Section 6.

## Main declarations

* `Papers.arxiv_2211_16300.flexibleTubeSet`,
  `Papers.arxiv_2211_16300.flexibleTubeSet_convex`,
  `Papers.arxiv_2211_16300.isClosed_flexibleTubeSet`,
  `Papers.arxiv_2211_16300.isBounded_flexibleTubeSet_of_isBounded_base`,
  `Papers.arxiv_2211_16300.isCompact_flexibleTubeSet_of_isBounded_base`:
  flexible tube cross-section $\mathbb{X}_{l|k}^F = \{x \mid H_x (x - r_{k+l}) \le h_{x_{l|k}}\}$
  (Equation (18)) and its topological/convexity properties.
* `Papers.arxiv_2211_16300.IsFeasibleFTConstraintMultiplier`,
  `Papers.arxiv_2211_16300.ftConstraintLPObjective`,
  `Papers.arxiv_2211_16300.IsOptimalFTConstraintMultiplier`,
  `Papers.arxiv_2211_16300.extParamVec`, `Papers.arxiv_2211_16300.ftClosedLoopStack`,
  `Papers.arxiv_2211_16300.IsFeasibleFTPropagationMultiplier`,
  `Papers.arxiv_2211_16300.ftPropagationLPObjective`,
  `Papers.arxiv_2211_16300.ftPropagationMaxObjective`,
  `Papers.arxiv_2211_16300.IsOptimalFTPropagationMultiplier`:
  offline constraint and propagation Lagrange multiplier linear programs (Equations (20)–(21)).
* `Papers.arxiv_2211_16300.SatisfiesFTRSTConstraints`, `Papers.arxiv_2211_16300.ft_rst_sound`:
  **Proposition 2** (`Pr:FT_RST`, Equation (19)).
* `Papers.arxiv_2211_16300.SatisfiesFTTerminalConstraints`,
  `Papers.arxiv_2211_16300.ft_terminal_sound`: **Proposition 3(b)** (`Prop:TerminalConditions`,
  Equation (25)).
* `Papers.arxiv_2211_16300.SatisfiesFTPSTConstraints`, `Papers.arxiv_2211_16300.ft_pst_sound`:
  **Corollary 2.1** (Equations (35)–(36)).
* `Papers.arxiv_2211_16300.hyperboxMatrix`, `Papers.arxiv_2211_16300.hyperboxVertices`,
  `Papers.arxiv_2211_16300.hyperboxVertices_linear_comb`,
  `Papers.arxiv_2211_16300.hyperboxMatrix_halfspacePolyhedron_eq_convexHull`,
  `Papers.arxiv_2211_16300.isBounded_hyperboxMatrix_halfspacePolyhedron`:
  dimension-parametric coordinate hyperbox representation in $\mathbb{R}^p$, linear dependence
  of vertices on $h$, equivalence with the convex hull of its $2^p$ vertices via `Convex.zonotope`,
  and boundedness/compactness.

## Source correspondence

* Section 3.3.2, `eq:FT_Parameterization` (Equation (18)): `flexibleTubeSet`,
  `flexibleTubeSet_def`, `mem_flexibleTubeSet_iff`, `mem_flexibleTubeSet_iff_mulVec_le`,
  `flexibleTubeSet_eq_halfspacePolyhedron`, `flexibleTubeSet_convex`, `isClosed_flexibleTubeSet`,
  `isBounded_flexibleTubeSet_of_isBounded_base`, `isCompact_flexibleTubeSet_of_isBounded_base`.
* Section 3.3.2, `eq:Flexible_Constraints_Lambda` (Equation (20)):
  `IsFeasibleFTConstraintMultiplier`, `ftConstraintLPObjective`,
  `IsOptimalFTConstraintMultiplier`, `IsOptimalFTConstraintMultiplier.to_isFeasible`.
* Section 3.3.2, `eq:Flexible_Propagation_Lambda` (Equation (21)): `extParamVec`,
  `extParamVec_affine_comb`, `ftClosedLoopStack`, `extParamVec_vecMul_ftClosedLoopStack`,
  `IsFeasibleFTPropagationMultiplier`, `IsFeasibleFTPropagationMultiplier.of_subset_convexHull`,
  `ftPropagationLPObjective`, `ftPropagationMaxObjective`, `IsOptimalFTPropagationMultiplier`,
  `IsOptimalFTPropagationMultiplier.to_isFeasible`.
* Section 3.3.2, Proposition 2 (`Pr:FT_RST`, `eq:FT_RST`, Equation (19)):
  `SatisfiesFTRSTConstraints`, `ft_constraint_of_multiplier`,
  `ft_step_propagation_of_multiplier`, `ft_rst_sound`.
* Section 3.4, Proposition 3(b) (`Prop:TerminalConditions`, `eq:FT_TermCond`, Equation (25)):
  `SatisfiesFTTerminalConstraints`, `ft_terminal_sound`.
* Section 4.2.2, `eq:FT_PST_Parameterization` (Equation (35)) and Corollary 2.1
  (`eq:FT_PST_propagation`, Equation (36)): `SatisfiesFTPSTConstraints`, `ft_pst_sound`,
  `ft_pst_sound_of_offline`.
* Section 4.2.2 (`main_ESM.tex:434`) & Section 6 (`eq:ExampleSystem`):
  `hyperboxMatrix`, `mem_hyperboxMatrix_halfspacePolyhedron_iff`, `hyperboxVertices`,
  `hyperboxVertices_linear_comb`, `hyperboxVertices_mem_halfspacePolyhedron`,
  `hyperboxMatrix_halfspacePolyhedron_eq_convexHull`, `hyperboxVertices_mem_convexHull_of_le`,
  `isBounded_hyperboxMatrix_halfspacePolyhedron`, `isCompact_hyperboxMatrix_halfspacePolyhedron`,
  `hyperboxMatrix_halfspacePolyhedron_smul_onesVec`,
  `hyperboxMatrix_two_halfspacePolyhedron_smul_onesVec`.

## Formalization notes

* Minor notation/typographical items in `main_ESM.tex` (with exact intended types formalized):
  1. In Equation (21) (`main_ESM.tex:279`), the vertex index range is printed as
     $j \in \mathbb{N}_1^{n_\theta}$ whereas the vertex set $\{\theta_k^j\}_{j=1}^{q_\theta}$ has
     size $q_\theta$ as in line 278; additionally, lines 281–283 place a transpose on
     $(A_s + B_s K)^T$ inside a row block whose outer transpose produces rows
     $[H_x]_i (A_s + B_s K)$ as required for $[1 \:\: \theta^T] \Lambda H_x = [H_x]_i
     A_{\mathrm{cl}}(\theta)$.
  2. In Equations (25) and (36) (`main_ESM.tex:325, 429`), the scalar inequality for row $i$ writes
     $\bar{w}$ as shorthand for the $i$-th entry $[\bar{w}]_i$ written in Equation (19).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Section 3.3.2: Flexible Tube Cross-Sections -/

/-- The flexible tube polyhedral cross-section $\{x \in \mathbb{R}^n \mid H_x (x - r_l) \le h_x\}$
parameterized by tube shape matrix $H_x$, reference point $r_l$, and offset vector $h_x$. -/
def flexibleTubeSet {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ) : Set (Fin n → ℝ) :=
  {x | H_x *ᵥ (x - r_l) ≤ h_x}

theorem flexibleTubeSet_def {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ) :
    flexibleTubeSet H_x r_l h_x = {x | H_x *ᵥ (x - r_l) ≤ h_x} := by
  rfl

@[simp, grind =]
theorem mem_flexibleTubeSet_iff {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ) (x : Fin n → ℝ) :
    x ∈ flexibleTubeSet H_x r_l h_x ↔ H_x *ᵥ (x - r_l) ≤ h_x := by
  rfl

/-- Equivalent shifted halfspace characterization of membership in a flexible tube cross-section:
$H_x (x - r_l) \le h_x \iff H_x x \le h_x + H_x r_l$. -/
theorem mem_flexibleTubeSet_iff_mulVec_le {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ) (x : Fin n → ℝ) :
    x ∈ flexibleTubeSet H_x r_l h_x ↔ H_x *ᵥ x ≤ h_x + H_x *ᵥ r_l := by
  rw [mem_flexibleTubeSet_iff, Matrix.mulVec_sub]
  constructor <;> {
    intro h i
    have hi := h i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  }

/-- Every flexible tube cross-section is a matrix halfspace polyhedron with shifted right-hand
side $h_x + H_x r_l$. -/
theorem flexibleTubeSet_eq_halfspacePolyhedron {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ) :
    flexibleTubeSet H_x r_l h_x = H_x.halfspacePolyhedron (h_x + H_x *ᵥ r_l) := by
  ext x
  rw [mem_flexibleTubeSet_iff_mulVec_le, Matrix.mem_halfspacePolyhedron_iff]

/-- Every flexible tube cross-section is convex over $\mathbb{R}$. -/
theorem flexibleTubeSet_convex {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ) :
    Convex ℝ (flexibleTubeSet H_x r_l h_x) := by
  rw [flexibleTubeSet_eq_halfspacePolyhedron]
  exact H_x.convex_halfspacePolyhedron (h_x + H_x *ᵥ r_l)

/-- Every flexible tube cross-section is closed in $\mathbb{R}^n$. -/
theorem isClosed_flexibleTubeSet {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ) :
    IsClosed (flexibleTubeSet H_x r_l h_x) := by
  rw [flexibleTubeSet_eq_halfspacePolyhedron]
  exact H_x.isClosed_halfspacePolyhedron (h_x + H_x *ᵥ r_l)

/-- If the base polytope $\{x \mid H_x x \le \mathbf{1}\}$ is bounded, then every flexible tube
cross-section $\{x \mid H_x(x - r_l) \le h_x\}$ is bounded. -/
theorem isBounded_flexibleTubeSet_of_isBounded_base {n n_x : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ)
    (hbdd : Bornology.IsBounded (H_x.halfspacePolyhedron (onesVec n_x))) :
    Bornology.IsBounded (flexibleTubeSet H_x r_l h_x) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin n → ℝ)
  let C : ℝ := 1 + ∑ i : Fin n_x, |h_x i|
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin n_x, |h_x i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have h_le_C : ∀ i : Fin n_x, h_x i ≤ C := fun i ↦ by
    have hi_le : |h_x i| ≤ ∑ j : Fin n_x, |h_x j| :=
      Finset.single_le_sum (f := fun j ↦ |h_x j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (h_x i)]
  refine (Metric.isBounded_iff_subset_closedBall (c := r_l)).mpr ⟨C * R, ?_⟩
  intro x hx
  have hscaled : C⁻¹ • (x - r_l) ∈ H_x.halfspacePolyhedron (onesVec n_x) := by
    intro i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, onesVec_apply]
    have hxi : (H_x *ᵥ (x - r_l)) i ≤ h_x i := (mem_flexibleTubeSet_iff H_x r_l h_x x).mp hx i
    have hxi_C : (H_x *ᵥ (x - r_l)) i ≤ C := le_trans hxi (h_le_C i)
    calc
      C⁻¹ * (H_x *ᵥ (x - r_l)) i ≤ C⁻¹ * C :=
        mul_le_mul_of_nonneg_left hxi_C (inv_nonneg.mpr hC_pos.le)
      _ = 1 := inv_mul_cancel₀ hC_pos.ne'
  have hball := hR hscaled
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hC_pos] at hball
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖x - r_l‖ = C * (C⁻¹ * ‖x - r_l‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
    _ ≤ C * R := mul_le_mul_of_nonneg_left hball hC_pos.le

/-- If the base polytope $\{x \mid H_x x \le \mathbf{1}\}$ is bounded, then every flexible tube
cross-section $\{x \mid H_x(x - r_l) \le h_x\}$ is compact. -/
theorem isCompact_flexibleTubeSet_of_isBounded_base {n n_x : ℕ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} (r_l : Fin n → ℝ) (h_x : Fin n_x → ℝ)
    (hbdd : Bornology.IsBounded (H_x.halfspacePolyhedron (onesVec n_x))) :
    IsCompact (flexibleTubeSet H_x r_l h_x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_flexibleTubeSet H_x r_l h_x)
    (isBounded_flexibleTubeSet_of_isBounded_base r_l h_x hbdd)

/-! ### Section 3.3.2: Offline Constraint Multiplier LPs -/

/-- Feasibility condition for the flexible-tube constraint Lagrange multiplier
$\Lambda_1 \in \mathbb{R}_{\ge 0}^{n_c \times n_x}$: entrywise nonnegativity $\Lambda_1 \ge 0$
and the dual equality $\Lambda_1 H_x = F + G K$. -/
def IsFeasibleFTConstraintMultiplier {n m n_c n_x : ℕ}
    (Z : StateInputConstraints n m n_c) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (Λ₁ : Matrix (Fin n_c) (Fin n_x) ℝ) : Prop :=
  (∀ (s : Fin n_c) (i : Fin n_x), 0 ≤ Λ₁ s i) ∧ Λ₁ * H_x = Z.F + Z.G * K

theorem isFeasibleFTConstraintMultiplier_def {n m n_c n_x : ℕ}
    (Z : StateInputConstraints n m n_c) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (Λ₁ : Matrix (Fin n_c) (Fin n_x) ℝ) :
    IsFeasibleFTConstraintMultiplier Z K H_x Λ₁ ↔
      (∀ (s : Fin n_c) (i : Fin n_x), 0 ≤ Λ₁ s i) ∧
        Λ₁ * H_x = Z.F + Z.G * K := by
  rfl

/-- Rowwise linear program objective $\lambda (\mathbf{1} + \mu H_x r_l)$ for the offline
constraint multiplier $\Lambda_1$. -/
def ftConstraintLPObjective {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (μ : ℝ) (r_l : Fin n → ℝ) (lam : Fin n_x → ℝ) : ℝ :=
  dotProduct lam (onesVec n_x + μ • (H_x *ᵥ r_l))

theorem ftConstraintLPObjective_def {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (μ : ℝ) (r_l : Fin n → ℝ) (lam : Fin n_x → ℝ) :
    ftConstraintLPObjective H_x μ r_l lam =
      dotProduct lam (onesVec n_x + μ • (H_x *ᵥ r_l)) := by
  rfl

/-- Optimality condition for the offline flexible-tube constraint multiplier $\Lambda_1$:
$\Lambda_1$ is feasible and each row $s$ minimizes `ftConstraintLPObjective H_x μ r_l` over all
nonnegative vectors $\lambda \ge 0$ satisfying $\lambda H_x = [F + G K]_s$. -/
def IsOptimalFTConstraintMultiplier {n m n_c n_x : ℕ}
    (Z : StateInputConstraints n m n_c) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (Λ₁ : Matrix (Fin n_c) (Fin n_x) ℝ) : Prop :=
  IsFeasibleFTConstraintMultiplier Z K H_x Λ₁ ∧
    ∀ (s : Fin n_c) (lam : Fin n_x → ℝ),
      (∀ i : Fin n_x, 0 ≤ lam i) →
      Matrix.vecMul lam H_x = (Z.F + Z.G * K) s →
      ftConstraintLPObjective H_x μ r_l (Λ₁ s) ≤ ftConstraintLPObjective H_x μ r_l lam

theorem isOptimalFTConstraintMultiplier_def {n m n_c n_x : ℕ}
    (Z : StateInputConstraints n m n_c) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (Λ₁ : Matrix (Fin n_c) (Fin n_x) ℝ) :
    IsOptimalFTConstraintMultiplier Z K H_x μ r_l Λ₁ ↔
      IsFeasibleFTConstraintMultiplier Z K H_x Λ₁ ∧
        ∀ (s : Fin n_c) (lam : Fin n_x → ℝ),
          (∀ i : Fin n_x, 0 ≤ lam i) →
          Matrix.vecMul lam H_x = (Z.F + Z.G * K) s →
          ftConstraintLPObjective H_x μ r_l (Λ₁ s) ≤ ftConstraintLPObjective H_x μ r_l lam := by
  rfl

/-- Every optimal offline constraint multiplier is feasible. -/
theorem IsOptimalFTConstraintMultiplier.to_isFeasible {n m n_c n_x : ℕ}
    {Z : StateInputConstraints n m n_c} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {μ : ℝ} {r_l : Fin n → ℝ}
    {Λ₁ : Matrix (Fin n_c) (Fin n_x) ℝ}
    (hOpt : IsOptimalFTConstraintMultiplier Z K H_x μ r_l Λ₁) :
    IsFeasibleFTConstraintMultiplier Z K H_x Λ₁ :=
  hOpt.1

/-! ### Section 3.3.2: Offline Propagation Multiplier LPs -/

/-- Extended parameter vector $\begin{bmatrix} 1 & \theta^\top \end{bmatrix}^\top \in
\mathbb{R}^{p+1}$ with leading entry $1$ followed by $\theta \in \mathbb{R}^p$. -/
def extParamVec {p : ℕ} (θ : Fin p → ℝ) : Fin (p + 1) → ℝ :=
  Fin.cons 1 θ

theorem extParamVec_def {p : ℕ} (θ : Fin p → ℝ) :
    extParamVec θ = Fin.cons 1 θ := by
  rfl

@[simp, grind =]
theorem extParamVec_zero {p : ℕ} (θ : Fin p → ℝ) :
    extParamVec θ 0 = 1 := by
  rfl

@[simp, grind =]
theorem extParamVec_succ {p : ℕ} (θ : Fin p → ℝ) (s : Fin p) :
    extParamVec θ s.succ = θ s := by
  rfl

/-- Affine-combination covariance of `extParamVec`: whenever $a + b = 1$, the extended parameter
map preserves affine combinations $a \theta_1 + b \theta_2$. -/
theorem extParamVec_affine_comb {p : ℕ} {a b : ℝ} (hab : a + b = 1) (θ₁ θ₂ : Fin p → ℝ) :
    extParamVec (a • θ₁ + b • θ₂) = a • extParamVec θ₁ + b • extParamVec θ₂ := by
  ext i
  refine Fin.cases ?_ (fun s ↦ ?_) i
  · simp [hab]
  · simp

/-- The $(p + 1) \times n$ directional closed-loop row stack for the $i$-th row of $H_x$, whose
$0$-th row is $[H_x (A_0 + B_0 K)]_i$ and whose $(s+1)$-th row is $[H_x (A_s + B_s K)]_i$. -/
def ftClosedLoopStack {n m p n_x : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (i : Fin n_x) : Matrix (Fin (p + 1)) (Fin n) ℝ :=
  Matrix.of (Fin.cons ((H_x * (sys.A₀ + sys.B₀ * K)) i)
    (fun s : Fin p ↦ (H_x * (sys.A s + sys.B s * K)) i))

theorem ftClosedLoopStack_def {n m p n_x : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (i : Fin n_x) :
    ftClosedLoopStack sys K H_x i =
      Matrix.of (Fin.cons ((H_x * (sys.A₀ + sys.B₀ * K)) i)
        (fun s : Fin p ↦ (H_x * (sys.A s + sys.B s * K)) i)) := by
  rfl

/-- Multiplying `ftClosedLoopStack sys K H_x i` on the left by `extParamVec θ` gives the $i$-th
row of $H_x A_{\mathrm{cl}}(\theta) = H_x (A(\theta) + B(\theta) K)$. -/
theorem extParamVec_vecMul_ftClosedLoopStack {n m p n_x : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (i : Fin n_x) (θ : Fin p → ℝ) :
    Matrix.vecMul (extParamVec θ) (ftClosedLoopStack sys K H_x i) =
      (H_x * sys.closedLoopA K θ) i := by
  have h_mat :
      H_x * sys.closedLoopA K θ =
        H_x * (sys.A₀ + sys.B₀ * K) +
          ∑ s : Fin p, θ s • (H_x * (sys.A s + sys.B s * K)) := by
    ext r c
    rw [UncertainLinearSystem.closedLoopA_def, UncertainLinearSystem.systemA_def,
      UncertainLinearSystem.systemB_def]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    have h_inner :
        ∀ j : Fin n,
          H_x r j *
              ((sys.A₀ j c + ∑ s : Fin p, θ s * sys.A s j c) +
                ∑ l : Fin m, (sys.B₀ j l + ∑ s : Fin p, θ s * sys.B s j l) * K l c) =
            H_x r j * (sys.A₀ j c + ∑ l : Fin m, sys.B₀ j l * K l c) +
              ∑ s : Fin p,
                θ s * (H_x r j * (sys.A s j c + ∑ l : Fin m, sys.B s j l * K l c)) := by
      intro j
      have hB :
          ∑ l : Fin m, (sys.B₀ j l + ∑ s : Fin p, θ s * sys.B s j l) * K l c =
            (∑ l : Fin m, sys.B₀ j l * K l c) +
              ∑ s : Fin p, θ s * ∑ l : Fin m, sys.B s j l * K l c := by
        simp only [add_mul, Finset.sum_add_distrib]
        refine congrArg ((∑ l : Fin m, sys.B₀ j l * K l c) + ·) ?_
        calc
          ∑ l : Fin m, (∑ s : Fin p, θ s * sys.B s j l) * K l c
              = ∑ l : Fin m, ∑ s : Fin p, θ s * (sys.B s j l * K l c) := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
          _ = ∑ s : Fin p, ∑ l : Fin m, θ s * (sys.B s j l * K l c) := Finset.sum_comm
          _ = ∑ s : Fin p, θ s * ∑ l : Fin m, sys.B s j l * K l c := by
                refine Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum]
      rw [hB]
      have h_sum :
          H_x r j *
              (sys.A₀ j c + (∑ s : Fin p, θ s * sys.A s j c) +
                ((∑ l : Fin m, sys.B₀ j l * K l c) +
                  ∑ s : Fin p, θ s * ∑ l : Fin m, sys.B s j l * K l c)) =
            H_x r j * (sys.A₀ j c + ∑ l : Fin m, sys.B₀ j l * K l c) +
              H_x r j *
                ((∑ s : Fin p, θ s * sys.A s j c) +
                  ∑ s : Fin p, θ s * ∑ l : Fin m, sys.B s j l * K l c) := by ring
      rw [h_sum]
      refine congrArg (H_x r j * (sys.A₀ j c + ∑ l : Fin m, sys.B₀ j l * K l c) + ·) ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    calc
      ∑ j : Fin n,
          H_x r j *
            ((sys.A₀ j c + ∑ s : Fin p, θ s * sys.A s j c) +
              ∑ l : Fin m, (sys.B₀ j l + ∑ s : Fin p, θ s * sys.B s j l) * K l c)
          = ∑ j : Fin n,
              (H_x r j * (sys.A₀ j c + ∑ l : Fin m, sys.B₀ j l * K l c) +
                ∑ s : Fin p,
                  θ s * (H_x r j * (sys.A s j c + ∑ l : Fin m, sys.B s j l * K l c))) :=
            Finset.sum_congr rfl fun j _ ↦ h_inner j
      _ = (∑ j : Fin n, H_x r j * (sys.A₀ j c + ∑ l : Fin m, sys.B₀ j l * K l c)) +
            ∑ s : Fin p,
              θ s * ∑ j : Fin n, H_x r j * (sys.A s j c + ∑ l : Fin m, sys.B s j l * K l c) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            refine congrArg (_ + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
            rw [← Finset.mul_sum]
  ext col
  rw [h_mat]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, extParamVec_zero, extParamVec_succ,
    ftClosedLoopStack_def, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_mul,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Offline feasibility condition for the flexible-tube propagation Lagrange multiplier
$\Lambda_2 \in \mathbb{R}^{(p+1) \times n_x}$ associated with row $i$ of $H_x$ and parameter
vertices $\{\theta_{\mathrm{vert}}(j)\}_{j}$: $[1 \:\: \theta_{\mathrm{vert}}(j)^\top]
\Lambda_2 \ge 0$ for every vertex $j$ and $\Lambda_2 H_x = \mathrm{ftClosedLoopStack}_i$. -/
def IsFeasibleFTPropagationMultiplier {n m p n_x q_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (θ_vert : Fin q_θ → Fin p → ℝ)
    (i : Fin n_x) (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) : Prop :=
  (∀ (j : Fin q_θ) (c : Fin n_x),
    0 ≤ Matrix.vecMul (extParamVec (θ_vert j)) Λ₂ c) ∧
  Λ₂ * H_x = ftClosedLoopStack sys K H_x i

theorem isFeasibleFTPropagationMultiplier_def {n m p n_x q_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (θ_vert : Fin q_θ → Fin p → ℝ)
    (i : Fin n_x) (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) :
    IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂ ↔
      (∀ (j : Fin q_θ) (c : Fin n_x),
        0 ≤ Matrix.vecMul (extParamVec (θ_vert j)) Λ₂ c) ∧
      Λ₂ * H_x = ftClosedLoopStack sys K H_x i := by
  rfl

/-- Any feasible propagation multiplier for vertices `θ_vert` remains feasible for any vertex
family `θ_vert'` lying inside $\mathrm{conv}(\mathrm{range}(\theta_{\mathrm{vert}}))$. -/
theorem IsFeasibleFTPropagationMultiplier.of_subset_convexHull {n m p n_x q_θ q_θ' : ℕ}
    {sys : UncertainLinearSystem n m p} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {θ_vert : Fin q_θ → Fin p → ℝ}
    {θ_vert' : Fin q_θ' → Fin p → ℝ} {i : Fin n_x}
    {Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    (hΛ₂ : IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂)
    (hsub : ∀ j' : Fin q_θ', θ_vert' j' ∈ convexHull ℝ (Set.range θ_vert)) :
    IsFeasibleFTPropagationMultiplier sys K H_x θ_vert' i Λ₂ := by
  let S : Set (Fin p → ℝ) := {θ | ∀ c : Fin n_x, 0 ≤ Matrix.vecMul (extParamVec θ) Λ₂ c}
  have hS_conv : Convex ℝ S := by
    intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab c
    change 0 ≤ Matrix.vecMul (extParamVec (a • θ₁ + b • θ₂)) Λ₂ c
    rw [extParamVec_affine_comb hab θ₁ θ₂, Matrix.add_vecMul, Matrix.smul_vecMul,
      Matrix.smul_vecMul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hθ₁ c)) (mul_nonneg hb (hθ₂ c))
  have h_verts : Set.range θ_vert ⊆ S := by
    rintro _ ⟨j, rfl⟩ c
    exact hΛ₂.1 j c
  exact ⟨fun j' c ↦ convexHull_min h_verts hS_conv (hsub j') c, hΛ₂.2⟩

/-- Vertex-evaluated linear program objective
$[1 \:\: \theta_j^\top] \Lambda_2 (\mathbf{1} + \mu H_x r_l)$ for the offline propagation
multiplier $\Lambda_2$. -/
def ftPropagationLPObjective {n p n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (μ : ℝ) (r_l : Fin n → ℝ) (θ_j : Fin p → ℝ)
    (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) : ℝ :=
  dotProduct (Matrix.vecMul (extParamVec θ_j) Λ₂) (onesVec n_x + μ • (H_x *ᵥ r_l))

theorem ftPropagationLPObjective_def {n p n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (μ : ℝ) (r_l : Fin n → ℝ) (θ_j : Fin p → ℝ)
    (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) :
    ftPropagationLPObjective H_x μ r_l θ_j Λ₂ =
      dotProduct (Matrix.vecMul (extParamVec θ_j) Λ₂) (onesVec n_x + μ • (H_x *ᵥ r_l)) := by
  rfl

/-- Worst-case vertex objective $\max_j [1 \:\: \theta_{\mathrm{vert}}(j)^\top] \Lambda_2
(\mathbf{1} + \mu H_x r_l)$ minimized in the offline propagation multiplier problem, defaulting to
`0` when the vertex index set is empty. -/
def ftPropagationMaxObjective {n p n_x q_θ : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (θ_vert : Fin q_θ → Fin p → ℝ) (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin q_θ)).Nonempty then
    Finset.univ.sup' h (fun j ↦ ftPropagationLPObjective H_x μ r_l (θ_vert j) Λ₂)
  else 0

theorem ftPropagationMaxObjective_def {n p n_x q_θ : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (θ_vert : Fin q_θ → Fin p → ℝ) (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) :
    ftPropagationMaxObjective H_x μ r_l θ_vert Λ₂ =
      if h : (Finset.univ : Finset (Fin q_θ)).Nonempty then
        Finset.univ.sup' h (fun j ↦ ftPropagationLPObjective H_x μ r_l (θ_vert j) Λ₂)
      else 0 := by
  rfl

/-- Each vertex objective is bounded above by `ftPropagationMaxObjective`. -/
theorem ftPropagationLPObjective_le_ftPropagationMaxObjective {n p n_x q_θ : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (θ_vert : Fin q_θ → Fin p → ℝ) (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (j : Fin q_θ) :
    ftPropagationLPObjective H_x μ r_l (θ_vert j) Λ₂ ≤
      ftPropagationMaxObjective H_x μ r_l θ_vert Λ₂ := by
  rw [ftPropagationMaxObjective_def]
  split_ifs with hne
  · exact Finset.le_sup' (fun j' ↦ ftPropagationLPObjective H_x μ r_l (θ_vert j') Λ₂)
      (Finset.mem_univ j)
  · exact False.elim (hne ⟨j, Finset.mem_univ j⟩)

/-- Upper-bound characterization of `ftPropagationMaxObjective` when the vertex index set is
nonempty. -/
theorem ftPropagationMaxObjective_le_iff {n p n_x q_θ : ℕ} [NeZero q_θ]
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (θ_vert : Fin q_θ → Fin p → ℝ) (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) (M : ℝ) :
    ftPropagationMaxObjective H_x μ r_l θ_vert Λ₂ ≤ M ↔
      ∀ j : Fin q_θ, ftPropagationLPObjective H_x μ r_l (θ_vert j) Λ₂ ≤ M := by
  rw [ftPropagationMaxObjective_def]
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩
  · exact False.elim (hne ⟨0, Finset.mem_univ (0 : Fin q_θ)⟩)

/-- Optimality condition for the offline flexible-tube propagation multiplier $\Lambda_2$ for row
$i$: $\Lambda_2$ is feasible and minimizes `ftPropagationMaxObjective` over all feasible
propagation multipliers $\Lambda_2'$. -/
def IsOptimalFTPropagationMultiplier {n m p n_x q_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (θ_vert : Fin q_θ → Fin p → ℝ) (i : Fin n_x)
    (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) : Prop :=
  IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂ ∧
    ∀ Λ₂' : Matrix (Fin (p + 1)) (Fin n_x) ℝ,
      IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂' →
      ftPropagationMaxObjective H_x μ r_l θ_vert Λ₂ ≤
        ftPropagationMaxObjective H_x μ r_l θ_vert Λ₂'

theorem isOptimalFTPropagationMultiplier_def {n m p n_x q_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (μ : ℝ) (r_l : Fin n → ℝ)
    (θ_vert : Fin q_θ → Fin p → ℝ) (i : Fin n_x)
    (Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ) :
    IsOptimalFTPropagationMultiplier sys K H_x μ r_l θ_vert i Λ₂ ↔
      IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂ ∧
        ∀ Λ₂' : Matrix (Fin (p + 1)) (Fin n_x) ℝ,
          IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂' →
          ftPropagationMaxObjective H_x μ r_l θ_vert Λ₂ ≤
            ftPropagationMaxObjective H_x μ r_l θ_vert Λ₂' := by
  rfl

/-- Every optimal offline propagation multiplier is feasible. -/
theorem IsOptimalFTPropagationMultiplier.to_isFeasible {n m p n_x q_θ : ℕ}
    {sys : UncertainLinearSystem n m p} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {μ : ℝ} {r_l : Fin n → ℝ}
    {θ_vert : Fin q_θ → Fin p → ℝ} {i : Fin n_x}
    {Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    (hOpt : IsOptimalFTPropagationMultiplier sys K H_x μ r_l θ_vert i Λ₂) :
    IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂ :=
  hOpt.1

/-! ### Section 3.3.2: Flexible Robust State Tube Constraints and Soundness -/

/-- The online linear inequalities ensuring state-input constraint satisfaction and robust
set-dynamics propagation for a flexible robust state tube at step $k$. -/
def SatisfiesFTRSTConstraints {n m p n_c n_x q_θ N : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (w_bar : Fin n_x → ℝ) (θ_vert : Fin q_θ → Fin p → ℝ)
    (Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (h_x : Fin (N + 1) → Fin n_x → ℝ) (v : Fin N → Fin m → ℝ) : Prop :=
  (∀ l : Fin N,
    Λ₁ l *ᵥ (h_x l.castSucc + H_x *ᵥ r (k + l.val)) +
      Z.G *ᵥ (v l - K *ᵥ r (k + l.val)) ≤ onesVec n_c) ∧
  (H_x *ᵥ (x_k - r k) ≤ h_x 0) ∧
  (∀ (l : Fin N) (i : Fin n_x) (j : Fin q_θ),
    dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂ l i))
        (h_x l.castSucc + H_x *ᵥ r (k + l.val)) -
      (H_x *ᵥ r (k + l.val + 1)) i -
      (H_x *ᵥ (sys.systemB (θ_vert j) *ᵥ (K *ᵥ r (k + l.val) - v l))) i +
      w_bar i ≤ h_x l.succ i)

theorem satisfiesFTRSTConstraints_def {n m p n_c n_x q_θ N : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (w_bar : Fin n_x → ℝ) (θ_vert : Fin q_θ → Fin p → ℝ)
    (Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (h_x : Fin (N + 1) → Fin n_x → ℝ) (v : Fin N → Fin m → ℝ) :
    SatisfiesFTRSTConstraints sys Z K H_x w_bar θ_vert Λ₁ Λ₂ k x_k r h_x v ↔
      (∀ l : Fin N,
        Λ₁ l *ᵥ (h_x l.castSucc + H_x *ᵥ r (k + l.val)) +
          Z.G *ᵥ (v l - K *ᵥ r (k + l.val)) ≤ onesVec n_c) ∧
      (H_x *ᵥ (x_k - r k) ≤ h_x 0) ∧
      (∀ (l : Fin N) (i : Fin n_x) (j : Fin q_θ),
        dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂ l i))
            (h_x l.castSucc + H_x *ᵥ r (k + l.val)) -
          (H_x *ᵥ r (k + l.val + 1)) i -
          (H_x *ᵥ (sys.systemB (θ_vert j) *ᵥ (K *ᵥ r (k + l.val) - v l))) i +
          w_bar i ≤ h_x l.succ i) := by
  rfl

/-- Single-step flexible-tube constraint lemma: if $\Lambda_1$ is a feasible constraint multiplier
and $\Lambda_1 (h_{x,l} + H_x r_l) + G (v_l - K r_l) \le \mathbf{1}$, then every
$x \in \{x \mid H_x (x - r_l) \le h_{x,l}\}$ satisfies $(x, K(x - r_l) + v_l) \in \mathbb{Z}$. -/
theorem ft_constraint_of_multiplier {n m n_c n_x : ℕ}
    {Z : StateInputConstraints n m n_c} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {Λ₁ : Matrix (Fin n_c) (Fin n_x) ℝ}
    (hΛ₁ : IsFeasibleFTConstraintMultiplier Z K H_x Λ₁)
    {r_l : Fin n → ℝ} {h_x_l : Fin n_x → ℝ} {v_l : Fin m → ℝ}
    (hIneq : Λ₁ *ᵥ (h_x_l + H_x *ᵥ r_l) + Z.G *ᵥ (v_l - K *ᵥ r_l) ≤ onesVec n_c)
    {x : Fin n → ℝ} (hx : x ∈ flexibleTubeSet H_x r_l h_x_l) :
    (x, tubeControlLaw K r_l v_l x) ∈ Z.carrier := by
  rw [mem_stateInputConstraints_iff]
  have hx_le : H_x *ᵥ x ≤ h_x_l + H_x *ᵥ r_l :=
    (mem_flexibleTubeSet_iff_mulVec_le H_x r_l h_x_l x).mp hx
  have hΛx : Λ₁ *ᵥ (H_x *ᵥ x) ≤ Λ₁ *ᵥ (h_x_l + H_x *ᵥ r_l) :=
    mulVec_mono_of_nonneg hΛ₁.1 hx_le
  rw [Matrix.mulVec_mulVec, hΛ₁.2] at hΛx
  have h_decomp :
      Z.F *ᵥ x + Z.G *ᵥ tubeControlLaw K r_l v_l x =
        (Z.F + Z.G * K) *ᵥ x + Z.G *ᵥ (v_l - K *ᵥ r_l) := by
    ext s
    simp only [tubeControlLaw_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
    ring
  rw [h_decomp]
  intro s
  have hs1 := hΛx s
  have hs2 := hIneq s
  simp only [Pi.add_apply] at hs2 ⊢
  linarith

/-- Single-step flexible-tube propagation lemma: if $\Lambda_{2,l}^i$ is a feasible propagation
multiplier for each row $i$, $H_x w \le \bar{w}$ holds on $\mathbb{W}$, and the propagation
inequality holds at every vertex $\theta_{\mathrm{vert}}(j)$, then any state in
$\{x \mid H_x (x - r_l) \le h_{x,l}\}$ maps into $\{x^+ \mid H_x (x^+ - r_{\mathrm{next}}) \le
h_{x,\mathrm{next}}\}$ for all $\theta \in \Theta_k \subseteq
\mathrm{conv}(\mathrm{range}(\theta_{\mathrm{vert}}))$ and $w \in \mathbb{W}$. -/
theorem ft_step_propagation_of_multiplier {n m p n_x q_θ : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {Θ_k : Set (Fin p → ℝ)} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ}
    {θ_vert : Fin q_θ → Fin p → ℝ}
    {Λ₂_l : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    (hw_bar : ∀ w ∈ W, H_x *ᵥ w ≤ w_bar)
    (hΛ₂ : ∀ i : Fin n_x, IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i (Λ₂_l i))
    (hΘ_hull : Θ_k ⊆ convexHull ℝ (Set.range θ_vert))
    {r_l r_next : Fin n → ℝ} {h_x_l h_x_next : Fin n_x → ℝ} {v_l : Fin m → ℝ}
    (hIneq : ∀ (i : Fin n_x) (j : Fin q_θ),
      dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂_l i))
          (h_x_l + H_x *ᵥ r_l) -
        (H_x *ᵥ r_next) i -
        (H_x *ᵥ (sys.systemB (θ_vert j) *ᵥ (K *ᵥ r_l - v_l))) i +
        w_bar i ≤ h_x_next i)
    {x : Fin n → ℝ} (hx : x ∈ flexibleTubeSet H_x r_l h_x_l)
    {θ : Fin p → ℝ} (hθ : θ ∈ Θ_k) {w : Fin n → ℝ} (hw : w ∈ W) :
    sys.step θ x (tubeControlLaw K r_l v_l x) w ∈ flexibleTubeSet H_x r_next h_x_next := by
  let u_x := tubeControlLaw K r_l v_l x
  let S_θ : Set (Fin p → ℝ) :=
    {θ' | sys.step θ' x u_x w ∈ flexibleTubeSet H_x r_next h_x_next}
  have hS_conv : Convex ℝ S_θ := by
    intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab i
    have h_aff :
        sys.step (a • θ₁ + b • θ₂) x u_x w - r_next =
          a • (sys.step θ₁ x u_x w - r_next) + b • (sys.step θ₂ x u_x w - r_next) := by
      rw [UncertainLinearSystem.step_def, UncertainLinearSystem.step_def,
        UncertainLinearSystem.step_def,
        sys.systemA_mulVec_add_systemB_mulVec, sys.systemA_mulVec_add_systemB_mulVec,
        sys.systemA_mulVec_add_systemB_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext row
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (sys.A₀ *ᵥ x) row + (sys.B₀ *ᵥ u_x) row +
            (a * (sys.regressorD x u_x *ᵥ θ₁) row + b * (sys.regressorD x u_x *ᵥ θ₂) row) +
            w row - r_next row
            = (a + b) * ((sys.A₀ *ᵥ x) row + (sys.B₀ *ᵥ u_x) row + w row - r_next row) +
                a * (sys.regressorD x u_x *ᵥ θ₁) row + b * (sys.regressorD x u_x *ᵥ θ₂) row := by
              rw [hab]; ring
        _ = a * ((sys.A₀ *ᵥ x) row + (sys.B₀ *ᵥ u_x) row +
              (sys.regressorD x u_x *ᵥ θ₁) row + w row - r_next row) +
            b * ((sys.A₀ *ᵥ x) row + (sys.B₀ *ᵥ u_x) row +
              (sys.regressorD x u_x *ᵥ θ₂) row + w row - r_next row) := by ring
    have hθ₁' : (H_x *ᵥ (sys.step θ₁ x u_x w - r_next)) i ≤ h_x_next i :=
      (mem_flexibleTubeSet_iff H_x r_next h_x_next _).mp hθ₁ i
    have hθ₂' : (H_x *ᵥ (sys.step θ₂ x u_x w - r_next)) i ≤ h_x_next i :=
      (mem_flexibleTubeSet_iff H_x r_next h_x_next _).mp hθ₂ i
    change (H_x *ᵥ (sys.step (a • θ₁ + b • θ₂) x u_x w - r_next)) i ≤ h_x_next i
    rw [h_aff, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc
      a * (H_x *ᵥ (sys.step θ₁ x u_x w - r_next)) i +
          b * (H_x *ᵥ (sys.step θ₂ x u_x w - r_next)) i
          ≤ a * h_x_next i + b * h_x_next i :=
            add_le_add (mul_le_mul_of_nonneg_left hθ₁' ha)
              (mul_le_mul_of_nonneg_left hθ₂' hb)
      _ = (a + b) * h_x_next i := by ring
      _ = h_x_next i := by rw [hab, one_mul]
  have hx_le : H_x *ᵥ x ≤ h_x_l + H_x *ᵥ r_l :=
    (mem_flexibleTubeSet_iff_mulVec_le H_x r_l h_x_l x).mp hx
  have hHw : H_x *ᵥ w ≤ w_bar := hw_bar w hw
  have h_verts : Set.range θ_vert ⊆ S_θ := by
    rintro _ ⟨j, rfl⟩
    rw [Set.mem_ofPred_eq, mem_flexibleTubeSet_iff]
    intro i
    have h_step_eq :
        sys.step (θ_vert j) x u_x w - r_next =
          sys.closedLoopA K (θ_vert j) *ᵥ x -
            sys.systemB (θ_vert j) *ᵥ (K *ᵥ r_l - v_l) + w - r_next := by
      rw [sys.step_tubeControlLaw K (θ_vert j) r_l v_l x w]
      have h_neg : v_l - K *ᵥ r_l = -(K *ᵥ r_l - v_l) := by
        ext s; simp only [Pi.sub_apply, Pi.neg_apply]; ring
      rw [h_neg, Matrix.mulVec_neg]
      ext row; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
    have h_cl_row :
        (H_x *ᵥ (sys.closedLoopA K (θ_vert j) *ᵥ x)) i =
          dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂_l i)) (H_x *ᵥ x) := by
      rw [Matrix.mulVec_mulVec]
      change dotProduct ((H_x * sys.closedLoopA K (θ_vert j)) i) x = _
      rw [← extParamVec_vecMul_ftClosedLoopStack sys K H_x i (θ_vert j),
        ← (hΛ₂ i).2, ← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    rw [h_step_eq, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub]
    have h_dot_le :
        dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂_l i)) (H_x *ᵥ x) ≤
          dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂_l i))
            (h_x_l + H_x *ᵥ r_l) :=
      dotProduct_mono_right_of_nonneg ((hΛ₂ i).1 j) hx_le
    have h_wi := hHw i
    have h_ineq_ij := hIneq i j
    simp only [Pi.sub_apply, Pi.add_apply] at h_cl_row h_dot_le ⊢
    linarith
  exact convexHull_min h_verts hS_conv (hΘ_hull hθ)

/-- Soundness of the flexible robust state tube construction: under feasible offline multipliers
$\Lambda_1$ and $\Lambda_2$, a support bound $H_x w \le \bar{w}$ on $\mathbb{W}$, a vertex
convex-hull enclosure $\Theta_k \subseteq \mathrm{conv}(\mathrm{range}(\theta_{\mathrm{vert}}))$,
and `SatisfiesFTRSTConstraints`, the parameterized sets $\{x \mid H_x (x - r_{k+l}) \le h_{x,l}\}$
form a valid `IsRobustStateTube`. -/
theorem ft_rst_sound {n m p n_c n_x q_θ N k : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {Θ_k : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {w_bar : Fin n_x → ℝ} {θ_vert : Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {h_x : Fin (N + 1) → Fin n_x → ℝ} {v : Fin N → Fin m → ℝ}
    (hw_bar : ∀ w ∈ W, H_x *ᵥ w ≤ w_bar)
    (hΛ₁ : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁ l))
    (hΛ₂ : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i (Λ₂ l i))
    (hΘ_hull : Θ_k ⊆ convexHull ℝ (Set.range θ_vert))
    (hFT : SatisfiesFTRSTConstraints sys Z K H_x w_bar θ_vert Λ₁ Λ₂ k x_k r h_x v) :
    IsRobustStateTube sys Z W Θ_k K N k x_k r v
      (fun l ↦ flexibleTubeSet H_x (r (k + l.val)) (h_x l)) := by
  rw [isRobustStateTube_def]
  rcases hFT with ⟨h19a, h19b, h19c⟩
  refine ⟨(mem_flexibleTubeSet_iff H_x (r k) (h_x 0) x_k).mpr h19b,
    fun l x hx ↦ ft_constraint_of_multiplier (hΛ₁ l) (h19a l) hx, ?_⟩
  intro l x hx θ hθ w hw
  have h_idx : k + l.succ.val = k + l.val + 1 := by rw [Fin.val_succ, Nat.add_assoc]
  rw [h_idx]
  exact ft_step_propagation_of_multiplier hw_bar (hΛ₂ l) hΘ_hull (h19c l) hx hθ hw

/-! ### Section 3.4(b): Flexible Terminal Invariant Set Conditions -/

/-- Terminal linear inequalities for the flexible terminal set
$\mathbb{X}_N^F = \{x \mid H_x (x - r_N) \le h_{x,N}\}$ under terminal control law
$u_N(x) = K(x - r_N) + v_N$. -/
def SatisfiesFTTerminalConstraints {n m p n_c n_x q_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (w_bar : Fin n_x → ℝ) (θ_vert : Fin q_θ → Fin p → ℝ)
    (Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (r_N : Fin n → ℝ) (h_x_N : Fin n_x → ℝ) (v_N : Fin m → ℝ) : Prop :=
  (Λ₁_N *ᵥ (h_x_N + H_x *ᵥ r_N) + Z.G *ᵥ (v_N - K *ᵥ r_N) ≤ onesVec n_c) ∧
  (∀ (i : Fin n_x) (j : Fin q_θ),
    dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂_N i))
        (h_x_N + H_x *ᵥ r_N) -
      (H_x *ᵥ r_N) i -
      (H_x *ᵥ (sys.systemB (θ_vert j) *ᵥ (K *ᵥ r_N - v_N))) i +
      w_bar i ≤ h_x_N i)

theorem satisfiesFTTerminalConstraints_def {n m p n_c n_x q_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (w_bar : Fin n_x → ℝ) (θ_vert : Fin q_θ → Fin p → ℝ)
    (Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (r_N : Fin n → ℝ) (h_x_N : Fin n_x → ℝ) (v_N : Fin m → ℝ) :
    SatisfiesFTTerminalConstraints sys Z K H_x w_bar θ_vert Λ₁_N Λ₂_N r_N h_x_N v_N ↔
      (Λ₁_N *ᵥ (h_x_N + H_x *ᵥ r_N) + Z.G *ᵥ (v_N - K *ᵥ r_N) ≤ onesVec n_c) ∧
      (∀ (i : Fin n_x) (j : Fin q_θ),
        dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) (Λ₂_N i))
            (h_x_N + H_x *ᵥ r_N) -
          (H_x *ᵥ r_N) i -
          (H_x *ᵥ (sys.systemB (θ_vert j) *ᵥ (K *ᵥ r_N - v_N))) i +
          w_bar i ≤ h_x_N i) := by
  rfl

/-- Soundness of the flexible terminal invariant set conditions: under feasible multipliers
$\Lambda_{1,N}$ and $\Lambda_{2,N}$, a support bound $H_x w \le \bar{w}$ on $\mathbb{W}$,
$\Theta_k \subseteq \mathrm{conv}(\mathrm{range}(\theta_{\mathrm{vert}}))$, and
`SatisfiesFTTerminalConstraints`, the flexible terminal set `{x | H_x (x - r_N) ≤ h_x_N}` satisfies
`IsTerminalInvariantSet`. -/
theorem ft_terminal_sound {n m p n_c n_x q_θ : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {Θ_k : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {w_bar : Fin n_x → ℝ} {θ_vert : Fin q_θ → Fin p → ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {r_N : Fin n → ℝ} {h_x_N : Fin n_x → ℝ} {v_N : Fin m → ℝ}
    (hw_bar : ∀ w ∈ W, H_x *ᵥ w ≤ w_bar)
    (hΛ₁_N : IsFeasibleFTConstraintMultiplier Z K H_x Λ₁_N)
    (hΛ₂_N : ∀ i : Fin n_x, IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i (Λ₂_N i))
    (hΘ_hull : Θ_k ⊆ convexHull ℝ (Set.range θ_vert))
    (hTerm : SatisfiesFTTerminalConstraints sys Z K H_x w_bar θ_vert Λ₁_N Λ₂_N r_N h_x_N v_N) :
    IsTerminalInvariantSet sys Z W Θ_k K r_N v_N (flexibleTubeSet H_x r_N h_x_N) := by
  rw [isTerminalInvariantSet_def]
  exact ⟨fun _ hx _ hθ _ hw ↦
      ft_step_propagation_of_multiplier hw_bar hΛ₂_N hΘ_hull hTerm.2 hx hθ hw,
    fun _ hx ↦ ft_constraint_of_multiplier hΛ₁_N hTerm.1 hx⟩

/-! ### Section 4.2.2: Flexible Predicted State Tube Constraints and Soundness -/

/-- The predicted state tube constraints for the flexible parameterization
$\hat{\mathbb{X}}_{l|k}^F = \{x \mid H_x (x - r_{k+l}) \le \hat{h}_{x,l}\}$ with stagewise
predicted parameter vertices $\{\hat{\theta}_{l|k}^j\}_{j}$. -/
def SatisfiesFTPSTConstraints {n m p n_x q_θ N : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ)
    (θ_hat_vert : Fin N → Fin q_θ → Fin p → ℝ)
    (Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (h_x_hat : Fin (N + 1) → Fin n_x → ℝ) (v : Fin N → Fin m → ℝ) : Prop :=
  (H_x *ᵥ (x_k - r k) ≤ h_x_hat 0) ∧
  (∀ (l : Fin N) (i : Fin n_x) (j : Fin q_θ),
    dotProduct (Matrix.vecMul (extParamVec (θ_hat_vert l j)) (Λ₂ l i))
        (h_x_hat l.castSucc + H_x *ᵥ r (k + l.val)) -
      (H_x *ᵥ r (k + l.val + 1)) i -
      (H_x *ᵥ (sys.systemB (θ_hat_vert l j) *ᵥ (K *ᵥ r (k + l.val) - v l))) i +
      w_bar i ≤ h_x_hat l.succ i)

theorem satisfiesFTPSTConstraints_def {n m p n_x q_θ N : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ)
    (θ_hat_vert : Fin N → Fin q_θ → Fin p → ℝ)
    (Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (h_x_hat : Fin (N + 1) → Fin n_x → ℝ) (v : Fin N → Fin m → ℝ) :
    SatisfiesFTPSTConstraints sys K H_x w_bar θ_hat_vert Λ₂ k x_k r h_x_hat v ↔
      (H_x *ᵥ (x_k - r k) ≤ h_x_hat 0) ∧
      (∀ (l : Fin N) (i : Fin n_x) (j : Fin q_θ),
        dotProduct (Matrix.vecMul (extParamVec (θ_hat_vert l j)) (Λ₂ l i))
            (h_x_hat l.castSucc + H_x *ᵥ r (k + l.val)) -
          (H_x *ᵥ r (k + l.val + 1)) i -
          (H_x *ᵥ (sys.systemB (θ_hat_vert l j) *ᵥ (K *ᵥ r (k + l.val) - v l))) i +
          w_bar i ≤ h_x_hat l.succ i) := by
  rfl

/-- Soundness of the flexible predicted state tube construction when propagation multipliers are
feasible on the stagewise predicted vertices `θ_hat_vert l` and
$\hat{\Theta}_{l|k} \subseteq \mathrm{conv}(\mathrm{range}(\hat{\theta}_{l|k}))$. -/
theorem ft_pst_sound {n m p n_x q_θ N k : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {w_bar : Fin n_x → ℝ} {θ_hat_vert : Fin N → Fin q_θ → Fin p → ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {h_x_hat : Fin (N + 1) → Fin n_x → ℝ} {v : Fin N → Fin m → ℝ}
    {Θ_hat : Fin N → Set (Fin p → ℝ)}
    (hw_bar : ∀ w ∈ W, H_x *ᵥ w ≤ w_bar)
    (hΛ₂ : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (θ_hat_vert l) i (Λ₂ l i))
    (hΘ_hull : ∀ l : Fin N, Θ_hat l ⊆ convexHull ℝ (Set.range (θ_hat_vert l)))
    (hPST : SatisfiesFTPSTConstraints sys K H_x w_bar θ_hat_vert Λ₂ k x_k r h_x_hat v) :
    IsPredictedStateTube sys W K N k x_k r v Θ_hat
      (fun l ↦ flexibleTubeSet H_x (r (k + l.val)) (h_x_hat l)) := by
  rw [isPredictedStateTube_def]
  rcases hPST with ⟨h36a, h36b⟩
  refine ⟨(mem_flexibleTubeSet_iff H_x (r k) (h_x_hat 0) x_k).mpr h36a, ?_⟩
  intro l x hx θ hθ w hw
  have h_idx : k + l.succ.val = k + l.val + 1 := by rw [Fin.val_succ, Nat.add_assoc]
  rw [h_idx]
  exact ft_step_propagation_of_multiplier hw_bar (hΛ₂ l) (hΘ_hull l) (h36b l) hx hθ hw

/-- Soundness of the flexible predicted state tube construction using offline multipliers computed
on fixed outer parameter vertices `θ_vert`, provided each predicted vertex lies in
$\mathrm{conv}(\mathrm{range}(\theta_{\mathrm{vert}}))$. -/
theorem ft_pst_sound_of_offline {n m p n_x q_θ q_θ' N k : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {w_bar : Fin n_x → ℝ} {θ_vert : Fin q_θ → Fin p → ℝ}
    {θ_hat_vert : Fin N → Fin q_θ' → Fin p → ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {h_x_hat : Fin (N + 1) → Fin n_x → ℝ} {v : Fin N → Fin m → ℝ}
    {Θ_hat : Fin N → Set (Fin p → ℝ)}
    (hw_bar : ∀ w ∈ W, H_x *ᵥ w ≤ w_bar)
    (hΛ₂ : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i (Λ₂ l i))
    (hvert_sub : ∀ (l : Fin N) (j : Fin q_θ'),
      θ_hat_vert l j ∈ convexHull ℝ (Set.range θ_vert))
    (hΘ_hull : ∀ l : Fin N, Θ_hat l ⊆ convexHull ℝ (Set.range (θ_hat_vert l)))
    (hPST : SatisfiesFTPSTConstraints sys K H_x w_bar θ_hat_vert Λ₂ k x_k r h_x_hat v) :
    IsPredictedStateTube sys W K N k x_k r v Θ_hat
      (fun l ↦ flexibleTubeSet H_x (r (k + l.val)) (h_x_hat l)) :=
  ft_pst_sound hw_bar (fun l i ↦ (hΛ₂ l i).of_subset_convexHull (hvert_sub l)) hΘ_hull hPST

/-! ### General Coordinate Hyperbox Representation -/

/-- Coordinate hyperbox matrix $H_{\mathrm{box}} \in \mathbb{R}^{(p+p) \times p}$ whose first $p$
rows are the standard basis vectors $+e_i$ and whose last $p$ rows are $-e_i$. -/
def hyperboxMatrix (p : ℕ) : Matrix (Fin (p + p)) (Fin p) ℝ :=
  Matrix.of fun r c ↦
    if r.val < p then (if r.val = c.val then 1 else 0)
    else if r.val = p + c.val then -1 else 0

theorem hyperboxMatrix_def (p : ℕ) :
    hyperboxMatrix p =
      Matrix.of fun r c ↦
        if r.val < p then (if r.val = c.val then 1 else 0)
        else if r.val = p + c.val then -1 else 0 := by
  rfl

@[simp, grind =]
theorem hyperboxMatrix_apply (p : ℕ) (r : Fin (p + p)) (c : Fin p) :
    hyperboxMatrix p r c =
      if r.val < p then (if r.val = c.val then 1 else 0)
      else if r.val = p + c.val then -1 else 0 := by
  rfl

/-- Evaluating the $i$-th upper-bound row of `hyperboxMatrix p` on $\theta$ yields $\theta_i$. -/
theorem hyperboxMatrix_mulVec_top (p : ℕ) (θ : Fin p → ℝ) (i : Fin p) :
    (hyperboxMatrix p *ᵥ θ) ⟨i.val, by omega⟩ = θ i := by
  simp only [Matrix.mulVec, dotProduct, hyperboxMatrix_apply, i.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci
    have hne : i.val ≠ c.val := fun h ↦ hci (Fin.ext h.symm)
    simp [hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Evaluating the $i$-th lower-bound row of `hyperboxMatrix p` on $\theta$ yields $-\theta_i$. -/
theorem hyperboxMatrix_mulVec_bot (p : ℕ) (θ : Fin p → ℝ) (i : Fin p) :
    (hyperboxMatrix p *ᵥ θ) ⟨p + i.val, by omega⟩ = -θ i := by
  have hnotlt : ¬ (p + i.val < p) := by omega
  simp only [Matrix.mulVec, dotProduct, hyperboxMatrix_apply, hnotlt, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro c _ hci
    have hne : i.val ≠ c.val := fun h ↦ hci (Fin.ext h.symm)
    simp [hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Membership in the halfspace polyhedron cut out by `hyperboxMatrix p` is equivalent to
coordinatewise box inequalities $-h_{p+i} \le \theta_i \le h_i$. -/
theorem mem_hyperboxMatrix_halfspacePolyhedron_iff {p : ℕ} {h : Fin (p + p) → ℝ}
    {θ : Fin p → ℝ} :
    θ ∈ (hyperboxMatrix p).halfspacePolyhedron h ↔
      ∀ i : Fin p, -h ⟨p + i.val, by omega⟩ ≤ θ i ∧ θ i ≤ h ⟨i.val, by omega⟩ := by
  rw [Matrix.mem_halfspacePolyhedron_iff]
  constructor
  · intro hθ i
    have htop := hθ ⟨i.val, by omega⟩
    have hbot := hθ ⟨p + i.val, by omega⟩
    rw [hyperboxMatrix_mulVec_top] at htop
    rw [hyperboxMatrix_mulVec_bot] at hbot
    exact ⟨by linarith, htop⟩
  · intro hθ r
    rcases lt_or_ge r.val p with hr | hr
    · let i : Fin p := ⟨r.val, hr⟩
      have hr_eq : r = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hr_eq, hyperboxMatrix_mulVec_top]
      exact (hθ i).2
    · let i : Fin p := ⟨r.val - p, by omega⟩
      have hr_eq : r = ⟨p + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hr_eq, hyperboxMatrix_mulVec_bot]
      linarith [(hθ i).1]

/-- A hyperbox halfspace polyhedron equals the Cartesian product of the closed intervals
$[-h_{p+i}, h_i]$. -/
theorem hyperboxMatrix_halfspacePolyhedron_eq_pi_Icc (p : ℕ) (h : Fin (p + p) → ℝ) :
    (hyperboxMatrix p).halfspacePolyhedron h =
      Set.pi Set.univ fun i : Fin p ↦ Set.Icc (-h ⟨p + i.val, by omega⟩) (h ⟨i.val, by omega⟩) := by
  ext θ
  rw [mem_hyperboxMatrix_halfspacePolyhedron_iff]
  simp only [Set.mem_univ_pi, Set.mem_Icc]

/-- The $2^p$ corner vertices of the coordinate hyperbox defined by `h : Fin (p + p) → ℝ`,
indexed by binary bitmask `j : Fin (2 ^ p)`. -/
def hyperboxVertices (p : ℕ) (h : Fin (p + p) → ℝ) : Fin (2 ^ p) → Fin p → ℝ :=
  fun j i ↦ if Nat.testBit j.val i.val then -h ⟨p + i.val, by omega⟩ else h ⟨i.val, by omega⟩

theorem hyperboxVertices_def (p : ℕ) (h : Fin (p + p) → ℝ) :
    hyperboxVertices p h =
      fun j i ↦
        if Nat.testBit j.val i.val then -h ⟨p + i.val, by omega⟩ else h ⟨i.val, by omega⟩ := by
  rfl

@[simp, grind =]
theorem hyperboxVertices_apply (p : ℕ) (h : Fin (p + p) → ℝ)
    (j : Fin (2 ^ p)) (i : Fin p) :
    hyperboxVertices p h j i =
      if Nat.testBit j.val i.val then -h ⟨p + i.val, by omega⟩ else h ⟨i.val, by omega⟩ := by
  rfl

/-- Linearity of the hyperbox vertex parameterization in the right-hand side vector `h`. -/
theorem hyperboxVertices_linear_comb (p : ℕ) (a b : ℝ) (h₁ h₂ : Fin (p + p) → ℝ) :
    hyperboxVertices p (a • h₁ + b • h₂) =
      a • hyperboxVertices p h₁ + b • hyperboxVertices p h₂ := by
  ext j i
  simp only [hyperboxVertices_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Whenever every interval $[-h_{p+i}, h_i]$ is nonempty, each hyperbox vertex lies in the
hyperbox halfspace polyhedron. -/
theorem hyperboxVertices_mem_halfspacePolyhedron {p : ℕ} {h : Fin (p + p) → ℝ}
    (hh : ∀ i : Fin p, -h ⟨p + i.val, by omega⟩ ≤ h ⟨i.val, by omega⟩) (j : Fin (2 ^ p)) :
    hyperboxVertices p h j ∈ (hyperboxMatrix p).halfspacePolyhedron h := by
  rw [mem_hyperboxMatrix_halfspacePolyhedron_iff]
  intro i
  simp only [hyperboxVertices_apply]
  split_ifs
  · exact ⟨le_rfl, hh i⟩
  · exact ⟨hh i, le_rfl⟩

private def hyperboxLower {p : ℕ} (h : Fin (p + p) → ℝ) : Fin p → ℝ :=
  fun i ↦ -h ⟨p + i.val, by omega⟩

private def hyperboxGen {p : ℕ} (h : Fin (p + p) → ℝ) : Fin p → Fin p → ℝ :=
  fun i ↦ Pi.single i (h ⟨i.val, by omega⟩ - hyperboxLower h i)

private lemma exists_nat_lt_two_pow_testBit :
    ∀ (p : ℕ) (P : Fin p → Bool),
      ∃ m < 2 ^ p, ∀ i : Fin p, Nat.testBit m i.val = P i
  | 0, _ => ⟨0, Nat.one_pos, fun i ↦ Fin.elim0 i⟩
  | p + 1, P => by
      obtain ⟨m, hm, hbits⟩ := exists_nat_lt_two_pow_testBit p (fun i ↦ P i.succ)
      let b : ℕ := if P 0 then 1 else 0
      refine ⟨2 * m + b, ?_, fun i ↦ ?_⟩
      · have hb : b ≤ 1 := by dsimp [b]; split_ifs <;> omega
        rw [pow_succ']
        omega
      · refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp only [Fin.val_zero, Nat.testBit_zero]
          have hmod : (2 * m + b) % 2 = if P 0 then 1 else 0 := by
            dsimp [b]; split_ifs <;> omega
          rw [hmod]
          by_cases hP : P 0 <;> simp [hP]
        · simp only [Fin.val_succ]
          have hdiv : (2 * m + b) / 2 = m := by
            dsimp [b]; split_ifs <;> omega
          rw [Nat.testBit_succ, hdiv, hbits k]

private lemma hyperboxGen_sum_apply {p : ℕ} (h : Fin (p + p) → ℝ)
    (t : Finset (Fin p)) (k : Fin p) :
    (∑ i ∈ t, hyperboxGen h i) k =
      if k ∈ t then h ⟨k.val, by omega⟩ - hyperboxLower h k else 0 := by
  rw [Finset.sum_apply]
  simp only [hyperboxGen, Pi.single_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik.symm]
    · intro hnot
      exact False.elim (hnot hk)
  · rw [Finset.sum_eq_zero]
    intro i hi
    have hki : k ≠ i := fun heq ↦ hk (heq ▸ hi)
    simp [hki]

private lemma image_subsetSums_hyperboxGen_eq_range {p : ℕ} (h : Fin (p + p) → ℝ) :
    (fun x ↦ hyperboxLower h + x) '' Convex.subsetSums Finset.univ (hyperboxGen h) =
      Set.range (hyperboxVertices p h) := by
  ext θ
  simp only [Set.mem_image, Convex.mem_subsetSums_iff, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨t, -, rfl⟩, rfl⟩
    obtain ⟨m, hm, hbits⟩ := exists_nat_lt_two_pow_testBit p (fun k ↦ !decide (k ∈ t))
    refine ⟨⟨m, hm⟩, ?_⟩
    ext k
    simp only [Pi.add_apply, hyperboxGen_sum_apply, hyperboxVertices_apply, hbits k]
    by_cases hk : k ∈ t
    · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hyperboxLower]
      ring
    · simp only [hk, decide_false, Bool.not_false, ↓reduceIte, add_zero, hyperboxLower]
  · rintro ⟨j, rfl⟩
    let t : Finset (Fin p) := Finset.univ.filter fun k ↦ !Nat.testBit j.val k.val
    refine ⟨∑ i ∈ t, hyperboxGen h i, ⟨t, Finset.subset_univ t, rfl⟩, ?_⟩
    ext k
    simp only [Pi.add_apply, hyperboxGen_sum_apply, hyperboxVertices_apply, t,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases hbit : Nat.testBit j.val k.val
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, hyperboxLower]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero, hyperboxLower]

/-- When every coordinate interval $[-h_{p+i}, h_i]$ is nonempty, the hyperbox halfspace polyhedron
equals the translate of the axis-aligned zonotope `Convex.zonotope Finset.univ (hyperboxGen h)` by
the lower corner $-h_{p+\cdot}$. -/
theorem hyperboxMatrix_halfspacePolyhedron_eq_vadd_zonotope {p : ℕ} {h : Fin (p + p) → ℝ}
    (hh : ∀ i : Fin p, -h ⟨p + i.val, by omega⟩ ≤ h ⟨i.val, by omega⟩) :
    (hyperboxMatrix p).halfspacePolyhedron h =
      (fun x ↦ (fun i : Fin p ↦ -h ⟨p + i.val, by omega⟩) + x) ''
        Convex.zonotope Finset.univ (fun i : Fin p ↦
          Pi.single i (h ⟨i.val, by omega⟩ - (-h ⟨p + i.val, by omega⟩))) := by
  change (hyperboxMatrix p).halfspacePolyhedron h =
    (fun x ↦ hyperboxLower h + x) '' Convex.zonotope Finset.univ (hyperboxGen h)
  ext θ
  rw [mem_hyperboxMatrix_halfspacePolyhedron_iff, Set.mem_image]
  constructor
  · intro hθ
    refine ⟨θ - hyperboxLower h, ?_, add_sub_cancel _ _⟩
    rw [Convex.mem_zonotope_iff]
    let c : Fin p → ℝ := fun i ↦
      if h ⟨i.val, by omega⟩ = hyperboxLower h i then 0
      else (θ i - hyperboxLower h i) / (h ⟨i.val, by omega⟩ - hyperboxLower h i)
    refine ⟨c, fun i _ ↦ ?_, ?_⟩
    · dsimp [c]
      split_ifs with heq
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < h ⟨i.val, by omega⟩ - hyperboxLower h i :=
          lt_of_le_of_ne (sub_nonneg.mpr (hh i)) (fun h0 ↦ heq (by linarith))
        have hlo : hyperboxLower h i ≤ θ i := (hθ i).1
        have hhi : θ i ≤ h ⟨i.val, by omega⟩ := (hθ i).2
        exact ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right hhi _)⟩
    · ext k
      rw [Finset.sum_apply]
      have hterm :
          (∑ i : Fin p, (c i • hyperboxGen h i) k) =
            c k * (h ⟨k.val, by omega⟩ - hyperboxLower h k) := by
        rw [Finset.sum_eq_single k]
        · simp [hyperboxGen]
        · intro i _ hik
          simp [hyperboxGen, hik.symm]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      rw [hterm]
      dsimp [c]
      split_ifs with heq
      · have hlo : hyperboxLower h k ≤ θ k := (hθ k).1
        have hhi : θ k ≤ h ⟨k.val, by omega⟩ := (hθ k).2
        simp [heq]
        linarith
      · have hne : h ⟨k.val, by omega⟩ - hyperboxLower h k ≠ 0 :=
          sub_ne_zero.mpr heq
        rw [div_mul_cancel₀ _ hne]
  · rintro ⟨x, hx, rfl⟩ i
    obtain ⟨c, hc, rfl⟩ := Convex.mem_zonotope_iff.mp hx
    have hsum :
        (∑ j : Fin p, (c j • hyperboxGen h j) i) =
          c i * (h ⟨i.val, by omega⟩ - hyperboxLower h i) := by
      rw [Finset.sum_eq_single i]
      · simp [hyperboxGen]
      · intro j _ hji
        simp [hyperboxGen, hji.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hci := hc i (Finset.mem_univ i)
    have hdiff : 0 ≤ h ⟨i.val, by omega⟩ - hyperboxLower h i := sub_nonneg.mpr (hh i)
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [hsum]
    change hyperboxLower h i ≤ hyperboxLower h i + c i * (h ⟨i.val, by omega⟩ - hyperboxLower h i) ∧
      hyperboxLower h i + c i * (h ⟨i.val, by omega⟩ - hyperboxLower h i) ≤
        h ⟨i.val, by omega⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg hci.1 hdiff), by
      have hmul := mul_le_mul_of_nonneg_right hci.2 hdiff
      linarith⟩

/-- When every interval $[-h_{p+i}, h_i]$ is nonempty, the hyperbox halfspace polyhedron equals
the convex hull of its $2^p$ vertices. -/
theorem hyperboxMatrix_halfspacePolyhedron_eq_convexHull {p : ℕ} {h : Fin (p + p) → ℝ}
    (hh : ∀ i : Fin p, -h ⟨p + i.val, by omega⟩ ≤ h ⟨i.val, by omega⟩) :
    (hyperboxMatrix p).halfspacePolyhedron h = convexHull ℝ (Set.range (hyperboxVertices p h)) := by
  rw [hyperboxMatrix_halfspacePolyhedron_eq_vadd_zonotope hh]
  change (fun x ↦ hyperboxLower h + x) '' Convex.zonotope Finset.univ (hyperboxGen h) =
    convexHull ℝ (Set.range (hyperboxVertices p h))
  rw [Convex.zonotope_eq_convexHull_subsetSums, ← image_subsetSums_hyperboxGen_eq_range]
  open scoped Pointwise in
  have himg (s : Set (Fin p → ℝ)) :
      (fun x : Fin p → ℝ ↦ hyperboxLower h + x) '' s = hyperboxLower h +ᵥ s := rfl
  open scoped Pointwise in
  rw [himg, himg, convexHull_vadd]

/-- Every coordinate hyperbox halfspace polyhedron is a convex polytope in `Fin p → ℝ`. -/
theorem isPolytope_hyperboxMatrix_halfspacePolyhedron (p : ℕ) (h : Fin (p + p) → ℝ) :
    Convex.IsPolytope ((hyperboxMatrix p).halfspacePolyhedron h) := by
  classical
  by_cases hh : ∀ i : Fin p, -h ⟨p + i.val, by omega⟩ ≤ h ⟨i.val, by omega⟩
  · refine ⟨Finset.univ.image (hyperboxVertices p h), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
      ← hyperboxMatrix_halfspacePolyhedron_eq_convexHull hh]
  · have hempty : (hyperboxMatrix p).halfspacePolyhedron h = ∅ := by
      ext θ
      simp only [mem_hyperboxMatrix_halfspacePolyhedron_iff, Set.mem_empty_iff_false, iff_false]
      intro hθ
      exact hh fun i ↦ le_trans (hθ i).1 (hθ i).2
    rw [hempty]
    exact Convex.isPolytope_empty

/-- A coordinate hyperbox halfspace polyhedron is nonempty if and only if every coordinate
interval $[-h_{p+i}, h_i]$ is nonempty. -/
theorem hyperboxMatrix_halfspacePolyhedron_nonempty_iff {p : ℕ} {h : Fin (p + p) → ℝ} :
    ((hyperboxMatrix p).halfspacePolyhedron h).Nonempty ↔
      ∀ i : Fin p, -h ⟨p + i.val, by omega⟩ ≤ h ⟨i.val, by omega⟩ := by
  refine ⟨fun ⟨θ, hθ⟩ i ↦ ?_, fun hh ↦ ?_⟩
  · have hi := (mem_hyperboxMatrix_halfspacePolyhedron_iff.mp hθ) i
    exact le_trans hi.1 hi.2
  · exact ⟨hyperboxVertices p h ⟨0, Nat.two_pow_pos p⟩,
      hyperboxVertices_mem_halfspacePolyhedron hh ⟨0, Nat.two_pow_pos p⟩⟩

/-- Monotonicity of vertex containment across nested coordinate hyperboxes: if $h_1 \le h_2$ and the
inner hyperbox defined by $h_1$ is nonempty, then every vertex of the inner hyperbox lies in the
convex hull of the vertices of the outer hyperbox. -/
theorem hyperboxVertices_mem_convexHull_of_le {p : ℕ} {h₁ h₂ : Fin (p + p) → ℝ}
    (hle : h₁ ≤ h₂)
    (hh₁ : ∀ i : Fin p, -h₁ ⟨p + i.val, by omega⟩ ≤ h₁ ⟨i.val, by omega⟩)
    (j : Fin (2 ^ p)) :
    hyperboxVertices p h₁ j ∈ convexHull ℝ (Set.range (hyperboxVertices p h₂)) := by
  have hh₂ : ∀ i : Fin p, -h₂ ⟨p + i.val, by omega⟩ ≤ h₂ ⟨i.val, by omega⟩ := fun i ↦ by
    have hbot := hle ⟨p + i.val, by omega⟩
    have htop := hle ⟨i.val, by omega⟩
    linarith [hh₁ i]
  rw [← hyperboxMatrix_halfspacePolyhedron_eq_convexHull hh₂]
  exact halfspacePolyhedron_mono hle (hyperboxVertices_mem_halfspacePolyhedron hh₁ j)

/-- Every coordinate hyperbox halfspace polyhedron is metrically bounded. -/
theorem isBounded_hyperboxMatrix_halfspacePolyhedron (p : ℕ) (h : Fin (p + p) → ℝ) :
    Bornology.IsBounded ((hyperboxMatrix p).halfspacePolyhedron h) :=
  (isPolytope_hyperboxMatrix_halfspacePolyhedron p h).isBounded

/-- Every coordinate hyperbox halfspace polyhedron is compact. -/
theorem isCompact_hyperboxMatrix_halfspacePolyhedron (p : ℕ) (h : Fin (p + p) → ℝ) :
    IsCompact ((hyperboxMatrix p).halfspacePolyhedron h) :=
  (isPolytope_hyperboxMatrix_halfspacePolyhedron p h).isCompact

/-- A symmetric coordinate hyperbox with right-hand side $c \mathbf{1}$ ($c \ge 0$) equals the
$\ell_\infty$-norm ball $\{\theta \in \mathbb{R}^p \mid \|\theta\|_\infty \le c\}$. -/
theorem hyperboxMatrix_halfspacePolyhedron_smul_onesVec {p : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (hyperboxMatrix p).halfspacePolyhedron (c • onesVec (p + p)) =
      {θ : Fin p → ℝ | vecInfNorm θ ≤ c} := by
  ext θ
  rw [mem_hyperboxMatrix_halfspacePolyhedron_iff, Set.mem_ofPred_eq, vecInfNorm_le_iff hc]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, abs_le]

/-- Two-dimensional specialization of `hyperboxMatrix_halfspacePolyhedron_smul_onesVec` for
symmetric $\ell_\infty$-norm boxes in $\mathbb{R}^2$. -/
theorem hyperboxMatrix_two_halfspacePolyhedron_smul_onesVec {c : ℝ} (hc : 0 ≤ c) :
    (hyperboxMatrix 2).halfspacePolyhedron (c • onesVec 4) =
      {θ : Fin 2 → ℝ | vecInfNorm θ ≤ c} :=
  hyperboxMatrix_halfspacePolyhedron_smul_onesVec hc

/-- Two-dimensional symmetric $\ell_\infty$-norm box expressed as the convex hull of its four
corner vertices. -/
theorem hyperboxMatrix_two_smul_onesVec_eq_convexHull {c : ℝ} (hc : 0 ≤ c) :
    (hyperboxMatrix 2).halfspacePolyhedron (c • onesVec 4) =
      convexHull ℝ (Set.range (hyperboxVertices 2 (c • onesVec 4))) := by
  refine hyperboxMatrix_halfspacePolyhedron_eq_convexHull fun i ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  linarith

end Papers.arxiv_2211_16300
