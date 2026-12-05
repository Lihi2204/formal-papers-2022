module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Papers.arxiv_2207_12685.FlexibleResources

/-!
# Linearized Multiphase Distribution Network and Compact Polyhedral Aggregation

This module formalizes Section II-B ("Network Model", lines 525–560) of Bai Cui, Ahmed Zamzam, and
Andrey Bernstein, *"Enabling Grid-Aware Market Participation of Aggregate Flexible Resources"*
(`arXiv:2207.12685v1`), proved under standard Lean axioms:

1. **Linearized multiphase nodal balance, voltage magnitudes, and substation power**: nodal active
   and reactive power balance `nodalActiveInjection` and `nodalReactiveInjection`, constant
   power-factor substitution `nodalReactiveInjection_of_powerFactor`, linearized voltage magnitude
   mapping `linearVoltageMag` and bounds `IsVoltageMagBounded`, substation net active power
   injection `substationNetInjection`, compact polyhedral DER feasibility `IsCompactDERFeasible`
   ($\mathbf{W}\mathbf{p} \le \mathbf{u}$, bridged to `Matrix.matrixPolyhedron`), compact
   substation aggregation `aggregateSubstationPower` ($\mathbf{p}_0 = \mathbf{D}\mathbf{p} +
   \mathbf{b}$), and feasible aggregate power set `feasibleAggregateSet` ($\mathcal{F}$, bridged to
   `Matrix.affineMatrixPolyhedron`).
2. **Exact polyhedral compilation of device, dynamic, and network constraints**: two-sided affine
   box compilation (`compileBoxMatrix`, `compileBoxRHS`, `isCompactDERFeasible_compileBox_iff`),
   row stacking (`stackConstraintMatrix`, `stackConstraintRHS`,
   `isCompactDERFeasible_stackConstraint_iff`), battery state-of-charge compilation
   `isCompactDERFeasible_batterySoC_iff`, HVAC thermal comfort compilation
   `isCompactDERFeasible_hvacTemp_iff`, linearized voltage compilation
   `linearVoltageMag_compiled_eq`, substation aggregation compilation
   `substationNetInjection_compiled_eq`, and unified joint device-and-voltage compilation
   `isJointDERAndVoltageFeasible_iff_isCompactDERFeasible`.

## Main declarations

- `Papers.arxiv_2207_12685.nodalActiveInjection`,
  `Papers.arxiv_2207_12685.nodalReactiveInjection`,
  `Papers.arxiv_2207_12685.nodalReactiveInjection_of_powerFactor`
- `Papers.arxiv_2207_12685.linearVoltageMag`, `Papers.arxiv_2207_12685.IsVoltageMagBounded`,
  `Papers.arxiv_2207_12685.substationNetInjection`
- `Papers.arxiv_2207_12685.IsCompactDERFeasible`,
  `Papers.arxiv_2207_12685.aggregateSubstationPower`,
  `Papers.arxiv_2207_12685.feasibleAggregateSet`
- `Papers.arxiv_2207_12685.compileBoxMatrix`, `Papers.arxiv_2207_12685.compileBoxRHS`,
  `Papers.arxiv_2207_12685.isCompactDERFeasible_compileBox_iff`,
  `Papers.arxiv_2207_12685.stackConstraintMatrix`, `Papers.arxiv_2207_12685.stackConstraintRHS`,
  `Papers.arxiv_2207_12685.isCompactDERFeasible_stackConstraint_iff`
- `Papers.arxiv_2207_12685.batterySoCMatrix`,
  `Papers.arxiv_2207_12685.isCompactDERFeasible_batterySoC_iff`,
  `Papers.arxiv_2207_12685.hvacTempMatrix`,
  `Papers.arxiv_2207_12685.isCompactDERFeasible_hvacTemp_iff`,
  `Papers.arxiv_2207_12685.linearVoltageMag_compiled_eq`,
  `Papers.arxiv_2207_12685.substationNetInjection_compiled_eq`,
  `Papers.arxiv_2207_12685.isJointDERAndVoltageFeasible_iff_isCompactDERFeasible`

## Source correspondence

`irep2022_market.tex`, Section II-B (,
lines 525–560):

- Nodal power balance (, Equations (10)–(11), lines 528–531):
  `nodalActiveInjection`, `nodalReactiveInjection`, `nodalReactiveInjection_of_powerFactor`.
- Linearized voltage magnitude model and voltage bounds (,
  , Equations (12)–(13), lines 535–541): `linearVoltageMag`,
  `IsVoltageMagBounded`.
- Substation net active power injection (Equation (14), lines 543–545): `substationNetInjection`.
- Compact polyhedral DER constraints and substation aggregation (,
  , Equations (15)–(16), lines 548–558, and feasible set $\mathcal{F}$ on
  line 578): `IsCompactDERFeasible`, `aggregateSubstationPower`, `feasibleAggregateSet`,
  `isCompactDERFeasible_compileBox_iff`, `isCompactDERFeasible_batterySoC_iff`,
  `isCompactDERFeasible_hvacTemp_iff`, `linearVoltageMag_compiled_eq`,
  `substationNetInjection_compiled_eq`, `isJointDERAndVoltageFeasible_iff_isCompactDERFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix BigOperators

/-! ### 1. Network model and compact polyhedral aggregation -/

/-- Nodal active power injection
$p_{k,\phi}(t) = p^{(B)}_{k,\phi}(t) - p^{(R)}_{k,\phi}(t) - p^{(h)}_{k,\phi}(t)
- p^{(L)}_{k,\phi}(t)$ combining battery, PV, HVAC, and passive load injections. -/
def nodalActiveInjection (pB pR pH pL : ℝ) : ℝ :=
  pB - pR - pH - pL

/-- Definitional equality for `nodalActiveInjection`. -/
@[simp, grind =]
lemma nodalActiveInjection_apply (pB pR pH pL : ℝ) :
    nodalActiveInjection pB pR pH pL = pB - pR - pH - pL := by rfl

/-- Nodal reactive power injection
$q_{k,\phi}(t) = q^{(B)}_{k,\phi}(t) - q^{(R)}_{k,\phi}(t) - q^{(h)}_{k,\phi}(t)
- q^{(L)}_{k,\phi}(t)$. -/
def nodalReactiveInjection (qB qR qH qL : ℝ) : ℝ :=
  qB - qR - qH - qL

/-- Definitional equality for `nodalReactiveInjection`. -/
@[simp, grind =]
lemma nodalReactiveInjection_apply (qB qR qH qL : ℝ) :
    nodalReactiveInjection qB qR qH qL = qB - qR - qH - qL := by rfl

/-- Vectorized nodal active power injection across phase-bus-time indices `ι`. -/
def nodalActiveInjectionVec {ι : Type*} (pB pR pH pL : ι → ℝ) : ι → ℝ :=
  fun i ↦ nodalActiveInjection (pB i) (pR i) (pH i) (pL i)

/-- Pointwise evaluation of `nodalActiveInjectionVec`. -/
@[simp, grind =]
lemma nodalActiveInjectionVec_apply {ι : Type*} (pB pR pH pL : ι → ℝ) (i : ι) :
    nodalActiveInjectionVec pB pR pH pL i = pB i - pR i - pH i - pL i := by rfl

/-- Vectorized nodal reactive power injection across phase-bus-time indices `ι`. -/
def nodalReactiveInjectionVec {ι : Type*} (qB qR qH qL : ι → ℝ) : ι → ℝ :=
  fun i ↦ nodalReactiveInjection (qB i) (qR i) (qH i) (qL i)

/-- Pointwise evaluation of `nodalReactiveInjectionVec`. -/
@[simp, grind =]
lemma nodalReactiveInjectionVec_apply {ι : Type*} (qB qR qH qL : ι → ℝ) (i : ι) :
    nodalReactiveInjectionVec qB qR qH qL i = qB i - qR i - qH i - qL i := by rfl

/-- Substituting the constant power-factor laws $q^{(B)} = \psi^{(B)} p^{(B)}$,
$q^{(R)} = \psi^{(R)} p^{(R)}$, and $q^{(h)} = \psi^{(h)} p^{(h)}$ expresses nodal reactive power
injection directly as an affine function of the DER active power injections. -/
theorem nodalReactiveInjection_of_powerFactor {pB pR pH qB qR qH qL psiB psiR psiH : ℝ}
    (hqB : qB = psiB * pB) (hqR : qR = psiR * pR) (hqH : qH = psiH * pH) :
    nodalReactiveInjection qB qR qH qL = psiB * pB - psiR * pR - psiH * pH - qL := by
  simp [nodalReactiveInjection, hqB, hqR, hqH]

/-- Linearized multiphase voltage magnitude model
$$\mathbf{v} = \mathbf{M}^{(p)}_\Delta \mathbf{p}_\Delta +
  \mathbf{M}^{(q)}_\Delta \mathbf{q}_\Delta +
  \mathbf{M}^{(p)}_Y \mathbf{p}_Y +
  \mathbf{M}^{(q)}_Y \mathbf{q}_Y + \tilde{\mathbf{v}}$$
mapping delta and wye active and reactive power injections to the network-wide voltage magnitude
profile. -/
def linearVoltageMag {V_idx D_idx Y_idx : Type*} [Fintype D_idx] [Fintype Y_idx]
    (M_dp M_dq : Matrix V_idx D_idx ℝ) (M_yp M_yq : Matrix V_idx Y_idx ℝ)
    (vTilde : V_idx → ℝ) (pDelta qDelta : D_idx → ℝ) (pY qY : Y_idx → ℝ) : V_idx → ℝ :=
  M_dp *ᵥ pDelta + M_dq *ᵥ qDelta + M_yp *ᵥ pY + M_yq *ᵥ qY + vTilde

/-- Definitional equality for `linearVoltageMag`. -/
lemma linearVoltageMag_def {V_idx D_idx Y_idx : Type*} [Fintype D_idx] [Fintype Y_idx]
    (M_dp M_dq : Matrix V_idx D_idx ℝ) (M_yp M_yq : Matrix V_idx Y_idx ℝ)
    (vTilde : V_idx → ℝ) (pDelta qDelta : D_idx → ℝ) (pY qY : Y_idx → ℝ) :
    linearVoltageMag M_dp M_dq M_yp M_yq vTilde pDelta qDelta pY qY =
      M_dp *ᵥ pDelta + M_dq *ᵥ qDelta + M_yp *ᵥ pY + M_yq *ᵥ qY + vTilde := by rfl

/-- Componentwise evaluation of `linearVoltageMag`. -/
@[simp, grind =]
lemma linearVoltageMag_apply {V_idx D_idx Y_idx : Type*} [Fintype D_idx] [Fintype Y_idx]
    (M_dp M_dq : Matrix V_idx D_idx ℝ) (M_yp M_yq : Matrix V_idx Y_idx ℝ)
    (vTilde : V_idx → ℝ) (pDelta qDelta : D_idx → ℝ) (pY qY : Y_idx → ℝ) (i : V_idx) :
    linearVoltageMag M_dp M_dq M_yp M_yq vTilde pDelta qDelta pY qY i =
      (M_dp *ᵥ pDelta) i + (M_dq *ᵥ qDelta) i + (M_yp *ᵥ pY) i + (M_yq *ᵥ qY) i + vTilde i := by
  rfl

/-- Network-wide voltage magnitude limits
$\underline{\mathbf{v}} \le \mathbf{v} \le \bar{\mathbf{v}}$. -/
def IsVoltageMagBounded {V_idx : Type*} (vMin vMax v : V_idx → ℝ) : Prop :=
  vMin ≤ v ∧ v ≤ vMax

/-- Characterization of `IsVoltageMagBounded`. -/
@[simp, grind =]
lemma isVoltageMagBounded_iff {V_idx : Type*} {vMin vMax v : V_idx → ℝ} :
    IsVoltageMagBounded vMin vMax v ↔ vMin ≤ v ∧ v ≤ vMax := by rfl

/-- Coordinatewise characterization of `IsVoltageMagBounded`. -/
lemma isVoltageMagBounded_iff_forall {V_idx : Type*} {vMin vMax v : V_idx → ℝ} :
    IsVoltageMagBounded vMin vMax v ↔ ∀ i, vMin i ≤ v i ∧ v i ≤ vMax i := by
  simp [IsVoltageMagBounded, Pi.le_def, forall_and]

/-- Linearized net active power injection at the substation bus (node $0$):
$$\mathbf{p}_0 = \mathbf{G}^{(p)}_\Delta \mathbf{p}_\Delta +
  \mathbf{G}^{(q)}_\Delta \mathbf{q}_\Delta +
  \mathbf{G}^{(p)}_Y \mathbf{p}_Y +
  \mathbf{G}^{(q)}_Y \mathbf{q}_Y + \mathbf{c}.$$ -/
def substationNetInjection {T_idx D_idx Y_idx : Type*} [Fintype D_idx] [Fintype Y_idx]
    (G_dp G_dq : Matrix T_idx D_idx ℝ) (G_yp G_yq : Matrix T_idx Y_idx ℝ)
    (c : T_idx → ℝ) (pDelta qDelta : D_idx → ℝ) (pY qY : Y_idx → ℝ) : T_idx → ℝ :=
  G_dp *ᵥ pDelta + G_dq *ᵥ qDelta + G_yp *ᵥ pY + G_yq *ᵥ qY + c

/-- Componentwise evaluation of `substationNetInjection`. -/
@[simp, grind =]
lemma substationNetInjection_apply {T_idx D_idx Y_idx : Type*} [Fintype D_idx] [Fintype Y_idx]
    (G_dp G_dq : Matrix T_idx D_idx ℝ) (G_yp G_yq : Matrix T_idx Y_idx ℝ)
    (c : T_idx → ℝ) (pDelta qDelta : D_idx → ℝ) (pY qY : Y_idx → ℝ) (t : T_idx) :
    substationNetInjection G_dp G_dq G_yp G_yq c pDelta qDelta pY qY t =
      (G_dp *ᵥ pDelta) t + (G_dq *ᵥ qDelta) t + (G_yp *ᵥ pY) t + (G_yq *ᵥ qY) t + c t := by
  rfl

/-- Compact polyhedral DER and network operational feasibility
$\mathbf{W}\mathbf{p} \le \mathbf{u}$. -/
def IsCompactDERFeasible {m n : Type*} [Fintype n]
    (W : Matrix m n ℝ) (u : m → ℝ) (p : n → ℝ) : Prop :=
  W *ᵥ p ≤ u

/-- Characterization of `IsCompactDERFeasible`. -/
@[simp, grind =]
lemma isCompactDERFeasible_iff {m n : Type*} [Fintype n]
    {W : Matrix m n ℝ} {u : m → ℝ} {p : n → ℝ} :
    IsCompactDERFeasible W u p ↔ W *ᵥ p ≤ u := by rfl

/-- `IsCompactDERFeasible W u p` coincides with membership in `Matrix.matrixPolyhedron W u`. -/
lemma isCompactDERFeasible_iff_mem_matrixPolyhedron {m n : Type*} [Fintype n]
    {W : Matrix m n ℝ} {u : m → ℝ} {p : n → ℝ} :
    IsCompactDERFeasible W u p ↔ p ∈ Matrix.matrixPolyhedron W u := by
  simp [Matrix.mem_matrixPolyhedron_iff]

/-- The feasible DER dispatch set `{p | IsCompactDERFeasible W u p}` equals
`Matrix.matrixPolyhedron W u`. -/
@[grind =]
lemma setOf_isCompactDERFeasible_eq_matrixPolyhedron {m n : Type*} [Fintype n]
    (W : Matrix m n ℝ) (u : m → ℝ) :
    {p | IsCompactDERFeasible W u p} = Matrix.matrixPolyhedron W u := by
  ext p; exact isCompactDERFeasible_iff_mem_matrixPolyhedron

/-- The compact polyhedral DER feasible set `{p | IsCompactDERFeasible W u p}` is convex. -/
theorem convex_setOf_isCompactDERFeasible {m n : Type*} [Fintype n]
    (W : Matrix m n ℝ) (u : m → ℝ) :
    Convex ℝ {p | IsCompactDERFeasible W u p} := by
  rw [setOf_isCompactDERFeasible_eq_matrixPolyhedron]
  exact Matrix.convex_matrixPolyhedron W u

/-- The compact polyhedral DER feasible set `{p | IsCompactDERFeasible W u p}` is closed. -/
theorem isClosed_setOf_isCompactDERFeasible {m n : Type*} [Fintype n]
    (W : Matrix m n ℝ) (u : m → ℝ) :
    IsClosed {p | IsCompactDERFeasible W u p} := by
  rw [setOf_isCompactDERFeasible_eq_matrixPolyhedron]
  exact Matrix.isClosed_matrixPolyhedron W u

/-- Compact affine aggregation mapping $\mathbf{p}_0 = \mathbf{D}\mathbf{p} + \mathbf{b}$ from
individual DER operational profiles $\mathbf{p}$ to the net substation power injection profile
$\mathbf{p}_0$. -/
def aggregateSubstationPower {T_idx n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (p : n → ℝ) : T_idx → ℝ :=
  D *ᵥ p + b

/-- Definitional equality for `aggregateSubstationPower`. -/
lemma aggregateSubstationPower_def {T_idx n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (p : n → ℝ) :
    aggregateSubstationPower D b p = D *ᵥ p + b := by rfl

/-- Componentwise evaluation of `aggregateSubstationPower`. -/
@[simp, grind =]
lemma aggregateSubstationPower_apply {T_idx n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (p : n → ℝ) (t : T_idx) :
    aggregateSubstationPower D b p t = (D *ᵥ p) t + b t := by rfl

/-- The set $\mathcal{F} = \{\mathbf{p}^0 \mid \exists \mathbf{p},\; \mathbf{p}^0 =
\mathbf{D}\mathbf{p} + \mathbf{b} \land \mathbf{W}\mathbf{p} \le \mathbf{u}\}$ of all network- and
device-feasible aggregate substation power profiles. -/
def feasibleAggregateSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Set (T_idx → ℝ) :=
  {p0 | ∃ p, p0 = aggregateSubstationPower D b p ∧ IsCompactDERFeasible W u p}

/-- Membership characterization for `feasibleAggregateSet`. -/
@[simp, grind =]
lemma mem_feasibleAggregateSet_iff {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {p0 : T_idx → ℝ} :
    p0 ∈ feasibleAggregateSet D b W u ↔
      ∃ p, p0 = aggregateSubstationPower D b p ∧ IsCompactDERFeasible W u p := by rfl

/-- `feasibleAggregateSet D b W u` coincides with `Matrix.affineMatrixPolyhedron W u D b`. -/
theorem feasibleAggregateSet_eq_affineMatrixPolyhedron {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    feasibleAggregateSet D b W u = Matrix.affineMatrixPolyhedron W u D b := by
  ext p0
  simp only [mem_feasibleAggregateSet_iff, Matrix.mem_affineMatrixPolyhedron_iff,
    Matrix.mem_matrixPolyhedron_iff, aggregateSubstationPower, IsCompactDERFeasible]
  exact ⟨fun ⟨p, hp0, hp⟩ ↦ ⟨p, hp, hp0.symm⟩, fun ⟨p, hp, hp0⟩ ↦ ⟨p, hp0.symm, hp⟩⟩

/-- The feasible aggregate substation power set $\mathcal{F}$ is convex. -/
theorem convex_feasibleAggregateSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Convex ℝ (feasibleAggregateSet D b W u) := by
  rw [feasibleAggregateSet_eq_affineMatrixPolyhedron]
  exact Matrix.convex_affineMatrixPolyhedron W u D b

/-- The feasible aggregate substation power set $\mathcal{F}$ is nonempty if and only if the
underlying DER polyhedron $\mathbf{W}\mathbf{p} \le \mathbf{u}$ is nonempty. -/
@[simp, grind =]
lemma feasibleAggregateSet_nonempty_iff {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    (feasibleAggregateSet D b W u).Nonempty ↔ ∃ p, IsCompactDERFeasible W u p := by
  rw [feasibleAggregateSet_eq_affineMatrixPolyhedron, Matrix.affineMatrixPolyhedron_nonempty_iff]
  simp [Set.Nonempty]

/-! ### 2. Exact compilation from device and network equations to compact polyhedral form -/

/-- Stacked row matrix $\begin{bmatrix} A \\ -A \end{bmatrix}$ compiling a two-sided affine box
constraint $l \le A \mathbf{p} + d \le r$ into one-sided form
$\mathbf{W}\mathbf{p} \le \mathbf{u}$. -/
def compileBoxMatrix {k n : Type*} (A : Matrix k n ℝ) : Matrix (k ⊕ k) n ℝ :=
  Matrix.of (Sum.elim A (-A))

/-- Stacked right-hand side vector $\begin{bmatrix} r - d \\ d - l \end{bmatrix}$ compiling a
two-sided affine box constraint $l \le A \mathbf{p} + d \le r$ into one-sided form
$\mathbf{W}\mathbf{p} \le \mathbf{u}$. -/
def compileBoxRHS {k : Type*} (l r d : k → ℝ) : k ⊕ k → ℝ :=
  Sum.elim (r - d) (d - l)

/-- Exact compilation of any two-sided affine inequality system $l \le A \mathbf{p} + d \le r$
into `IsCompactDERFeasible`. -/
theorem isCompactDERFeasible_compileBox_iff {k n : Type*} [Fintype n]
    (A : Matrix k n ℝ) (l r d : k → ℝ) (p : n → ℝ) :
    IsCompactDERFeasible (compileBoxMatrix A) (compileBoxRHS l r d) p ↔
      (l ≤ A *ᵥ p + d ∧ A *ᵥ p + d ≤ r) := by
  simp only [IsCompactDERFeasible, compileBoxMatrix, compileBoxRHS, Pi.le_def, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply]
  have hneg : ∀ i : k, (Matrix.of (Sum.elim A (-A)) *ᵥ p) (Sum.inr i) = -((A *ᵥ p) i) := by
    intro i
    change ((-A) *ᵥ p) i = -((A *ᵥ p) i)
    rw [Matrix.neg_mulVec, Pi.neg_apply]
  have hpos : ∀ i : k, (Matrix.of (Sum.elim A (-A)) *ᵥ p) (Sum.inl i) = (A *ᵥ p) i :=
    fun _ ↦ rfl
  simp only [hpos, hneg]
  exact ⟨fun ⟨hup, hlow⟩ ↦ ⟨fun i ↦ by linarith [hlow i], fun i ↦ by linarith [hup i]⟩,
    fun ⟨hlow, hup⟩ ↦ ⟨fun i ↦ by linarith [hup i], fun i ↦ by linarith [hlow i]⟩⟩

/-- Row-stacking of two constraint matrices `W₁ : Matrix m₁ n ℝ` and `W₂ : Matrix m₂ n ℝ` into a
single polyhedral constraint matrix on `m₁ ⊕ m₂`. -/
def stackConstraintMatrix {m₁ m₂ n : Type*} (W₁ : Matrix m₁ n ℝ) (W₂ : Matrix m₂ n ℝ) :
    Matrix (m₁ ⊕ m₂) n ℝ :=
  Matrix.of (Sum.elim W₁ W₂)

/-- Row-stacking of two right-hand side vectors `u₁ : m₁ → ℝ` and `u₂ : m₂ → ℝ`. -/
def stackConstraintRHS {m₁ m₂ : Type*} (u₁ : m₁ → ℝ) (u₂ : m₂ → ℝ) : m₁ ⊕ m₂ → ℝ :=
  Sum.elim u₁ u₂

/-- Stacking two polyhedral constraint systems via `stackConstraintMatrix` and
`stackConstraintRHS` is equivalent to the conjunction of the individual systems. -/
@[grind =]
theorem isCompactDERFeasible_stackConstraint_iff {m₁ m₂ n : Type*} [Fintype n]
    (W₁ : Matrix m₁ n ℝ) (u₁ : m₁ → ℝ) (W₂ : Matrix m₂ n ℝ) (u₂ : m₂ → ℝ) (p : n → ℝ) :
    IsCompactDERFeasible (stackConstraintMatrix W₁ W₂) (stackConstraintRHS u₁ u₂) p ↔
      IsCompactDERFeasible W₁ u₁ p ∧ IsCompactDERFeasible W₂ u₂ p := by
  simp only [IsCompactDERFeasible, stackConstraintMatrix, stackConstraintRHS, Pi.le_def,
    Sum.forall]
  rfl

/-- A two-sided box constraint `compileBoxMatrix (1 : Matrix n n ℝ)` has trivial recession cone
`{0}`. -/
theorem recession_eq_zero_compileBox_one {n : Type*} [Fintype n] [DecidableEq n]
    (r : n → ℝ) (hr : compileBoxMatrix (1 : Matrix n n ℝ) *ᵥ r ≤ 0) : r = 0 := by
  ext i
  have hup : r i ≤ 0 := by
    have h := hr (Sum.inl i)
    change ((1 : Matrix n n ℝ) *ᵥ r) i ≤ 0 at h
    rwa [Matrix.one_mulVec] at h
  have hlow : -r i ≤ 0 := by
    have h := hr (Sum.inr i)
    change ((-1 : Matrix n n ℝ) *ᵥ r) i ≤ 0 at h
    rwa [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at h
  simp only [Pi.zero_apply]; linarith

/-- If the top block `W₁` of a stacked constraint matrix `stackConstraintMatrix W₁ W₂` has
trivial recession cone `{0}`, then so does the stacked matrix. -/
theorem recession_eq_zero_of_stack_left {m₁ m₂ n : Type*} [Fintype n]
    {W₁ : Matrix m₁ n ℝ} (W₂ : Matrix m₂ n ℝ)
    (hW₁ : ∀ r : n → ℝ, W₁ *ᵥ r ≤ 0 → r = 0)
    (r : n → ℝ) (hr : stackConstraintMatrix W₁ W₂ *ᵥ r ≤ 0) : r = 0 := by
  exact hW₁ r fun i ↦ hr (Sum.inl i)

/-- Lower-triangular state-of-charge sensitivity matrix mapping finite-horizon battery active power
profiles `Function.uncurry pB : ι × Fin T → ℝ` to cumulative discounted energy discharge. -/
def batterySoCMatrix {ι : Type*} [DecidableEq ι] {T : ℕ} (bat : EnergyStorage ι) :
    Matrix (ι × Fin T) (ι × Fin T) ℝ :=
  Matrix.of fun (i, t) (j, s) ↦
    if i = j ∧ (s : ℕ) ≤ (t : ℕ) then bat.tau * (bat.kappa i) ^ ((t : ℕ) - (s : ℕ)) else 0

/-- Lower bound vector `(κ_i^(t+1) e_i(0) - E_i)` for `batterySoCMatrix`. -/
def batterySoCLower {ι : Type*} {T : ℕ} (bat : EnergyStorage ι) : ι × Fin T → ℝ :=
  fun (i, t) ↦ (bat.kappa i) ^ ((t : ℕ) + 1) * bat.eInit i - bat.eMax i

/-- Upper bound vector `(κ_i^(t+1) e_i(0) - eMin_i)` for `batterySoCMatrix`. -/
def batterySoCUpper {ι : Type*} {T : ℕ} (bat : EnergyStorage ι) : ι × Fin T → ℝ :=
  fun (i, t) ↦ (bat.kappa i) ^ ((t : ℕ) + 1) * bat.eInit i - bat.eMin i

/-- Exact polyhedral compilation of finite-horizon battery state-of-charge bounds
`IsBatterySoCBoundedFin bat pB` into `IsCompactDERFeasible`. -/
theorem isCompactDERFeasible_batterySoC_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (bat : EnergyStorage ι) (pB : ι → Fin T → ℝ) :
    IsCompactDERFeasible (compileBoxMatrix (batterySoCMatrix bat))
        (compileBoxRHS (batterySoCLower bat) (batterySoCUpper bat) 0) (Function.uncurry pB) ↔
      IsBatterySoCBoundedFin bat pB := by
  rw [isCompactDERFeasible_compileBox_iff]
  have hmul : ∀ i (t : Fin T),
      (batterySoCMatrix bat *ᵥ Function.uncurry pB) (i, t) =
        bat.tau * ∑ s ∈ Finset.range ((t : ℕ) + 1),
          (bat.kappa i) ^ ((t : ℕ) - s) * extendFinProfile pB i s := by
    intro i t
    simp only [batterySoCMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Function.uncurry_apply_pair, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt t.isLt))]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_lt : s < T := lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.succ_le_of_lt t.isLt)
        have hst : s ≤ (t : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp [hs_lt, hst, extendFinProfile_apply_lt]; ring
      · intro s hsT hst1
        have hs_lt : s < T := Finset.mem_range.mp hsT
        have hnot : ¬ s ≤ (t : ℕ) := fun hle ↦ hst1 (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [hs_lt, hnot]
    · intro j _ hji; exact Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [Pi.le_def, Prod.forall, add_zero, hmul,
    batterySoCLower, batterySoCUpper, isBatterySoCBoundedFin_iff, batterySoCFin_eq_closed_form]
  exact ⟨fun ⟨hl, hu⟩ i t ↦ ⟨by linarith [hu i t], by linarith [hl i t]⟩,
    fun hb ↦ ⟨fun i t ↦ by linarith [(hb i t).2], fun i t ↦ by linarith [(hb i t).1]⟩⟩

/-- Lower-triangular thermal sensitivity matrix mapping finite-horizon HVAC active power profiles
`Function.uncurry pH : ι × Fin T → ℝ` to indoor temperature control response. -/
def hvacTempMatrix {ι : Type*} [DecidableEq ι] {T : ℕ} (unit : HVACUnit ι T) :
    Matrix (ι × Fin T) (ι × Fin T) ℝ :=
  Matrix.of fun (i, t) (j, s) ↦
    if i = j ∧ (s : ℕ) ≤ (t : ℕ) then
      unit.tau * unit.beta i * (1 - unit.alpha i) ^ ((t : ℕ) - (s : ℕ))
    else 0

/-- Lower bound vector `(HMin_i - HAut_i(t + 1))` for `hvacTempMatrix`. -/
def hvacTempLower {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) : ι × Fin T → ℝ :=
  fun (i, t) ↦ unit.hMin i - hvacAutonomousTemp unit i ((t : ℕ) + 1)

/-- Upper bound vector `(HMax_i - HAut_i(t + 1))` for `hvacTempMatrix`. -/
def hvacTempUpper {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) : ι × Fin T → ℝ :=
  fun (i, t) ↦ unit.hMax i - hvacAutonomousTemp unit i ((t : ℕ) + 1)

/-- Exact polyhedral compilation of finite-horizon HVAC indoor temperature comfort bounds
`IsHVACTempBoundedFin unit pH` into `IsCompactDERFeasible`. -/
theorem isCompactDERFeasible_hvacTemp_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (unit : HVACUnit ι T) (pH : ι → Fin T → ℝ) :
    IsCompactDERFeasible (compileBoxMatrix (hvacTempMatrix unit))
        (compileBoxRHS (hvacTempLower unit) (hvacTempUpper unit) 0) (Function.uncurry pH) ↔
      IsHVACTempBoundedFin unit pH := by
  rw [isCompactDERFeasible_compileBox_iff]
  have hmul : ∀ i (t : Fin T),
      (hvacTempMatrix unit *ᵥ Function.uncurry pH) (i, t) =
        unit.tau * unit.beta i * ∑ s ∈ Finset.range ((t : ℕ) + 1),
          (1 - unit.alpha i) ^ ((t : ℕ) - s) * extendFinProfile pH i s := by
    intro i t
    simp only [hvacTempMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Function.uncurry_apply_pair, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt t.isLt))]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_lt : s < T := lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.succ_le_of_lt t.isLt)
        have hst : s ≤ (t : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp [hs_lt, hst, extendFinProfile_apply_lt]; ring
      · intro s hsT hst1
        have hs_lt : s < T := Finset.mem_range.mp hsT
        have hnot : ¬ s ≤ (t : ℕ) := fun hle ↦ hst1 (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [hs_lt, hnot]
    · intro j _ hji; exact Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [Pi.le_def, Prod.forall, add_zero, hmul,
    hvacTempLower, hvacTempUpper, isHVACTempBoundedFin_iff,
    hvacIndoorTempFin_eq_autonomous_add_control]
  exact ⟨fun ⟨hl, hu⟩ i t ↦ ⟨by linarith [hl i t], by linarith [hu i t]⟩,
    fun hb ↦ ⟨fun i t ↦ by linarith [(hb i t).1], fun i t ↦ by linarith [(hb i t).2]⟩⟩

/-- Compiled voltage sensitivity matrix
$\mathbf{M}^{(p)}_\Delta \mathbf{A}^{(p)}_\Delta +
 \mathbf{M}^{(q)}_\Delta \mathbf{A}^{(q)}_\Delta +
 \mathbf{M}^{(p)}_Y \mathbf{A}^{(p)}_Y +
 \mathbf{M}^{(q)}_Y \mathbf{A}^{(q)}_Y$
mapping the DER decision vector $\mathbf{p}$ directly to network voltage magnitudes after
substituting the fixed power-factor and nodal injection laws. -/
def compiledVoltageMatrix {V_idx D_idx Y_idx n : Type*} [Fintype D_idx] [Fintype Y_idx]
    (M_dp M_dq : Matrix V_idx D_idx ℝ) (M_yp M_yq : Matrix V_idx Y_idx ℝ)
    (A_dp A_dq : Matrix D_idx n ℝ) (A_yp A_yq : Matrix Y_idx n ℝ) : Matrix V_idx n ℝ :=
  M_dp * A_dp + M_dq * A_dq + M_yp * A_yp + M_yq * A_yq

/-- Compiled baseline voltage magnitude profile incorporating passive delta and wye active and
reactive load forecasts $(\mathbf{p}^{(L)}_\Delta, \mathbf{q}^{(L)}_\Delta,
\mathbf{p}^{(L)}_Y, \mathbf{q}^{(L)}_Y)$ into $\tilde{\mathbf{v}}$. -/
def compiledVoltageOffset {V_idx D_idx Y_idx : Type*} [Fintype D_idx] [Fintype Y_idx]
    (M_dp M_dq : Matrix V_idx D_idx ℝ) (M_yp M_yq : Matrix V_idx Y_idx ℝ)
    (vTilde : V_idx → ℝ) (pDeltaLoad qDeltaLoad : D_idx → ℝ) (pYLoad qYLoad : Y_idx → ℝ) :
    V_idx → ℝ :=
  vTilde - (M_dp *ᵥ pDeltaLoad + M_dq *ᵥ qDeltaLoad + M_yp *ᵥ pYLoad + M_yq *ᵥ qYLoad)

/-- Substituting affine nodal injection and constant power-factor relations
$\mathbf{p}_\Delta = \mathbf{A}^{(p)}_\Delta \mathbf{p} - \mathbf{p}^{(L)}_\Delta$,
$\mathbf{q}_\Delta = \mathbf{A}^{(q)}_\Delta \mathbf{p} - \mathbf{q}^{(L)}_\Delta$,
$\mathbf{p}_Y = \mathbf{A}^{(p)}_Y \mathbf{p} - \mathbf{p}^{(L)}_Y$, and
$\mathbf{q}_Y = \mathbf{A}^{(q)}_Y \mathbf{p} - \mathbf{q}^{(L)}_Y$ reduces `linearVoltageMag` to an
affine map of the DER profile $\mathbf{p}$. -/
theorem linearVoltageMag_compiled_eq {V_idx D_idx Y_idx n : Type*}
    [Fintype D_idx] [Fintype Y_idx] [Fintype n]
    (M_dp M_dq : Matrix V_idx D_idx ℝ) (M_yp M_yq : Matrix V_idx Y_idx ℝ)
    (vTilde : V_idx → ℝ) (A_dp A_dq : Matrix D_idx n ℝ) (A_yp A_yq : Matrix Y_idx n ℝ)
    (pDeltaLoad qDeltaLoad : D_idx → ℝ) (pYLoad qYLoad : Y_idx → ℝ) (p : n → ℝ) :
    linearVoltageMag M_dp M_dq M_yp M_yq vTilde
        (A_dp *ᵥ p - pDeltaLoad) (A_dq *ᵥ p - qDeltaLoad)
        (A_yp *ᵥ p - pYLoad) (A_yq *ᵥ p - qYLoad) =
      compiledVoltageMatrix M_dp M_dq M_yp M_yq A_dp A_dq A_yp A_yq *ᵥ p +
        compiledVoltageOffset M_dp M_dq M_yp M_yq vTilde
          pDeltaLoad qDeltaLoad pYLoad qYLoad := by
  ext i
  simp only [linearVoltageMag, compiledVoltageMatrix, compiledVoltageOffset, Matrix.mulVec_sub,
    Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
  ring

/-- Compiled substation aggregation matrix
$\mathbf{D} = \mathbf{G}^{(p)}_\Delta \mathbf{A}^{(p)}_\Delta +
 \mathbf{G}^{(q)}_\Delta \mathbf{A}^{(q)}_\Delta +
 \mathbf{G}^{(p)}_Y \mathbf{A}^{(p)}_Y +
 \mathbf{G}^{(q)}_Y \mathbf{A}^{(q)}_Y$. -/
def compiledSubstationMatrix {T_idx D_idx Y_idx n : Type*} [Fintype D_idx] [Fintype Y_idx]
    (G_dp G_dq : Matrix T_idx D_idx ℝ) (G_yp G_yq : Matrix T_idx Y_idx ℝ)
    (A_dp A_dq : Matrix D_idx n ℝ) (A_yp A_yq : Matrix Y_idx n ℝ) : Matrix T_idx n ℝ :=
  G_dp * A_dp + G_dq * A_dq + G_yp * A_yp + G_yq * A_yq

/-- Compiled substation aggregation offset vector $\mathbf{b}$ incorporating passive loads and the
substation offset $\mathbf{c}$. -/
def compiledSubstationOffset {T_idx D_idx Y_idx : Type*} [Fintype D_idx] [Fintype Y_idx]
    (G_dp G_dq : Matrix T_idx D_idx ℝ) (G_yp G_yq : Matrix T_idx Y_idx ℝ)
    (c : T_idx → ℝ) (pDeltaLoad qDeltaLoad : D_idx → ℝ) (pYLoad qYLoad : Y_idx → ℝ) :
    T_idx → ℝ :=
  c - (G_dp *ᵥ pDeltaLoad + G_dq *ᵥ qDeltaLoad + G_yp *ᵥ pYLoad + G_yq *ᵥ qYLoad)

/-- Substituting the affine nodal injection and constant power-factor laws compiles the linearized
substation net active power equation directly into the compact aggregation equation
$\mathbf{p}_0 = \mathbf{D}\mathbf{p} + \mathbf{b}$. -/
theorem substationNetInjection_compiled_eq {T_idx D_idx Y_idx n : Type*}
    [Fintype D_idx] [Fintype Y_idx] [Fintype n]
    (G_dp G_dq : Matrix T_idx D_idx ℝ) (G_yp G_yq : Matrix T_idx Y_idx ℝ)
    (c : T_idx → ℝ) (A_dp A_dq : Matrix D_idx n ℝ) (A_yp A_yq : Matrix Y_idx n ℝ)
    (pDeltaLoad qDeltaLoad : D_idx → ℝ) (pYLoad qYLoad : Y_idx → ℝ) (p : n → ℝ) :
    substationNetInjection G_dp G_dq G_yp G_yq c
        (A_dp *ᵥ p - pDeltaLoad) (A_dq *ᵥ p - qDeltaLoad)
        (A_yp *ᵥ p - pYLoad) (A_yq *ᵥ p - qYLoad) =
      aggregateSubstationPower
        (compiledSubstationMatrix G_dp G_dq G_yp G_yq A_dp A_dq A_yp A_yq)
        (compiledSubstationOffset G_dp G_dq G_yp G_yq c
          pDeltaLoad qDeltaLoad pYLoad qYLoad) p := by
  ext t
  simp only [substationNetInjection, aggregateSubstationPower, compiledSubstationMatrix,
    compiledSubstationOffset, Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.sub_apply]
  ring

/-- Unified polyhedral compilation theorem (Section II-B, Equation (15)): for any DER active-power
box bounds $l_{\mathrm{DER}} \le \mathbf{p} \le r_{\mathrm{DER}}$, inter-temporal dynamic bounds
$l_{\mathrm{dyn}} \le \mathbf{A}_{\mathrm{dyn}} \mathbf{p} \le r_{\mathrm{dyn}}$, and linearized
voltage magnitude bounds $\underline{\mathbf{v}} \le \mathbf{M}_{\mathrm{volt}} \mathbf{p} +
\mathbf{v}_0 \le \bar{\mathbf{v}}$, their conjunction is equivalent to a single stacked
`IsCompactDERFeasible W u p` system with trivial recession cone `W *ᵥ r ≤ 0 → r = 0`. -/
theorem isJointDERAndVoltageFeasible_iff_isCompactDERFeasible
    {n k_dyn V_idx : Type*} [Fintype n] [DecidableEq n]
    (lDER rDER : n → ℝ) (A_dyn : Matrix k_dyn n ℝ) (lDyn rDyn : k_dyn → ℝ)
    (M_volt : Matrix V_idx n ℝ) (v0 vMin vMax : V_idx → ℝ) :
    let W := stackConstraintMatrix
      (stackConstraintMatrix (compileBoxMatrix (1 : Matrix n n ℝ)) (compileBoxMatrix A_dyn))
      (compileBoxMatrix M_volt)
    let u := stackConstraintRHS
      (stackConstraintRHS (compileBoxRHS lDER rDER 0) (compileBoxRHS lDyn rDyn 0))
      (compileBoxRHS vMin vMax v0)
    (∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0) ∧
      ∀ p : n → ℝ,
        IsCompactDERFeasible W u p ↔
          (lDER ≤ p ∧ p ≤ rDER) ∧
          (lDyn ≤ A_dyn *ᵥ p ∧ A_dyn *ᵥ p ≤ rDyn) ∧
          IsVoltageMagBounded vMin vMax (M_volt *ᵥ p + v0) := by
  intro W u
  refine ⟨recession_eq_zero_of_stack_left _
    (recession_eq_zero_of_stack_left _ recession_eq_zero_compileBox_one), fun p ↦ ?_⟩
  rw [isCompactDERFeasible_stackConstraint_iff, isCompactDERFeasible_stackConstraint_iff,
    isCompactDERFeasible_compileBox_iff, isCompactDERFeasible_compileBox_iff,
    isCompactDERFeasible_compileBox_iff, Matrix.one_mulVec, add_zero, add_zero,
    isVoltageMagBounded_iff]
  exact and_assoc

end Papers.arxiv_2207_12685
