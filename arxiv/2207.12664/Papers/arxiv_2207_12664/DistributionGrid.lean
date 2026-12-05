module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Bhardwaj, Wilhiam de Carvalho,
   Nanduni Nimalsiri, Elizabeth Ratnam, Norak Rin, "Communication-Censored-ADMM for Electric
   Vehicle Charging in Unbalanced Distribution Grids", arXiv:2207.12664,
   https://arxiv.org/abs/2207.12664v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Mul

/-!
# Unbalanced Distribution Grid Model and Voltage Constraints

Formalization of Section 2.3 (Unbalanced Distribution Grid Model and Power Flow Equations) and
the nodal voltage bounds of Section 3 from Bhardwaj et al., "Communication-Censored-ADMM for
Electric Vehicle Charging in Unbalanced Distribution Grids" (`arXiv:2207.12664v1`), proven under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Phase`, `Phase.toNat`, `Phase.toFin3`: three-phase labels `a`, `b`, `c`.
- `RadialFeeder`, `RadialFeeder.SupplyPoint`: tree-structured unbalanced radial distribution
  feeder with three-phase root and per-node/per-edge phase subsets.
- `connectionMatrix`, `sum_supplyPointCount_eq`: customer-to-supply-point matrix `Θ`.
- `pathEdges`, `pathEdges_eq_of_isPath`, `commonPathImpedance`: unique root-to-node path edge set
  and common path impedance `Z^{ij,φψ}`.
- `phaseShiftOmega`, `phaseShiftOmega_re`, `phaseShiftOmega_im`, `phaseShiftOmega_cube`:
  phase-shift root of unity `ω = exp (-i * 2π / 3)`.
- `resistanceMat`, `reactanceMat`: unbalanced LinDistFlow sensitivity matrices `R` and `X`.
- `baselineVoltage`, `linDistFlowVoltage`, `sensitivityD`, `sensitivityE`,
  `linDistFlowVoltage_eq_add_sensitivity`: single-period LinDistFlow and sensitivity form.
- `blockDiagCol`, `blockDiagD`, `blockDiagE`, `concatBaseline`, `concatVoltage`,
  `concatVoltage_eq_sum_blockDiag`: multi-period direct-sum power flow equation.
- `VoltBoundIdx`, `gammaMat`, `xiMat`, `voltSlackRhs`, `voltageBounded_iff_gamma_xi_le_w`:
  stacked nodal voltage magnitude constraints.

## Formalization Notes note

In Section 2.3 (equation following `D := -R Θ` and `E := -X Θ`), the manuscript writes
`V(t) = \tilde{V}(t) - D P(t) - E Q(t)`, whose minus signs conflict with
`V(t) = \tilde{V}(t) - R (Θ P(t)) - X (Θ Q(t))` and `V = \tilde{V} + \sum_n (\overline{D}_n p_n
+ \overline{E}_n q_n)`. Here `linDistFlowVoltage_eq_add_sensitivity` proves the repaired identity
with `+` signs.
-/

public section

namespace Papers.arxiv_2207_12664

open scoped Matrix

/-! ### Three-phase labels -/

/-- Electrical phases `a`, `b`, `c` of a three-phase distribution feeder. -/
inductive Phase : Type where
  | a | b | c
  deriving DecidableEq, Repr

instance : Fintype Phase where
  elems := {.a, .b, .c}
  complete p := by cases p <;> simp

/-- All three phases as an explicit finset. -/
theorem Phase.univ_eq : (Finset.univ : Finset Phase) = {.a, .b, .c} := rfl

/-- The number of electrical phases is `3`. -/
theorem Phase.card_eq_three : Fintype.card Phase = 3 := rfl

/-- Numeral representation `[[φ]] ∈ {0, 1, 2}` of a phase (`a ↦ 0`, `b ↦ 1`, `c ↦ 2`). -/
def Phase.toNat : Phase → ℕ
  | .a => 0 | .b => 1 | .c => 2

theorem Phase.toNat_def :
    Phase.toNat = fun p : Phase ↦ match p with | .a => 0 | .b => 1 | .c => 2 := by
  funext p; cases p <;> rfl

@[simp, grind =] theorem Phase.toNat_a : Phase.toNat .a = 0 := by rfl
@[simp, grind =] theorem Phase.toNat_b : Phase.toNat .b = 1 := by rfl
@[simp, grind =] theorem Phase.toNat_c : Phase.toNat .c = 2 := by rfl

/-- Every phase numeral is strictly less than `3`. -/
theorem Phase.toNat_lt_three (φ : Phase) : φ.toNat < 3 := by cases φ <;> decide

private def Phase.ofFin3 : Fin 3 → Phase
  | 0 => .a | 1 => .b | 2 => .c

/-- Equivalence between `Phase` and `Fin 3`. -/
def Phase.toFin3 : Phase ≃ Fin 3 where
  toFun p := ⟨p.toNat, p.toNat_lt_three⟩
  invFun := Phase.ofFin3
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] theorem Phase.toFin3_a : Phase.toFin3 .a = 0 := by rfl
@[simp, grind =] theorem Phase.toFin3_b : Phase.toFin3 .b = 1 := by rfl
@[simp, grind =] theorem Phase.toFin3_c : Phase.toFin3 .c = 2 := by rfl
@[simp, grind =] theorem Phase.toFin3_symm_zero : Phase.toFin3.symm 0 = .a := by rfl
@[simp, grind =] theorem Phase.toFin3_symm_one : Phase.toFin3.symm 1 = .b := by rfl
@[simp, grind =] theorem Phase.toFin3_symm_two : Phase.toFin3.symm 2 = .c := by rfl

/-! ### Radial distribution feeder and supply points -/

/-- An unbalanced radial distribution feeder modeled by a tree `graph` on `V0` with feeder-head
`root`, per-node phases `nodePhases`, per-edge phases `edgePhases`, and complex line impedances
`impedance`. -/
@[ext]
structure RadialFeeder (V0 : Type*) where
  /-- Underlying simple graph of feeder nodes and line segments. -/
  graph : SimpleGraph V0
  /-- Radiality assumption: the feeder graph is a tree. -/
  isTree : graph.IsTree
  /-- Root node (feeder head / infinite bus). -/
  root : V0
  /-- Available phases `Φ^i` at each node `i ∈ V0`. -/
  nodePhases : V0 → Finset Phase
  /-- Available phases `Φ^{ij}` along each line segment `s(i, j)`. -/
  edgePhases : Sym2 V0 → Finset Phase
  /-- Complex line impedance `z^{ij,φψ}` on segment `s(i, j)` for phases `φ, ψ`. -/
  impedance : Sym2 V0 → Phase → Phase → ℂ
  /-- The root node is three-phase: `Φ^0 = {a, b, c}`. -/
  root_threePhase : nodePhases root = Finset.univ
  /-- Edge phases are supported on both incident node phase sets: `Φ^{ij} ⊆ Φ^i ∩ Φ^j`. -/
  edgePhases_subset :
    ∀ {u v : V0}, graph.Adj u v → edgePhases s(u, v) ⊆ nodePhases u ∩ nodePhases v

/-- A supply point `(i : φ) ∈ K`, consisting of a non-root node `i ≠ root` together with an
available phase `φ ∈ nodePhases i`. -/
abbrev RadialFeeder.SupplyPoint {V0 : Type*} (F : RadialFeeder V0) : Type _ :=
  {x : V0 × Phase // x.1 ≠ F.root ∧ x.2 ∈ F.nodePhases x.1}

/-! ### Customer-to-supply-point connection matrix `Θ` -/

/-- Customer-to-supply-point connection matrix `Θ ∈ ℝ^{K × N}` (`eq:connection_matrix`). -/
def connectionMatrix {V0 : Type*} [DecidableEq V0] {F : RadialFeeder V0}
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) : Matrix F.SupplyPoint (Fin N) ℝ :=
  Matrix.of fun k n ↦ if supplyOf n = k then 1 else 0

theorem connectionMatrix_def {V0 : Type*} [DecidableEq V0] {F : RadialFeeder V0}
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) :
    connectionMatrix supplyOf = Matrix.of fun k n ↦ if supplyOf n = k then 1 else 0 := by rfl

@[simp, grind =]
theorem connectionMatrix_apply {V0 : Type*} [DecidableEq V0] {F : RadialFeeder V0}
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (k : F.SupplyPoint) (n : Fin N) :
    connectionMatrix supplyOf k n = if supplyOf n = k then 1 else 0 := by rfl

/-- Entries of `connectionMatrix` are nonnegative. -/
theorem connectionMatrix_nonneg {V0 : Type*} [DecidableEq V0] {F : RadialFeeder V0}
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (k : F.SupplyPoint) (n : Fin N) :
    0 ≤ connectionMatrix supplyOf k n := by
  rw [connectionMatrix_apply]; split_ifs <;> norm_num

/-- Entries of `connectionMatrix` are at most `1`. -/
theorem connectionMatrix_le_one {V0 : Type*} [DecidableEq V0] {F : RadialFeeder V0}
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (k : F.SupplyPoint) (n : Fin N) :
    connectionMatrix supplyOf k n ≤ 1 := by
  rw [connectionMatrix_apply]; split_ifs <;> norm_num

/-- Each column of `connectionMatrix` sums to `1`. -/
theorem sum_connectionMatrix_col {V0 : Type*} [Fintype V0] [DecidableEq V0]
    {F : RadialFeeder V0} {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (n : Fin N) :
    ∑ k : F.SupplyPoint, connectionMatrix supplyOf k n = 1 := by
  simp [connectionMatrix_apply]

/-- Each row `k` of `connectionMatrix` sums to the number of customers at `k`. -/
theorem sum_connectionMatrix_row {V0 : Type*} [DecidableEq V0] {F : RadialFeeder V0}
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (k : F.SupplyPoint) :
    ∑ n : Fin N, connectionMatrix supplyOf k n =
      ((Finset.univ.filter fun n ↦ supplyOf n = k).card : ℝ) := by
  simp [connectionMatrix_apply, Finset.sum_boole]

/-- The total number of customers across all supply points equals `N`. -/
theorem sum_supplyPointCount_eq {V0 : Type*} [Fintype V0] [DecidableEq V0]
    {F : RadialFeeder V0} {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) :
    ∑ k : F.SupplyPoint, (Finset.univ.filter fun n ↦ supplyOf n = k).card = N := by
  have h := Finset.card_eq_sum_card_fiberwise (f := supplyOf)
    (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset F.SupplyPoint))
    fun n _ ↦ Finset.mem_univ _
  simpa [Fintype.card_fin] using h.symm

/-! ### Unique root-to-node paths and common path impedance `Z^{ij,φψ}` -/

/-- The finset `E^i` of edges on the unique simple path from `F.root` to node `i`. -/
noncomputable def pathEdges {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (i : V0) : Finset (Sym2 V0) :=
  (F.isTree.existsUnique_path F.root i).choose.edges.toFinset

theorem pathEdges_def {V0 : Type*} [DecidableEq V0] (F : RadialFeeder V0) (i : V0) :
    pathEdges F i = (F.isTree.existsUnique_path F.root i).choose.edges.toFinset := by rfl

/-- Characterization of `pathEdges F i` using any simple path `p` from `F.root` to `i`. -/
theorem pathEdges_eq_of_isPath {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) {i : V0} {p : F.graph.Walk F.root i} (hp : p.IsPath) :
    pathEdges F i = p.edges.toFinset := by
  have huniq := F.isTree.existsUnique_path F.root i
  rw [pathEdges_def, huniq.unique huniq.choose_spec.1 hp]

/-- The unique path from `F.root` to `F.root` has no edges. -/
@[simp]
theorem pathEdges_root {V0 : Type*} [DecidableEq V0] (F : RadialFeeder V0) :
    pathEdges F F.root = ∅ := by
  rw [pathEdges_eq_of_isPath F SimpleGraph.Walk.IsPath.nil]; simp

/-- Every edge in `pathEdges F i` belongs to `F.graph.edgeSet`. -/
theorem pathEdges_subset_edgeSet {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (i : V0) :
    (pathEdges F i : Set (Sym2 V0)) ⊆ F.graph.edgeSet := by
  intro e he
  rw [Finset.mem_coe, pathEdges_def, List.mem_toFinset] at he
  exact SimpleGraph.Walk.edges_subset_edgeSet _ he

/-- Common path impedance `Z^{ij,φψ}` along edges shared by the root paths to `i` and `j`
that carry both phases `φ` and `ψ`. -/
noncomputable def commonPathImpedance {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (i j : V0) (φ ψ : Phase) : ℂ :=
  ∑ e ∈ (pathEdges F i ∩ pathEdges F j).filter
    (fun e ↦ φ ∈ F.edgePhases e ∧ ψ ∈ F.edgePhases e), F.impedance e φ ψ

theorem commonPathImpedance_def {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (i j : V0) (φ ψ : Phase) :
    commonPathImpedance F i j φ ψ =
      ∑ e ∈ (pathEdges F i ∩ pathEdges F j).filter
        (fun e ↦ φ ∈ F.edgePhases e ∧ ψ ∈ F.edgePhases e), F.impedance e φ ψ := by rfl

/-- `commonPathImpedance` is symmetric in the two node arguments `i` and `j`. -/
theorem commonPathImpedance_comm_nodes {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (i j : V0) (φ ψ : Phase) :
    commonPathImpedance F i j φ ψ = commonPathImpedance F j i φ ψ := by
  simp [commonPathImpedance_def, Finset.inter_comm]

@[simp] theorem commonPathImpedance_root_left {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (j : V0) (φ ψ : Phase) :
    commonPathImpedance F F.root j φ ψ = 0 := by simp [commonPathImpedance_def]

@[simp] theorem commonPathImpedance_root_right {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (i : V0) (φ ψ : Phase) :
    commonPathImpedance F i F.root φ ψ = 0 := by simp [commonPathImpedance_def]

/-! ### Phase-shift operator `ω` and sensitivity matrices `R`, `X` -/

/-- Three-phase shift operator `ω = exp (-i * 2π / 3) : ℂ`. -/
noncomputable def phaseShiftOmega : ℂ := Complex.exp (-Complex.I * (2 * Real.pi / 3))

theorem phaseShiftOmega_def :
    phaseShiftOmega = Complex.exp (-Complex.I * (2 * Real.pi / 3)) := by rfl

private lemma phaseShiftOmega_eq_cos_add_sin :
    phaseShiftOmega = ((Real.cos (-(2 * Real.pi / 3)) : ℝ) : ℂ) +
      ((Real.sin (-(2 * Real.pi / 3)) : ℝ) : ℂ) * Complex.I := by
  have harg : -Complex.I * (2 * Real.pi / 3) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [phaseShiftOmega_def, harg, Complex.exp_ofReal_mul_I]

/-- The real part of `phaseShiftOmega` is `-1 / 2`. -/
theorem phaseShiftOmega_re : phaseShiftOmega.re = -(1 / 2) := by
  rw [phaseShiftOmega_eq_cos_add_sin]
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  simp [h, Real.cos_pi_div_three]

/-- The imaginary part of `phaseShiftOmega` is `-√3 / 2`. -/
theorem phaseShiftOmega_im : phaseShiftOmega.im = -(Real.sqrt 3 / 2) := by
  rw [phaseShiftOmega_eq_cos_add_sin]
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  simp [h, Real.sin_pi_div_three]

/-- The real part of `phaseShiftOmega ^ 2` is `-1 / 2`. -/
theorem phaseShiftOmega_sq_re : (phaseShiftOmega ^ 2).re = -(1 / 2) := by
  rw [sq, Complex.mul_re, phaseShiftOmega_re, phaseShiftOmega_im]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The imaginary part of `phaseShiftOmega ^ 2` is `√3 / 2`. -/
theorem phaseShiftOmega_sq_im : (phaseShiftOmega ^ 2).im = Real.sqrt 3 / 2 := by
  rw [sq, Complex.mul_im, phaseShiftOmega_re, phaseShiftOmega_im]; ring

/-- `phaseShiftOmega` is a cube root of unity: `ω ^ 3 = 1`. -/
@[simp] theorem phaseShiftOmega_cube : phaseShiftOmega ^ 3 = 1 := by
  rw [phaseShiftOmega_def, ← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (-Complex.I * (2 * Real.pi / 3)) =
      ((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]; simp

/-- `phaseShiftOmega` is nonzero. -/
@[simp] theorem phaseShiftOmega_ne_zero : phaseShiftOmega ≠ 0 := Complex.exp_ne_zero _

/-- Sum of the three powers of `phaseShiftOmega` vanishes: `1 + ω + ω ^ 2 = 0`. -/
@[simp] theorem phaseShiftOmega_sum_eq_zero : 1 + phaseShiftOmega + phaseShiftOmega ^ 2 = 0 := by
  apply Complex.ext_iff.2
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im, phaseShiftOmega_re, phaseShiftOmega_im, phaseShiftOmega_sq_re,
    phaseShiftOmega_sq_im]
  norm_num

/-- Unbalanced LinDistFlow resistance sensitivity matrix `R ∈ ℝ^{K × K}`. -/
noncomputable def resistanceMat {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) : Matrix F.SupplyPoint F.SupplyPoint ℝ :=
  Matrix.of fun k l ↦
    2 * (star (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2) *
      phaseShiftOmega ^ ((k.1.2.toNat : ℤ) - (l.1.2.toNat : ℤ))).re

theorem resistanceMat_def {V0 : Type*} [DecidableEq V0] (F : RadialFeeder V0) :
    resistanceMat F = Matrix.of fun k l ↦
      2 * (star (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2) *
        phaseShiftOmega ^ ((k.1.2.toNat : ℤ) - (l.1.2.toNat : ℤ))).re := by rfl

theorem resistanceMat_apply {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (k l : F.SupplyPoint) :
    resistanceMat F k l = 2 * (star (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2) *
      phaseShiftOmega ^ ((k.1.2.toNat : ℤ) - (l.1.2.toNat : ℤ))).re := by rfl

/-- Same-phase entry of `resistanceMat` equals `2 * Re(Z^{ij,φφ})`. -/
theorem resistanceMat_self_phase {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) {k l : F.SupplyPoint} (hφ : k.1.2 = l.1.2) :
    resistanceMat F k l = 2 * (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2).re := by
  rw [resistanceMat_apply, hφ, sub_self, zpow_zero, mul_one, Complex.star_def, Complex.conj_re]

/-- Unbalanced LinDistFlow reactance sensitivity matrix `X ∈ ℝ^{K × K}`. -/
noncomputable def reactanceMat {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) : Matrix F.SupplyPoint F.SupplyPoint ℝ :=
  Matrix.of fun k l ↦
    -2 * (star (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2) *
      phaseShiftOmega ^ ((k.1.2.toNat : ℤ) - (l.1.2.toNat : ℤ))).im

theorem reactanceMat_def {V0 : Type*} [DecidableEq V0] (F : RadialFeeder V0) :
    reactanceMat F = Matrix.of fun k l ↦
      -2 * (star (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2) *
        phaseShiftOmega ^ ((k.1.2.toNat : ℤ) - (l.1.2.toNat : ℤ))).im := by rfl

theorem reactanceMat_apply {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) (k l : F.SupplyPoint) :
    reactanceMat F k l = -2 * (star (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2) *
      phaseShiftOmega ^ ((k.1.2.toNat : ℤ) - (l.1.2.toNat : ℤ))).im := by rfl

/-- Same-phase entry of `reactanceMat` equals `2 * Im(Z^{ij,φφ})`. -/
theorem reactanceMat_self_phase {V0 : Type*} [DecidableEq V0]
    (F : RadialFeeder V0) {k l : F.SupplyPoint} (hφ : k.1.2 = l.1.2) :
    reactanceMat F k l = 2 * (commonPathImpedance F k.1.1 l.1.1 k.1.2 l.1.2).im := by
  rw [reactanceMat_apply, hφ, sub_self, zpow_zero, mul_one, Complex.star_def, Complex.conj_im]
  ring

/-! ### Single-period LinDistFlow equations and sensitivity matrices `D`, `E` -/

/-- Baseline squared voltage magnitude `\tilde{V}(t) = v^0 1 - R \tilde{P}(t) - X \tilde{Q}(t)`
produced by non-EV loads. -/
noncomputable def baselineVoltage {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) (v0 : ℝ) (pBase qBase : F.SupplyPoint → ℝ) :
    F.SupplyPoint → ℝ :=
  (fun _ ↦ v0) - resistanceMat F *ᵥ pBase - reactanceMat F *ᵥ qBase

theorem baselineVoltage_def {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) (v0 : ℝ) (pBase qBase : F.SupplyPoint → ℝ) :
    baselineVoltage F v0 pBase qBase =
      (fun _ ↦ v0) - resistanceMat F *ᵥ pBase - reactanceMat F *ᵥ qBase := by rfl

@[simp, grind =]
theorem baselineVoltage_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) (v0 : ℝ) (pBase qBase : F.SupplyPoint → ℝ) (k : F.SupplyPoint) :
    baselineVoltage F v0 pBase qBase k =
      v0 - (resistanceMat F *ᵥ pBase) k - (reactanceMat F *ᵥ qBase) k := by rfl

/-- Unbalanced LinDistFlow squared voltage vector (`eq:LinDistFlow`):
`V(t) = \tilde{V}(t) - R (Θ P(t)) - X (Θ Q(t))`. -/
noncomputable def linDistFlowVoltage {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint)
    (v0 : ℝ) (pBase qBase : F.SupplyPoint → ℝ) (pEv qEv : Fin N → ℝ) :
    F.SupplyPoint → ℝ :=
  baselineVoltage F v0 pBase qBase -
    resistanceMat F *ᵥ (connectionMatrix supplyOf *ᵥ pEv) -
    reactanceMat F *ᵥ (connectionMatrix supplyOf *ᵥ qEv)

theorem linDistFlowVoltage_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (v0 : ℝ)
    (pBase qBase : F.SupplyPoint → ℝ) (pEv qEv : Fin N → ℝ) :
    linDistFlowVoltage F supplyOf v0 pBase qBase pEv qEv = baselineVoltage F v0 pBase qBase -
      resistanceMat F *ᵥ (connectionMatrix supplyOf *ᵥ pEv) -
      reactanceMat F *ᵥ (connectionMatrix supplyOf *ᵥ qEv) := by rfl

@[simp, grind =]
theorem linDistFlowVoltage_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (v0 : ℝ)
    (pBase qBase : F.SupplyPoint → ℝ) (pEv qEv : Fin N → ℝ) (k : F.SupplyPoint) :
    linDistFlowVoltage F supplyOf v0 pBase qBase pEv qEv k =
      baselineVoltage F v0 pBase qBase k -
        (resistanceMat F *ᵥ (connectionMatrix supplyOf *ᵥ pEv)) k -
        (reactanceMat F *ᵥ (connectionMatrix supplyOf *ᵥ qEv)) k := by rfl

/-- Total-load form `V(t) = v^0 1 - R (\tilde{P}(t) + Θ P(t)) - X (\tilde{Q}(t) + Θ Q(t))`. -/
theorem linDistFlowVoltage_eq_totalLoad {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint)
    (v0 : ℝ) (pBase qBase : F.SupplyPoint → ℝ) (pEv qEv : Fin N → ℝ) :
    linDistFlowVoltage F supplyOf v0 pBase qBase pEv qEv = (fun _ ↦ v0) -
      resistanceMat F *ᵥ (pBase + connectionMatrix supplyOf *ᵥ pEv) -
      reactanceMat F *ᵥ (qBase + connectionMatrix supplyOf *ᵥ qEv) := by
  ext k; simp [linDistFlowVoltage_apply, baselineVoltage_apply, Matrix.mulVec_add]; ring

/-- Customer real-power voltage sensitivity matrix `D := -R Θ ∈ ℝ^{K × N}`. -/
noncomputable def sensitivityD {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) : Matrix F.SupplyPoint (Fin N) ℝ :=
  -resistanceMat F * connectionMatrix supplyOf

theorem sensitivityD_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) :
    sensitivityD F supplyOf = -resistanceMat F * connectionMatrix supplyOf := by rfl

@[simp, grind =]
theorem sensitivityD_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (k : F.SupplyPoint) (n : Fin N) :
    sensitivityD F supplyOf k n = -resistanceMat F k (supplyOf n) := by
  simp [sensitivityD_def, Matrix.mul_apply, connectionMatrix_apply]

/-- Customer reactive-power voltage sensitivity matrix `E := -X Θ ∈ ℝ^{K × N}`. -/
noncomputable def sensitivityE {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) : Matrix F.SupplyPoint (Fin N) ℝ :=
  -reactanceMat F * connectionMatrix supplyOf

theorem sensitivityE_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) :
    sensitivityE F supplyOf = -reactanceMat F * connectionMatrix supplyOf := by rfl

@[simp, grind =]
theorem sensitivityE_apply {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (k : F.SupplyPoint) (n : Fin N) :
    sensitivityE F supplyOf k n = -reactanceMat F k (supplyOf n) := by
  simp [sensitivityE_def, Matrix.mul_apply, connectionMatrix_apply]

/-- Repaired single-period sensitivity identity:
`V(t) = \tilde{V}(t) + D P(t) + E Q(t)` (with `+` signs, correcting the `-` sign typo in the
source manuscript). -/
theorem linDistFlowVoltage_eq_add_sensitivity {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint)
    (v0 : ℝ) (pBase qBase : F.SupplyPoint → ℝ) (pEv qEv : Fin N → ℝ) :
    linDistFlowVoltage F supplyOf v0 pBase qBase pEv qEv =
      baselineVoltage F v0 pBase qBase +
        sensitivityD F supplyOf *ᵥ pEv + sensitivityE F supplyOf *ᵥ qEv := by
  rw [linDistFlowVoltage_def, sensitivityD_def, sensitivityE_def,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

/-! ### Multi-period block-diagonal direct sums and `eq:power_flow` -/

/-- `T`-fold block-diagonal direct sum `\bigoplus_1^T v ∈ ℝ^{(T × κ) × T}` of `v : κ → ℝ`. -/
def blockDiagCol {κ : Type*} (T : ℕ) (v : κ → ℝ) : Matrix (Fin T × κ) (Fin T) ℝ :=
  Matrix.of fun (t, k) s ↦ if t = s then v k else 0

theorem blockDiagCol_def {κ : Type*} (T : ℕ) (v : κ → ℝ) :
    blockDiagCol T v = Matrix.of fun (t, k) s ↦ if t = s then v k else 0 := by rfl

@[simp, grind =] theorem blockDiagCol_apply {κ : Type*} (T : ℕ) (v : κ → ℝ) (t s : Fin T)
    (k : κ) : blockDiagCol T v (t, k) s = if t = s then v k else 0 := by rfl

@[simp, grind =] theorem blockDiagCol_mulVec_apply {κ : Type*} (T : ℕ) (v : κ → ℝ)
    (x : Fin T → ℝ) (t : Fin T) (k : κ) : (blockDiagCol T v *ᵥ x) (t, k) = v k * x t := by
  simp [Matrix.mulVec, dotProduct, blockDiagCol_apply]

/-- Block-diagonal real-power sensitivity matrix `\overline{D}_n = \bigoplus_1^T D_n`. -/
noncomputable def blockDiagD {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    Matrix (Fin T × F.SupplyPoint) (Fin T) ℝ :=
  blockDiagCol T (fun k ↦ sensitivityD F supplyOf k n)

theorem blockDiagD_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    blockDiagD F supplyOf T n = blockDiagCol T (fun k ↦ sensitivityD F supplyOf k n) := by rfl

@[simp, grind =] theorem blockDiagD_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (t s : Fin T) (k : F.SupplyPoint) :
    blockDiagD F supplyOf T n (t, k) s =
      if t = s then sensitivityD F supplyOf k n else 0 := by rfl

@[simp, grind =] theorem blockDiagD_mulVec_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (x : Fin T → ℝ) (t : Fin T) (k : F.SupplyPoint) :
    (blockDiagD F supplyOf T n *ᵥ x) (t, k) = sensitivityD F supplyOf k n * x t := by
  simp [blockDiagD_def]

/-- Block-diagonal reactive-power sensitivity matrix `\overline{E}_n = \bigoplus_1^T E_n`. -/
noncomputable def blockDiagE {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    Matrix (Fin T × F.SupplyPoint) (Fin T) ℝ :=
  blockDiagCol T (fun k ↦ sensitivityE F supplyOf k n)

theorem blockDiagE_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    blockDiagE F supplyOf T n = blockDiagCol T (fun k ↦ sensitivityE F supplyOf k n) := by rfl

@[simp, grind =] theorem blockDiagE_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (t s : Fin T) (k : F.SupplyPoint) :
    blockDiagE F supplyOf T n (t, k) s =
      if t = s then sensitivityE F supplyOf k n else 0 := by rfl

@[simp, grind =] theorem blockDiagE_mulVec_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (x : Fin T → ℝ) (t : Fin T) (k : F.SupplyPoint) :
    (blockDiagE F supplyOf T n *ᵥ x) (t, k) = sensitivityE F supplyOf k n * x t := by
  simp [blockDiagE_def]

/-- Stacked baseline voltage vector `\tilde{V} ∈ ℝ^{T × K}` across the time horizon. -/
noncomputable def concatBaseline {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ) :
    Fin T × F.SupplyPoint → ℝ :=
  fun (t, k) ↦ baselineVoltage F v0 (pBase t) (qBase t) k

theorem concatBaseline_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ) :
    concatBaseline F T v0 pBase qBase =
      fun (t, k) ↦ baselineVoltage F v0 (pBase t) (qBase t) k := by rfl

@[simp, grind =] theorem concatBaseline_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (t : Fin T) (k : F.SupplyPoint) :
    concatBaseline F T v0 pBase qBase (t, k) =
      baselineVoltage F v0 (pBase t) (qBase t) k := by rfl

/-- Stacked nodal squared voltage vector `V ∈ ℝ^{T × K}` across the time horizon. -/
noncomputable def concatVoltage {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (p q : Fin N → Fin T → ℝ) :
    Fin T × F.SupplyPoint → ℝ :=
  fun (t, k) ↦
    linDistFlowVoltage F supplyOf v0 (pBase t) (qBase t) (fun n ↦ p n t) (fun n ↦ q n t) k

theorem concatVoltage_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (p q : Fin N → Fin T → ℝ) :
    concatVoltage F supplyOf T v0 pBase qBase p q = fun (t, k) ↦ linDistFlowVoltage F supplyOf v0
      (pBase t) (qBase t) (fun n ↦ p n t) (fun n ↦ q n t) k := by rfl

@[simp, grind =] theorem concatVoltage_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (p q : Fin N → Fin T → ℝ)
    (t : Fin T) (k : F.SupplyPoint) :
    concatVoltage F supplyOf T v0 pBase qBase p q (t, k) =
      linDistFlowVoltage F supplyOf v0 (pBase t) (qBase t)
        (fun n ↦ p n t) (fun n ↦ q n t) k := by rfl

/-- Concatenated multi-period power flow equation (`eq:power_flow`):
`V = \tilde{V} + \sum_{n=1}^N (\overline{D}_n p_n + \overline{E}_n q_n)`. -/
theorem concatVoltage_eq_sum_blockDiag {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (p q : Fin N → Fin T → ℝ) :
    concatVoltage F supplyOf T v0 pBase qBase p q =
      concatBaseline F T v0 pBase qBase +
        ∑ n : Fin N, (blockDiagD F supplyOf T n *ᵥ p n + blockDiagE F supplyOf T n *ᵥ q n) := by
  ext ⟨t, k⟩
  have hlin := congrFun (linDistFlowVoltage_eq_add_sensitivity F supplyOf v0 (pBase t) (qBase t)
    (fun n ↦ p n t) (fun n ↦ q n t)) k
  simp only [concatVoltage_apply, hlin, Pi.add_apply, concatBaseline_apply, Finset.sum_apply,
    Finset.sum_add_distrib, blockDiagD_mulVec_apply, blockDiagE_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct]
  ring

/-! ### Voltage bound matrices `Γ_n`, `Ξ_n`, slack `w`, and `eq:cons_volt` -/

/-- Index type for the `2KT` stacked voltage bound inequalities: `false` selects the upper-bound
block (`V ≤ \overline{V}`) and `true` selects the lower-bound block (`\underline{V} ≤ V`). -/
abbrev VoltBoundIdx {V0 : Type*} (F : RadialFeeder V0) (T : ℕ) : Type _ :=
  Bool × Fin T × F.SupplyPoint

/-- Upper/lower stacked active-power voltage constraint matrix `Γ_n ∈ ℝ^{2KT × T}`. -/
noncomputable def gammaMat {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    Matrix (VoltBoundIdx F T) (Fin T) ℝ :=
  Matrix.of fun r s ↦
    if r.1 then -(blockDiagD F supplyOf T n r.2 s) else blockDiagD F supplyOf T n r.2 s

theorem gammaMat_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    gammaMat F supplyOf T n = Matrix.of fun r s ↦ if r.1 then
      -(blockDiagD F supplyOf T n r.2 s) else blockDiagD F supplyOf T n r.2 s := by rfl

@[simp, grind =] theorem gammaMat_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (r : VoltBoundIdx F T) (s : Fin T) :
    gammaMat F supplyOf T n r s = if r.1 then
      -(blockDiagD F supplyOf T n r.2 s) else blockDiagD F supplyOf T n r.2 s := by rfl

@[simp] theorem gammaMat_mulVec_false {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (x : Fin T → ℝ) (t : Fin T) (k : F.SupplyPoint) :
    (gammaMat F supplyOf T n *ᵥ x) (false, t, k) = (blockDiagD F supplyOf T n *ᵥ x) (t, k) := by
  simp [Matrix.mulVec, dotProduct]

@[simp] theorem gammaMat_mulVec_true {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (x : Fin T → ℝ) (t : Fin T) (k : F.SupplyPoint) :
    (gammaMat F supplyOf T n *ᵥ x) (true, t, k) =
      -((blockDiagD F supplyOf T n *ᵥ x) (t, k)) := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Upper/lower stacked reactive-power voltage constraint matrix `Ξ_n ∈ ℝ^{2KT × T}`. -/
noncomputable def xiMat {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    Matrix (VoltBoundIdx F T) (Fin T) ℝ :=
  Matrix.of fun r s ↦
    if r.1 then -(blockDiagE F supplyOf T n r.2 s) else blockDiagE F supplyOf T n r.2 s

theorem xiMat_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N) :
    xiMat F supplyOf T n = Matrix.of fun r s ↦ if r.1 then
      -(blockDiagE F supplyOf T n r.2 s) else blockDiagE F supplyOf T n r.2 s := by rfl

@[simp, grind =] theorem xiMat_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (r : VoltBoundIdx F T) (s : Fin T) :
    xiMat F supplyOf T n r s = if r.1 then
      -(blockDiagE F supplyOf T n r.2 s) else blockDiagE F supplyOf T n r.2 s := by rfl

@[simp] theorem xiMat_mulVec_false {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (x : Fin T → ℝ) (t : Fin T) (k : F.SupplyPoint) :
    (xiMat F supplyOf T n *ᵥ x) (false, t, k) = (blockDiagE F supplyOf T n *ᵥ x) (t, k) := by
  simp [Matrix.mulVec, dotProduct]

@[simp] theorem xiMat_mulVec_true {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (n : Fin N)
    (x : Fin T → ℝ) (t : Fin T) (k : F.SupplyPoint) :
    (xiMat F supplyOf T n *ᵥ x) (true, t, k) = -((blockDiagE F supplyOf T n *ᵥ x) (t, k)) := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Voltage constraint slack vector `w = [\overline{V} - \tilde{V}; -\underline{V} + \tilde{V}]`
indexed by `VoltBoundIdx F T`. -/
noncomputable def voltSlackRhs {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) : VoltBoundIdx F T → ℝ :=
  fun r ↦
    if r.1 then -(vMin r.2.2) + concatBaseline F T v0 pBase qBase r.2
    else vMax r.2.2 - concatBaseline F T v0 pBase qBase r.2

theorem voltSlackRhs_def {V0 : Type*} [Fintype V0] [DecidableEq V0] (F : RadialFeeder V0)
    (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ) :
    voltSlackRhs F T v0 pBase qBase vMin vMax = fun r ↦
      if r.1 then -(vMin r.2.2) + concatBaseline F T v0 pBase qBase r.2
      else vMax r.2.2 - concatBaseline F T v0 pBase qBase r.2 := by rfl

@[simp, grind =] theorem voltSlackRhs_apply {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) (T : ℕ) (v0 : ℝ) (pBase qBase : Fin T → F.SupplyPoint → ℝ)
    (vMin vMax : F.SupplyPoint → ℝ) (r : VoltBoundIdx F T) :
    voltSlackRhs F T v0 pBase qBase vMin vMax r =
      if r.1 then -(vMin r.2.2) + concatBaseline F T v0 pBase qBase r.2
      else vMax r.2.2 - concatBaseline F T v0 pBase qBase r.2 := by rfl

/-- Equivalence between nodal voltage magnitude bounds (`eq:cons_volt`) and the stacked linear
inequality `\sum_{n=1}^N (Γ_n p_n + Ξ_n q_n) ≤ w`. -/
theorem voltageBounded_iff_gamma_xi_le_w {V0 : Type*} [Fintype V0] [DecidableEq V0]
    (F : RadialFeeder V0) {N : ℕ} (supplyOf : Fin N → F.SupplyPoint) (T : ℕ) (v0 : ℝ)
    (pBase qBase : Fin T → F.SupplyPoint → ℝ) (vMin vMax : F.SupplyPoint → ℝ)
    (p q : Fin N → Fin T → ℝ) :
    (∀ (t : Fin T) (k : F.SupplyPoint),
      vMin k ≤ concatVoltage F supplyOf T v0 pBase qBase p q (t, k) ∧
      concatVoltage F supplyOf T v0 pBase qBase p q (t, k) ≤ vMax k) ↔
    ∀ r : VoltBoundIdx F T,
      (∑ n : Fin N, (gammaMat F supplyOf T n *ᵥ p n + xiMat F supplyOf T n *ᵥ q n)) r ≤
      voltSlackRhs F T v0 pBase qBase vMin vMax r := by
  have hpf := concatVoltage_eq_sum_blockDiag F supplyOf T v0 pBase qBase p q
  constructor
  · intro h ⟨b, t, k⟩
    obtain ⟨hlo, hhi⟩ := h t k
    have hV := congrFun hpf (t, k)
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib] at hV
    cases b
    · simp only [Finset.sum_apply, Pi.add_apply, gammaMat_mulVec_false, xiMat_mulVec_false,
        voltSlackRhs_apply, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib]
      linarith
    · simp only [Finset.sum_apply, Pi.add_apply, gammaMat_mulVec_true, xiMat_mulVec_true,
        voltSlackRhs_apply, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      linarith
  · intro h t k
    have hupper := h (false, t, k)
    have hlower := h (true, t, k)
    have hV := congrFun hpf (t, k)
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib] at hV
    simp only [Finset.sum_apply, Pi.add_apply, gammaMat_mulVec_false, xiMat_mulVec_false,
      voltSlackRhs_apply, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib] at hupper
    simp only [Finset.sum_apply, Pi.add_apply, gammaMat_mulVec_true, xiMat_mulVec_true,
      voltSlackRhs_apply, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hlower
    constructor <;> linarith

/-! ### Non-vacuity witness: two-node three-phase radial feeder -/

/-- Canonical two-node three-phase radial feeder (`0` root, `1` load bus) witnessing joint
satisfiability of `RadialFeeder` and explicit path computation via `pathEdges_eq_of_isPath`. -/
noncomputable def twoNodeFeeder (zLine : ℂ) : RadialFeeder (Fin 2) where
  graph := ⊤
  isTree := ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  root := 0
  nodePhases _ := Finset.univ
  edgePhases _ := Finset.univ
  impedance _ _ _ := zLine
  root_threePhase := rfl
  edgePhases_subset _ := by simp

private lemma twoNodeFeeder_root (zLine : ℂ) : (twoNodeFeeder zLine).root = 0 := by rfl
private lemma twoNodeFeeder_graph (zLine : ℂ) : (twoNodeFeeder zLine).graph = ⊤ := by rfl
private lemma twoNodeFeeder_edgePhases (zLine : ℂ) (e : Sym2 (Fin 2)) :
    (twoNodeFeeder zLine).edgePhases e = Finset.univ := by rfl
private lemma twoNodeFeeder_impedance (zLine : ℂ) (e : Sym2 (Fin 2)) (φ ψ : Phase) :
    (twoNodeFeeder zLine).impedance e φ ψ = zLine := by rfl

private lemma twoNodeFeeder_supplyPoint_fst (zLine : ℂ)
    (k : (twoNodeFeeder zLine).SupplyPoint) : k.1.1 = 1 := by
  exact (show k.1.1 = 0 ∨ k.1.1 = 1 by omega).elim (fun h ↦ absurd h k.2.1) id

/-- Explicit supply-point witness `(1, a)` on `twoNodeFeeder`. -/
noncomputable def twoNodeFeederSupplyA (zLine : ℂ) : (twoNodeFeeder zLine).SupplyPoint :=
  ⟨(1, .a), by rw [twoNodeFeeder_root]; decide, by simp [twoNodeFeeder]⟩

theorem twoNodeFeeder_pathEdges_one (zLine : ℂ) :
    pathEdges (twoNodeFeeder zLine) 1 = {s((0 : Fin 2), 1)} := by
  have hadj : (twoNodeFeeder zLine).graph.Adj (twoNodeFeeder zLine).root 1 := by
    rw [twoNodeFeeder_graph, twoNodeFeeder_root, SimpleGraph.top_adj]; decide
  have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [twoNodeFeeder_root])
  rw [pathEdges_eq_of_isPath (twoNodeFeeder zLine) hp]; simp [twoNodeFeeder_root]

theorem twoNodeFeeder_resistanceMat_self_phase (zLine : ℂ)
    (k l : (twoNodeFeeder zLine).SupplyPoint) (hφ : k.1.2 = l.1.2) :
    resistanceMat (twoNodeFeeder zLine) k l = 2 * zLine.re := by
  rw [resistanceMat_self_phase (twoNodeFeeder zLine) hφ, twoNodeFeeder_supplyPoint_fst zLine k,
    twoNodeFeeder_supplyPoint_fst zLine l, commonPathImpedance_def, twoNodeFeeder_pathEdges_one]
  simp [twoNodeFeeder_edgePhases, twoNodeFeeder_impedance]

theorem twoNodeFeeder_reactanceMat_self_phase (zLine : ℂ)
    (k l : (twoNodeFeeder zLine).SupplyPoint) (hφ : k.1.2 = l.1.2) :
    reactanceMat (twoNodeFeeder zLine) k l = 2 * zLine.im := by
  rw [reactanceMat_self_phase (twoNodeFeeder zLine) hφ, twoNodeFeeder_supplyPoint_fst zLine k,
    twoNodeFeeder_supplyPoint_fst zLine l, commonPathImpedance_def, twoNodeFeeder_pathEdges_one]
  simp [twoNodeFeeder_edgePhases, twoNodeFeeder_impedance]

end Papers.arxiv_2207_12664
