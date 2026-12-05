module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yemi Ojo, Khaled Laib, and Ioannis Lestas, "On the synchronization of the Kuramoto-type model of
oscillators with lossy couplings", arXiv:2212.09634 (v1), https://arxiv.org/abs/2212.09634.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lossy Kuramoto Oscillator Network Model and Sine Representation

Core model definitions, graph orientation incidence matrices (on canonical
`SimpleGraph.EdgeOrientation`), active-power droop derivation, synchronization sets and manifolds,
and the trigonometric sine representation for the first-order Kuramoto-type oscillator network with
lossy couplings, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_09634.exists_unique_edge_of_adj`,
  `Papers.arxiv_2212_09634.incMatrix`,
  `Papers.arxiv_2212_09634.absIncMatrix`,
  `Papers.arxiv_2212_09634.absIncMatrix_apply_eq_simpleGraph_incMatrix`,
  `Papers.arxiv_2212_09634.absIncMatrix_eq_submatrix_simpleGraph_incMatrix`,
  `Papers.arxiv_2212_09634.incMatrix_transpose_mulVec_eq_zero_iff`
- `Papers.arxiv_2212_09634.LossyKuramotoNetwork`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.lossyWeight`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.losslessWeight`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.naturalFreq`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.activePower`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.droopControl_eq_rhs`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.couplingAmp`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.phaseShift`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.maxPhaseShift`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.rhs`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.auxField`
- `Papers.arxiv_2212_09634.LossyKuramotoNetwork.couplingTerm_eq_sine`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.rhs_eq_sine_repr`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.auxField_eq_sine_repr`
- `Papers.arxiv_2212_09634.IsFrequencySynchronized`,
  `Papers.arxiv_2212_09634.syncManifold`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.syncSet`,
  `Papers.arxiv_2212_09634.LossyKuramotoNetwork.mem_syncSet_iff`,
  `LossyKuramotoNetwork.mem_syncSet_iff_norm_incMatrix_transpose_mulVec_le`

## Source correspondence

- `arXiv:2212.09634v1`:
  - Section II and Section II-A: `SimpleGraph.EdgeOrientation`, `incMatrix`,
    `absIncMatrix`, `absIncMatrix_apply_eq_simpleGraph_incMatrix`,
    `absIncMatrix_eq_submatrix_simpleGraph_incMatrix`,
    `incMatrix_transpose_mulVec_const`, `incMatrix_transpose_mulVec_eq_zero_iff`.
  - Section II-B, Eq. (1), Eq. (2), Remark 1: `LossyKuramotoNetwork`,
    `LossyKuramotoNetwork.lossyWeight`, `LossyKuramotoNetwork.losslessWeight`,
    `LossyKuramotoNetwork.naturalFreq`, `LossyKuramotoNetwork.activePower`,
    `LossyKuramotoNetwork.droopControl_eq_rhs`, `LossyKuramotoNetwork.rhs`,
    `LossyKuramotoNetwork.auxField`.
  - Definition 1: `IsFrequencySynchronized`, `isFrequencySynchronized_const_of_rhs_eq_zero`.
  - Definition 2: `LossyKuramotoNetwork.maxPhaseShift`,
    `LossyKuramotoNetwork.syncSet`,
    `LossyKuramotoNetwork.mem_syncSet_iff_norm_incMatrix_transpose_mulVec_le`.
  - Eq. (3): `syncManifold`, `LossyKuramotoNetwork.rhs_add_const`,
    `LossyKuramotoNetwork.rhs_eq_zero_of_mem_syncManifold`.
  - Lemma 1, Eq. (4), Remark 3, Remark 4:
    `LossyKuramotoNetwork.couplingAmp`, `LossyKuramotoNetwork.phaseShift`,
    `LossyKuramotoNetwork.phaseShift_eq_arctan_weights`,
    `LossyKuramotoNetwork.phaseShift_antitone_susceptance`,
    `LossyKuramotoNetwork.couplingTerm_eq_sine`, `LossyKuramotoNetwork.rhs_eq_sine_repr`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2212_09634

/-! ### Graph orientations and incidence matrices -/

section EdgeOrientation

variable {V : Type*} {G : SimpleGraph V}

/-- Every adjacent pair `(i, j)` in `G` corresponds to a unique edge `e : G.edgeSet` directed
either from `i` to `j` or from `j` to `i` under `ori : G.EdgeOrientation`. -/
theorem exists_unique_edge_of_adj (ori : G.EdgeOrientation) {i j : V} (hij : G.Adj i j) :
    ∃! e : G.edgeSet, (ori.src e = i ∧ ori.dst e = j) ∨ (ori.src e = j ∧ ori.dst e = i) := by
  refine ⟨⟨s(i, j), hij⟩, ?_, fun e he ↦ ?_⟩
  · have hmk := ori.mk_eq ⟨s(i, j), hij⟩
    simpa [Sym2.eq_iff] using hmk
  · apply Subtype.ext
    rw [← ori.mk_eq e]
    simpa [Sym2.eq_iff] using he

/-- The oriented node-edge incidence matrix `B ∈ ℝ^{V × G.edgeSet}` associated with a canonical
`ori : G.EdgeOrientation`, with `B_{i, e} = 1` if `i = ori.src e`, `B_{i, e} = -1` if
`i = ori.dst e`, and `0` otherwise. -/
def incMatrix [DecidableEq V] (ori : G.EdgeOrientation) : Matrix V G.edgeSet ℝ :=
  Matrix.of fun i e ↦ if i = ori.src e then 1 else if i = ori.dst e then -1 else 0

lemma incMatrix_def [DecidableEq V] (ori : G.EdgeOrientation) :
    incMatrix ori =
      Matrix.of fun i e ↦ if i = ori.src e then 1 else if i = ori.dst e then -1 else 0 := by
  rfl

@[simp, grind =]
theorem incMatrix_apply [DecidableEq V] (ori : G.EdgeOrientation) (i : V) (e : G.edgeSet) :
    incMatrix ori i e = if i = ori.src e then 1 else if i = ori.dst e then -1 else 0 := by
  rfl

/-- The element-wise absolute value `|B| ∈ ℝ^{V × G.edgeSet}` of the oriented incidence matrix. -/
def absIncMatrix [DecidableEq V] (ori : G.EdgeOrientation) : Matrix V G.edgeSet ℝ :=
  Matrix.of fun i e ↦ |incMatrix ori i e|

lemma absIncMatrix_def [DecidableEq V] (ori : G.EdgeOrientation) :
    absIncMatrix ori = Matrix.of fun i e ↦ |incMatrix ori i e| := by
  rfl

@[simp, grind =]
theorem absIncMatrix_apply [DecidableEq V] (ori : G.EdgeOrientation) (i : V)
    (e : G.edgeSet) : absIncMatrix ori i e = |incMatrix ori i e| := by
  rfl

/-- Explicit indicator formula for `absIncMatrix`. -/
theorem absIncMatrix_apply_eq_ite [DecidableEq V] (ori : G.EdgeOrientation) (i : V)
    (e : G.edgeSet) :
    absIncMatrix ori i e = if i = ori.src e ∨ i = ori.dst e then 1 else 0 := by
  by_cases hs : i = ori.src e
  · simp [absIncMatrix_apply, incMatrix_apply, hs]
  · by_cases hd : i = ori.dst e
    · simp [absIncMatrix_apply, incMatrix_apply, hd, (ori.src_ne_dst e).symm]
    · simp [absIncMatrix_apply, incMatrix_apply, hs, hd]

/-- Compatibility with `SimpleGraph.incMatrix`: each edge column `e : G.edgeSet` of `absIncMatrix`
agrees with column `e.1` of `G.incMatrix ℝ`. -/
theorem absIncMatrix_apply_eq_simpleGraph_incMatrix [DecidableEq V] [DecidableRel G.Adj]
    (ori : G.EdgeOrientation) (i : V) (e : G.edgeSet) :
    absIncMatrix ori i e = G.incMatrix ℝ i e.1 := by
  rw [absIncMatrix_apply_eq_ite, SimpleGraph.incMatrix_apply']
  have hmem : e.1 ∈ G.incidenceSet i ↔ i = ori.src e ∨ i = ori.dst e := by
    simp [SimpleGraph.incidenceSet, e.2, ori.mem_iff]
  by_cases h : i = ori.src e ∨ i = ori.dst e
  · simp [h, hmem.mpr h]
  · simp [h, mt hmem.mp h]

/-- Matrix-level compatibility with `SimpleGraph.incMatrix`: `absIncMatrix ori` is the restriction
of `G.incMatrix ℝ : Matrix V (Sym2 V) ℝ` to `G.edgeSet`. -/
theorem absIncMatrix_eq_submatrix_simpleGraph_incMatrix [DecidableEq V] [DecidableRel G.Adj]
    (ori : G.EdgeOrientation) :
    absIncMatrix ori = (G.incMatrix ℝ).submatrix id Subtype.val := by
  ext i e
  exact absIncMatrix_apply_eq_simpleGraph_incMatrix ori i e

/-- Multiplying a vertex vector by `Bᵀ` gives edge differences `δ (ori.src e) - δ (ori.dst e)`. -/
theorem incMatrix_transpose_mulVec_apply [Fintype V] [DecidableEq V] (ori : G.EdgeOrientation)
    (δ : V → ℝ) (e : G.edgeSet) :
    ((incMatrix ori).transpose *ᵥ δ) e = δ (ori.src e) - δ (ori.dst e) := by
  have hsum :
      ((incMatrix ori).transpose *ᵥ δ) e =
        ∑ i : V, (if i = ori.src e then (1 : ℝ) else if i = ori.dst e then -1 else 0) * δ i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsum]
  calc
    ∑ i : V, (if i = ori.src e then (1 : ℝ) else if i = ori.dst e then -1 else 0) * δ i
        = ∑ i : V,
            ((if i = ori.src e then δ i else 0) + (if i = ori.dst e then -δ i else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hs : i = ori.src e
          · simp [hs, ori.src_ne_dst e]
          · by_cases hd : i = ori.dst e
            · simp [hd, (ori.src_ne_dst e).symm]
            · simp [hs, hd]
    _ = (∑ i : V, if i = ori.src e then δ i else 0) +
          ∑ i : V, if i = ori.dst e then -δ i else 0 := Finset.sum_add_distrib
    _ = δ (ori.src e) + -δ (ori.dst e) := by simp
    _ = δ (ori.src e) - δ (ori.dst e) := by ring

/-- Constant vectors lie in `ker Bᵀ`. -/
theorem incMatrix_transpose_mulVec_const [Fintype V] [DecidableEq V] (ori : G.EdgeOrientation)
    (c : ℝ) : (incMatrix ori).transpose *ᵥ (fun _ ↦ c) = 0 := by
  ext e
  simp [incMatrix_transpose_mulVec_apply]

/-- For a connected graph, `ker Bᵀ` consists precisely of constant vertex vectors. -/
theorem incMatrix_transpose_mulVec_eq_zero_iff [Fintype V] [DecidableEq V]
    (ori : G.EdgeOrientation) (hconn : G.Connected) (δ : V → ℝ) :
    (incMatrix ori).transpose *ᵥ δ = 0 ↔ ∀ i j : V, δ i = δ j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hedge : ∀ u v : V, G.Adj u v → δ u = δ v := fun u v huv ↦ by
      obtain ⟨e, he, _⟩ := exists_unique_edge_of_adj ori huv
      have he0 : δ (ori.src e) - δ (ori.dst e) = 0 := by
        have := congrFun h e
        simpa [incMatrix_transpose_mulVec_apply] using this
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sub_eq_zero.mp he0
      · exact (sub_eq_zero.mp he0).symm
    obtain ⟨w⟩ := hconn i j
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  · ext e
    simp [incMatrix_transpose_mulVec_apply, h (ori.src e) (ori.dst e)]

end EdgeOrientation

/-! ### Lossy Kuramoto oscillator network model -/

/-- A first-order Kuramoto-type oscillator network with lossy couplings on a connected finite
simple graph `G`. -/
structure LossyKuramotoNetwork (V : Type*) [Fintype V] where
  /-- The underlying interconnection graph. -/
  graph : SimpleGraph V
  /-- The interconnection graph is connected. -/
  connected : graph.Connected
  /-- Coupling conductance `G_{ij}` on each line. -/
  conductance : V → V → ℝ
  /-- Coupling conductances are symmetric (`G_{ij} = G_{ji}`). -/
  conductance_symm : ∀ i j, conductance i j = conductance j i
  /-- Coupling conductances are strictly positive on edges (`G_{ij} > 0`). -/
  conductance_pos : ∀ {i j}, graph.Adj i j → 0 < conductance i j
  /-- Coupling susceptance `B_{ij}` on each line. -/
  susceptance : V → V → ℝ
  /-- Coupling susceptances are symmetric (`B_{ij} = B_{ji}`). -/
  susceptance_symm : ∀ i j, susceptance i j = susceptance j i
  /-- Coupling susceptances are strictly positive on edges (`B_{ij} > 0`). -/
  susceptance_pos : ∀ {i j}, graph.Adj i j → 0 < susceptance i j
  /-- Internal oscillator voltage `V_i > 0` at each node. -/
  voltage : V → ℝ
  /-- Positivity of oscillator voltages. -/
  voltage_pos : ∀ i, 0 < voltage i
  /-- Desired active power injection `P^d_i > 0` at each node. -/
  powerSetpoint : V → ℝ
  /-- Positivity of desired power injections. -/
  powerSetpoint_pos : ∀ i, 0 < powerSetpoint i
  /-- Constant active power load `P_{L_i} > 0` at each node. -/
  powerLoad : V → ℝ
  /-- Positivity of constant power loads. -/
  powerLoad_pos : ∀ i, 0 < powerLoad i
  /-- Positive gain `k_{pi} > 0` at each node. -/
  gain : V → ℝ
  /-- Positivity of node gains. -/
  gain_pos : ∀ i, 0 < gain i

namespace LossyKuramotoNetwork

variable {V : Type*} [Fintype V]

/-- The finite set `N_i` of neighbours of node `i` in `net.graph`. -/
noncomputable def neighborFinset (net : LossyKuramotoNetwork V) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (net.graph.Adj i)

lemma neighborFinset_def (net : LossyKuramotoNetwork V) (i : V) :
    net.neighborFinset i =
      @Finset.filter V (net.graph.Adj i) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_neighborFinset (net : LossyKuramotoNetwork V) {i j : V} :
    j ∈ net.neighborFinset i ↔ net.graph.Adj i j := by
  classical
  simp [neighborFinset]

/-- The lossy coupling weight `a_{ij} = V_i V_j G_{ij}`. -/
def lossyWeight (net : LossyKuramotoNetwork V) (i j : V) : ℝ :=
  net.voltage i * net.voltage j * net.conductance i j

lemma lossyWeight_def (net : LossyKuramotoNetwork V) (i j : V) :
    net.lossyWeight i j = net.voltage i * net.voltage j * net.conductance i j := by
  rfl

/-- The lossless coupling weight `b_{ij} = V_i V_j B_{ij}`. -/
def losslessWeight (net : LossyKuramotoNetwork V) (i j : V) : ℝ :=
  net.voltage i * net.voltage j * net.susceptance i j

lemma losslessWeight_def (net : LossyKuramotoNetwork V) (i j : V) :
    net.losslessWeight i j = net.voltage i * net.voltage j * net.susceptance i j := by
  rfl

/-- Symmetry of lossy coupling weights (`a_{ij} = a_{ji}`). -/
theorem lossyWeight_symm (net : LossyKuramotoNetwork V) (i j : V) :
    net.lossyWeight i j = net.lossyWeight j i := by
  simp only [lossyWeight_def, net.conductance_symm i j]
  ring

/-- Symmetry of lossless coupling weights (`b_{ij} = b_{ji}`). -/
theorem losslessWeight_symm (net : LossyKuramotoNetwork V) (i j : V) :
    net.losslessWeight i j = net.losslessWeight j i := by
  simp only [losslessWeight_def, net.susceptance_symm i j]
  ring

/-- Positivity of lossy coupling weights along edges. -/
theorem lossyWeight_pos (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j) :
    0 < net.lossyWeight i j := by
  rw [lossyWeight_def]
  have hvi := net.voltage_pos i
  have hvj := net.voltage_pos j
  have hg := net.conductance_pos hij
  positivity

/-- Positivity of lossless coupling weights along edges. -/
theorem losslessWeight_pos (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j) :
    0 < net.losslessWeight i j := by
  rw [losslessWeight_def]
  have hvi := net.voltage_pos i
  have hvj := net.voltage_pos j
  have hb := net.susceptance_pos hij
  positivity

/-- The effective power injection (natural frequency)
`varpi_i = P^d_i - P_{L_i} - ∑_{j ∈ N_i} G_{ij} V_i^2`. -/
noncomputable def naturalFreq (net : LossyKuramotoNetwork V) (i : V) : ℝ :=
  net.powerSetpoint i - net.powerLoad i -
    ∑ j ∈ net.neighborFinset i, net.conductance i j * net.voltage i ^ 2

lemma naturalFreq_def (net : LossyKuramotoNetwork V) (i : V) :
    net.naturalFreq i = net.powerSetpoint i - net.powerLoad i -
      ∑ j ∈ net.neighborFinset i, net.conductance i j * net.voltage i ^ 2 := by
  rfl

/-- Overall active power injection at node `i`:
`P_i(δ) = P_{L_i} + ∑_{j ∈ N_i} (G_{ij} V_i^2 - G_{ij} V_i V_j cos(δ_i - δ_j) +
B_{ij} V_i V_j sin(δ_i - δ_j))`. -/
noncomputable def activePower (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) : ℝ :=
  net.powerLoad i +
    ∑ j ∈ net.neighborFinset i,
      (net.conductance i j * net.voltage i ^ 2 -
        net.conductance i j * net.voltage i * net.voltage j * Real.cos (δ i - δ j) +
        net.susceptance i j * net.voltage i * net.voltage j * Real.sin (δ i - δ j))

lemma activePower_def (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) :
    net.activePower δ i = net.powerLoad i +
      ∑ j ∈ net.neighborFinset i,
        (net.conductance i j * net.voltage i ^ 2 -
          net.conductance i j * net.voltage i * net.voltage j * Real.cos (δ i - δ j) +
          net.susceptance i j * net.voltage i * net.voltage j * Real.sin (δ i - δ j)) := by
  rfl

/-- The combined coupling amplitude `√(a_{ij}^2 + b_{ij}^2)`. -/
noncomputable def couplingAmp (net : LossyKuramotoNetwork V) (i j : V) : ℝ :=
  Real.sqrt (net.lossyWeight i j ^ 2 + net.losslessWeight i j ^ 2)

lemma couplingAmp_def (net : LossyKuramotoNetwork V) (i j : V) :
    net.couplingAmp i j = Real.sqrt (net.lossyWeight i j ^ 2 + net.losslessWeight i j ^ 2) := by
  rfl

/-- Symmetry of coupling amplitudes. -/
theorem couplingAmp_symm (net : LossyKuramotoNetwork V) (i j : V) :
    net.couplingAmp i j = net.couplingAmp j i := by
  simp only [couplingAmp_def, net.lossyWeight_symm i j, net.losslessWeight_symm i j]

/-- Positivity of coupling amplitudes along edges. -/
theorem couplingAmp_pos (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j) :
    0 < net.couplingAmp i j := by
  rw [couplingAmp_def]
  have ha := net.lossyWeight_pos hij
  have hb := net.losslessWeight_pos hij
  positivity

/-- The edge phase shift `ψ_{ij} = arctan(G_{ij} / B_{ij})`. -/
noncomputable def phaseShift (net : LossyKuramotoNetwork V) (i j : V) : ℝ :=
  Real.arctan (net.conductance i j / net.susceptance i j)

lemma phaseShift_def (net : LossyKuramotoNetwork V) (i j : V) :
    net.phaseShift i j = Real.arctan (net.conductance i j / net.susceptance i j) := by
  rfl

/-- Symmetry of edge phase shifts (`ψ_{ij} = ψ_{ji}`). -/
theorem phaseShift_symm (net : LossyKuramotoNetwork V) (i j : V) :
    net.phaseShift i j = net.phaseShift j i := by
  simp only [phaseShift_def, net.conductance_symm i j, net.susceptance_symm i j]

/-- Along any pair of vertices, `ψ_{ij} = arctan(a_{ij} / b_{ij})`. -/
theorem phaseShift_eq_arctan_weights (net : LossyKuramotoNetwork V) {i j : V} :
    net.phaseShift i j = Real.arctan (net.lossyWeight i j / net.losslessWeight i j) := by
  rw [phaseShift_def, lossyWeight_def, losslessWeight_def]
  have hv : net.voltage i * net.voltage j ≠ 0 :=
    mul_ne_zero (net.voltage_pos i).ne' (net.voltage_pos j).ne'
  rw [mul_div_mul_left _ _ hv]

/-- Along any edge, `0 < ψ_{ij}`. -/
theorem phaseShift_pos (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j) :
    0 < net.phaseShift i j := by
  rw [phaseShift_def, Real.arctan_pos]
  exact div_pos (net.conductance_pos hij) (net.susceptance_pos hij)

/-- Every edge phase shift satisfies `ψ_{ij} < π / 2`. -/
theorem phaseShift_lt_pi_div_two (net : LossyKuramotoNetwork V) (i j : V) :
    net.phaseShift i j < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

/-- Increasing line susceptance for fixed positive conductance strictly decreases the phase shift
`arctan(G / B)`. -/
theorem phaseShift_antitone_susceptance {G B₁ B₂ : ℝ} (hG : 0 < G) (hB₁ : 0 < B₁)
    (hB : B₁ < B₂) : Real.arctan (G / B₂) < Real.arctan (G / B₁) :=
  Real.arctan_strictMono (div_lt_div_of_pos_left hG hB₁ hB)

/-- Cosine of the edge phase shift expressed in terms of coupling weights. -/
theorem cos_phaseShift (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j) :
    Real.cos (net.phaseShift i j) = net.losslessWeight i j / net.couplingAmp i j := by
  rw [net.phaseShift_eq_arctan_weights, Real.cos_arctan, couplingAmp_def]
  set a := net.lossyWeight i j
  set b := net.losslessWeight i j
  have hb : 0 < b := net.losslessWeight_pos hij
  have h1 : 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 := by
    field_simp [hb.ne']
    ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  field_simp [hb.ne']

/-- Sine of the edge phase shift expressed in terms of coupling weights. -/
theorem sin_phaseShift (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j) :
    Real.sin (net.phaseShift i j) = net.lossyWeight i j / net.couplingAmp i j := by
  rw [net.phaseShift_eq_arctan_weights, Real.sin_arctan, couplingAmp_def]
  set a := net.lossyWeight i j
  set b := net.losslessWeight i j
  have hb : 0 < b := net.losslessWeight_pos hij
  have h1 : 1 + (a / b) ^ 2 = (a ^ 2 + b ^ 2) / b ^ 2 := by
    field_simp [hb.ne']
    ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  field_simp [hb.ne']

/-- The finite set of ordered adjacent pairs in `net.graph`. -/
noncomputable def adjPairs (net : LossyKuramotoNetwork V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p : V × V ↦ net.graph.Adj p.1 p.2)

@[simp, grind =]
theorem mem_adjPairs (net : LossyKuramotoNetwork V) {p : V × V} :
    p ∈ net.adjPairs ↔ net.graph.Adj p.1 p.2 := by
  classical
  simp [adjPairs]

/-- The maximum phase shift `ψ_max = max_{(i, j) ∈ E} ψ_{ij}` over all edges, defaulting to `0`
on a one-vertex edgeless network. -/
noncomputable def maxPhaseShift (net : LossyKuramotoNetwork V) : ℝ :=
  if h : net.adjPairs.Nonempty then
    net.adjPairs.sup' h (fun p ↦ net.phaseShift p.1 p.2)
  else 0

lemma maxPhaseShift_def (net : LossyKuramotoNetwork V) :
    net.maxPhaseShift =
      if h : net.adjPairs.Nonempty then
        net.adjPairs.sup' h (fun p ↦ net.phaseShift p.1 p.2)
      else 0 := by
  rfl

/-- Every edge phase shift is bounded above by `maxPhaseShift`. -/
theorem phaseShift_le_maxPhaseShift (net : LossyKuramotoNetwork V) {i j : V}
    (hij : net.graph.Adj i j) : net.phaseShift i j ≤ net.maxPhaseShift := by
  have hmem : (i, j) ∈ net.adjPairs := (net.mem_adjPairs).mpr hij
  have hne : net.adjPairs.Nonempty := ⟨(i, j), hmem⟩
  rw [maxPhaseShift_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (f := fun p : V × V ↦ net.phaseShift p.1 p.2) hmem

/-- `maxPhaseShift` is nonnegative. -/
theorem maxPhaseShift_nonneg (net : LossyKuramotoNetwork V) : 0 ≤ net.maxPhaseShift := by
  rw [maxPhaseShift_def]
  split_ifs with hne
  · obtain ⟨⟨i, j⟩, hmem⟩ := hne
    have hpos : 0 < net.phaseShift i j := net.phaseShift_pos ((net.mem_adjPairs).mp hmem)
    exact le_trans hpos.le (Finset.le_sup' (f := fun p : V × V ↦ net.phaseShift p.1 p.2) hmem)
  · exact le_rfl

/-- `maxPhaseShift` is strictly less than `π / 2`. -/
theorem maxPhaseShift_lt_pi_div_two (net : LossyKuramotoNetwork V) :
    net.maxPhaseShift < Real.pi / 2 := by
  rw [maxPhaseShift_def]
  split_ifs with hne
  · exact (Finset.sup'_lt_iff hne).mpr fun p _ ↦ net.phaseShift_lt_pi_div_two p.1 p.2
  · positivity

/-- On any network with at least two vertices, `maxPhaseShift` is strictly positive. -/
theorem maxPhaseShift_pos (net : LossyKuramotoNetwork V) [Nontrivial V] :
    0 < net.maxPhaseShift := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := net.connected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ x _ hadj _ =>
    exact lt_of_lt_of_le (net.phaseShift_pos hadj) (net.phaseShift_le_maxPhaseShift hadj)

/-! ### Vector field, droop equivalence, and sine representation -/

/-- The auxiliary nonlinear map
`H_i(δ) = -varpi_i + ∑_{j ∈ N_i} (b_{ij} sin(δ_i - δ_j) - a_{ij} cos(δ_i - δ_j))`,
satisfying `net.rhs δ i = -net.gain i * net.auxField δ i`. -/
noncomputable def auxField (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) : ℝ :=
  -net.naturalFreq i +
    ∑ j ∈ net.neighborFinset i,
      (net.losslessWeight i j * Real.sin (δ i - δ j) -
        net.lossyWeight i j * Real.cos (δ i - δ j))

lemma auxField_def (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) :
    net.auxField δ i = -net.naturalFreq i +
      ∑ j ∈ net.neighborFinset i,
        (net.losslessWeight i j * Real.sin (δ i - δ j) -
          net.lossyWeight i j * Real.cos (δ i - δ j)) := by
  rfl

/-- The vector field of the lossy Kuramoto-type oscillator network:
`dot δ_i = k_{pi} varpi_i - k_{pi} ∑_{j ∈ N_i} (b_{ij} sin(δ_i - δ_j) - a_{ij} cos(δ_i - δ_j))`. -/
noncomputable def rhs (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) : ℝ :=
  net.gain i * net.naturalFreq i -
    net.gain i * ∑ j ∈ net.neighborFinset i,
      (net.losslessWeight i j * Real.sin (δ i - δ j) -
        net.lossyWeight i j * Real.cos (δ i - δ j))

lemma rhs_def (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) :
    net.rhs δ i = net.gain i * net.naturalFreq i -
      net.gain i * ∑ j ∈ net.neighborFinset i,
        (net.losslessWeight i j * Real.sin (δ i - δ j) -
          net.lossyWeight i j * Real.cos (δ i - δ j)) := by
  rfl

/-- Proportional frequency droop law `-k_{pi} (P_i(δ) - P^d_i)` equals `net.rhs δ i`. -/
theorem droopControl_eq_rhs (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) :
    -net.gain i * (net.activePower δ i - net.powerSetpoint i) = net.rhs δ i := by
  rw [activePower_def, rhs_def, naturalFreq_def]
  have hsum :
      ∑ j ∈ net.neighborFinset i,
          (net.conductance i j * net.voltage i ^ 2 -
            net.conductance i j * net.voltage i * net.voltage j * Real.cos (δ i - δ j) +
            net.susceptance i j * net.voltage i * net.voltage j * Real.sin (δ i - δ j)) =
        (∑ j ∈ net.neighborFinset i, net.conductance i j * net.voltage i ^ 2) +
          ∑ j ∈ net.neighborFinset i,
            (net.losslessWeight i j * Real.sin (δ i - δ j) -
              net.lossyWeight i j * Real.cos (δ i - δ j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [losslessWeight_def, lossyWeight_def]
    ring
  rw [hsum]
  ring

/-- Exact relation between `rhs` and `auxField`. -/
theorem rhs_eq_neg_gain_mul_auxField (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) :
    net.rhs δ i = -net.gain i * net.auxField δ i := by
  rw [rhs_def, auxField_def]
  ring

/-- Edgewise algebraic sine representation:
`b_{ij} sin θ - a_{ij} cos θ = √(a_{ij}^2 + b_{ij}^2) sin(θ - ψ_{ij})`. -/
theorem couplingTerm_eq_sine (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j)
    (θ : ℝ) :
    net.losslessWeight i j * Real.sin θ - net.lossyWeight i j * Real.cos θ =
      net.couplingAmp i j * Real.sin (θ - net.phaseShift i j) := by
  have hamp : net.couplingAmp i j ≠ 0 := (net.couplingAmp_pos hij).ne'
  rw [Real.sin_sub, net.cos_phaseShift hij, net.sin_phaseShift hij]
  field_simp [hamp]

/-- Sine representation of `auxField`. -/
theorem auxField_eq_sine_repr (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) :
    net.auxField δ i = -net.naturalFreq i +
      ∑ j ∈ net.neighborFinset i,
        net.couplingAmp i j * Real.sin (δ i - δ j - net.phaseShift i j) := by
  rw [auxField_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact net.couplingTerm_eq_sine ((net.mem_neighborFinset).mp hj) (δ i - δ j)

/-- Sine representation of the lossy Kuramoto vector field:
`rhs_i(δ) = k_{pi} varpi_i - k_{pi} ∑_{j ∈ N_i} √(a_{ij}^2 + b_{ij}^2) sin(δ_i - δ_j - ψ_{ij})`. -/
theorem rhs_eq_sine_repr (net : LossyKuramotoNetwork V) (δ : V → ℝ) (i : V) :
    net.rhs δ i = net.gain i * net.naturalFreq i -
      net.gain i * ∑ j ∈ net.neighborFinset i,
        net.couplingAmp i j * Real.sin (δ i - δ j - net.phaseShift i j) := by
  rw [rhs_def]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact net.couplingTerm_eq_sine ((net.mem_neighborFinset).mp hj) (δ i - δ j)

/-- Edgewise cosine representation (used for Jacobian entries):
`b_{ij} cos θ + a_{ij} sin θ = √(a_{ij}^2 + b_{ij}^2) cos(θ - ψ_{ij})`. -/
theorem couplingDerivTerm_eq_cos (net : LossyKuramotoNetwork V) {i j : V} (hij : net.graph.Adj i j)
    (θ : ℝ) :
    net.losslessWeight i j * Real.cos θ + net.lossyWeight i j * Real.sin θ =
      net.couplingAmp i j * Real.cos (θ - net.phaseShift i j) := by
  have hamp : net.couplingAmp i j ≠ 0 := (net.couplingAmp_pos hij).ne'
  rw [Real.cos_sub, net.cos_phaseShift hij, net.sin_phaseShift hij]
  field_simp [hamp]

/-! ### Synchronization sets, manifolds, and shift invariance -/

/-- The closed synchronization set `C(γ) = {δ | ∀ (i, j) ∈ E, |δ_i - δ_j| ≤ γ}`. -/
def syncSet (net : LossyKuramotoNetwork V) (γ : ℝ) : Set (V → ℝ) :=
  {δ : V → ℝ | ∀ i j, net.graph.Adj i j → |δ i - δ j| ≤ γ}

lemma syncSet_def (net : LossyKuramotoNetwork V) (γ : ℝ) :
    net.syncSet γ = {δ : V → ℝ | ∀ i j, net.graph.Adj i j → |δ i - δ j| ≤ γ} := by
  rfl

@[simp, grind =]
theorem mem_syncSet_iff (net : LossyKuramotoNetwork V) {γ : ℝ} {δ : V → ℝ} :
    δ ∈ net.syncSet γ ↔ ∀ i j, net.graph.Adj i j → |δ i - δ j| ≤ γ := by
  rfl

/-- Equivalence between `syncSet` and the incidence-matrix infinity-norm constraint
`‖Bᵀ δ‖ ≤ γ`. -/
theorem mem_syncSet_iff_norm_incMatrix_transpose_mulVec_le [DecidableEq V]
    (net : LossyKuramotoNetwork V) [DecidableRel net.graph.Adj]
    (ori : net.graph.EdgeOrientation) {γ : ℝ} (hγ : 0 ≤ γ) (δ : V → ℝ) :
    δ ∈ net.syncSet γ ↔ ‖(incMatrix ori).transpose *ᵥ δ‖ ≤ γ := by
  rw [pi_norm_le_iff_of_nonneg hγ]
  refine ⟨fun h e ↦ ?_, fun h i j hij ↦ ?_⟩
  · rw [incMatrix_transpose_mulVec_apply, Real.norm_eq_abs]
    exact h (ori.src e) (ori.dst e) (ori.adj_src_dst e)
  · obtain ⟨e, he, _⟩ := exists_unique_edge_of_adj ori hij
    have hele : |δ (ori.src e) - δ (ori.dst e)| ≤ γ := by
      simpa [incMatrix_transpose_mulVec_apply, Real.norm_eq_abs] using h e
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hele
    · rwa [abs_sub_comm]

/-- Shift invariance of `auxField` under uniform phase translations `δ ↦ δ + c · 1`. -/
theorem auxField_add_const (net : LossyKuramotoNetwork V) (δ : V → ℝ) (c : ℝ) :
    net.auxField (δ + fun _ ↦ c) = net.auxField δ := by
  ext i
  simp only [auxField_def, Pi.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Shift invariance of `rhs` under uniform phase translations `δ ↦ δ + c · 1`. -/
theorem rhs_add_const (net : LossyKuramotoNetwork V) (δ : V → ℝ) (c : ℝ) :
    net.rhs (δ + fun _ ↦ c) = net.rhs δ := by
  ext i
  rw [net.rhs_eq_neg_gain_mul_auxField, net.rhs_eq_neg_gain_mul_auxField,
    congrFun (net.auxField_add_const δ c) i]

/-- Shift invariance of `syncSet` under uniform phase translations `δ ↦ δ + c · 1`. -/
theorem add_const_mem_syncSet_iff (net : LossyKuramotoNetwork V) {γ : ℝ} (δ : V → ℝ) (c : ℝ) :
    (δ + fun _ ↦ c) ∈ net.syncSet γ ↔ δ ∈ net.syncSet γ := by
  simp only [mem_syncSet_iff, Pi.add_apply, add_sub_add_right_eq_sub]

end LossyKuramotoNetwork

/-- The lifted synchronization manifold `Y_{δ*} = {δ* + c · 1 | c ∈ ℝ}` in `V → ℝ`. -/
def syncManifold {V : Type*} (δStar : V → ℝ) : Set (V → ℝ) :=
  {δ : V → ℝ | ∃ c : ℝ, δ = δStar + fun _ ↦ c}

lemma syncManifold_def {V : Type*} (δStar : V → ℝ) :
    syncManifold δStar = {δ : V → ℝ | ∃ c : ℝ, δ = δStar + fun _ ↦ c} := by
  rfl

@[simp, grind =]
theorem mem_syncManifold_iff {V : Type*} {δStar δ : V → ℝ} :
    δ ∈ syncManifold δStar ↔ ∃ c : ℝ, δ = δStar + fun _ ↦ c := by
  rfl

/-- Every point on the synchronization manifold of an equilibrium is itself an equilibrium. -/
theorem LossyKuramotoNetwork.rhs_eq_zero_of_mem_syncManifold {V : Type*} [Fintype V]
    (net : LossyKuramotoNetwork V) {δStar δ : V → ℝ} (heq : net.rhs δStar = 0)
    (hmem : δ ∈ syncManifold δStar) : net.rhs δ = 0 := by
  rw [mem_syncManifold_iff] at hmem
  obtain ⟨c, rfl⟩ := hmem
  rwa [net.rhs_add_const]

/-- Frequency synchronization of an oscillator trajectory `δ : ℝ → V → ℝ`: there exists a
constant synchronous frequency deviation `ω_syn` such that `dot δ(t) = ω_syn · 1` for all `t`. -/
def IsFrequencySynchronized {V : Type*} (δ : ℝ → V → ℝ) : Prop :=
  ∃ ω_syn : ℝ, ∀ t : ℝ, HasDerivAt δ (fun _ ↦ ω_syn) t

lemma isFrequencySynchronized_def {V : Type*} (δ : ℝ → V → ℝ) :
    IsFrequencySynchronized δ = (∃ ω_syn : ℝ, ∀ t : ℝ, HasDerivAt δ (fun _ ↦ ω_syn) t) := by
  rfl

@[simp, grind =]
theorem isFrequencySynchronized_iff {V : Type*} {δ : ℝ → V → ℝ} :
    IsFrequencySynchronized δ ↔ ∃ ω_syn : ℝ, ∀ t : ℝ, HasDerivAt δ (fun _ ↦ ω_syn) t := by
  rfl

/-- Any equilibrium `δ*` generates a constant trajectory that is frequency synchronized with
synchronous frequency deviation `0` and satisfies the lossy Kuramoto ODE. -/
theorem isFrequencySynchronized_const_of_rhs_eq_zero {V : Type*} [Fintype V]
    (net : LossyKuramotoNetwork V) {δStar : V → ℝ} (heq : net.rhs δStar = 0) :
    IsFrequencySynchronized (fun _ : ℝ ↦ δStar) ∧
      ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ δStar) (net.rhs δStar) t := by
  rw [isFrequencySynchronized_iff]
  refine ⟨⟨0, fun t ↦ hasDerivAt_const t δStar⟩, fun t ↦ ?_⟩
  rw [heq]
  exact hasDerivAt_const t δStar

end Papers.arxiv_2212_09634
