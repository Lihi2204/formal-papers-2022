module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Basic.Complex.BigOperators

/-!
# AC Power Grid Network, Admittance Laplacian, and Bus State Space

Subvector and submatrix index-restriction notation, steady-state alternating-current (AC) power
network topology, conductance and susceptance Laplacians, complex admittance matrix, bus
voltage-angle state space, slack-bus angle gauge, and complex bus voltage phasors from Section 1
and Section 2 of Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe He, *Optimal Demand
Shut-offs of AC Microgrid using AO-SBQP Method* (`arXiv:2211.06135`,
`ifacconf.tex`).

## Main declarations

- **Subvector and submatrix restriction notation**:
  - `Papers.«arxiv-2211.06135».restrictVec`,
    `Papers.«arxiv-2211.06135».restrictVecLinearMap`,
    `Papers.«arxiv-2211.06135».sum_restrictVec`,
    `Papers.«arxiv-2211.06135».card_restrictIndex`.
  - `Papers.«arxiv-2211.06135».restrictMat`,
    `Papers.«arxiv-2211.06135».restrictMatLinearMap`,
    `Papers.«arxiv-2211.06135».sum_restrictMat`,
    `Papers.«arxiv-2211.06135».card_restrictMatIndex`.
- **AC power network and complex admittance Laplacian**:
  - `Papers.«arxiv-2211.06135».ACPowerNetwork`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.neighbors`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.IsLineSupported`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.IsSymmetricNetwork`.
  - `Papers.«arxiv-2211.06135».ACPowerNetwork.condLaplacian`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.suscLaplacian`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.admittanceMatrix`.
  - `Papers.«arxiv-2211.06135».admittanceMatrix_eq_zero_of_not_mem_lines`,
    `Papers.«arxiv-2211.06135».sum_condLaplacian_row_eq_zero`,
    `Papers.«arxiv-2211.06135».sum_suscLaplacian_row_eq_zero`,
    `Papers.«arxiv-2211.06135».admittanceMatrix_mulVec_one_eq_zero`,
    `Papers.«arxiv-2211.06135».isSymm_condLaplacian`,
    `Papers.«arxiv-2211.06135».isSymm_suscLaplacian`,
    `Papers.«arxiv-2211.06135».isSymm_admittanceMatrix`.
- **Bus state space, slack reference bus, and complex voltage phasors**:
  - `Papers.«arxiv-2211.06135».ACBusState`,
    `Papers.«arxiv-2211.06135».acBusStateHomeomorph`,
    `Papers.«arxiv-2211.06135».isCompact_acBusStateBox`,
    `Papers.«arxiv-2211.06135».acBusStateEquiv`,
    `Papers.«arxiv-2211.06135».card_stateIndex`.
  - `Papers.«arxiv-2211.06135».ACBusState.IsSlackFixed`,
    `Papers.«arxiv-2211.06135».ACBusState.angleDiff`,
    `Papers.«arxiv-2211.06135».ACBusState.shiftAngle`,
    `Papers.«arxiv-2211.06135».ACBusState.busPhasor`.

## Source correspondence

- Section 1 (`\label{sec: introduction}`, line 176): subvector $[a_i]_{i \in \mathcal{C}}$ and
  submatrix $[A_{i,j}]_{(i,j) \in \mathcal{S}}$ index restrictions (`restrictVec`, `restrictMat`,
  `card_restrictIndex`, `card_restrictMatIndex`).
- Section 2 (`\label{sec: power system}`, lines 180–205): network tuple
  $(\mathcal{N}, \mathcal{L}, G + \mathfrak{i}B)$, off-diagonal sparsity off $\mathcal{L}$, and
  generator and demand bus subsets $\mathcal{G}, \mathcal{D}$ (`ACPowerNetwork`,
  `ACPowerNetwork.condLaplacian`, `ACPowerNetwork.suscLaplacian`,
  `ACPowerNetwork.admittanceMatrix`, `admittanceMatrix_eq_zero_of_not_mem_lines`).
- Section 2 (`\label{sec: power system}`, lines 214–228) and Section 3 (`\label{sec:model}`,
  line 343): bus voltage-angle state $x \in \mathbb{R}^{2|\mathcal{N}|}$ and slack-bus reference
  $\theta_1 = 0, v_1 = \mathrm{const}$ (`ACBusState`, `acBusStateEquiv`, `card_stateIndex`,
  `ACBusState.IsSlackFixed`, `ACBusState.shiftAngle`, `ACBusState.busPhasor`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2211_06135

/-! ### 1. Subvector and Submatrix Restriction Notation -/

section Notation

/-- Restriction $[a_i]_{i \in C}$ of a vector $a : V \to \mathbb{R}$ to a finite index subset
$C \subseteq V$. -/
def restrictVec {V : Type*} (C : Finset V) (a : V → ℝ) : C → ℝ :=
  fun i ↦ a i.1

lemma restrictVec_def {V : Type*} (C : Finset V) (a : V → ℝ) :
    restrictVec C a = fun i ↦ a i.1 := rfl

@[simp, grind =]
lemma restrictVec_apply {V : Type*} (C : Finset V) (a : V → ℝ) (i : C) :
    restrictVec C a i = a i.1 := rfl

@[simp]
lemma restrictVec_zero {V : Type*} (C : Finset V) :
    restrictVec C (0 : V → ℝ) = 0 := rfl

@[simp]
lemma restrictVec_add {V : Type*} (C : Finset V) (a b : V → ℝ) :
    restrictVec C (a + b) = restrictVec C a + restrictVec C b := rfl

@[simp]
lemma restrictVec_sub {V : Type*} (C : Finset V) (a b : V → ℝ) :
    restrictVec C (a - b) = restrictVec C a - restrictVec C b := rfl

@[simp]
lemma restrictVec_neg {V : Type*} (C : Finset V) (a : V → ℝ) :
    restrictVec C (-a) = -restrictVec C a := rfl

@[simp]
lemma restrictVec_smul {V : Type*} (C : Finset V) (c : ℝ) (a : V → ℝ) :
    restrictVec C (c • a) = c • restrictVec C a := rfl

/-- Linear map sending $a : V \to \mathbb{R}$ to its subvector restriction on $C$. -/
def restrictVecLinearMap {V : Type*} (C : Finset V) : (V → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun := restrictVec C
  map_add' := restrictVec_add C
  map_smul' := restrictVec_smul C

@[simp, grind =]
lemma restrictVecLinearMap_apply {V : Type*} (C : Finset V) (a : V → ℝ) :
    restrictVecLinearMap C a = restrictVec C a := rfl

/-- Summing a restricted vector over the subtype $C$ equals summing over $i \in C$. -/
theorem sum_restrictVec {V : Type*} (C : Finset V) (a : V → ℝ) :
    ∑ i : C, restrictVec C a i = ∑ i ∈ C, a i :=
  Finset.sum_coe_sort C a

/-- The index cardinality of a restricted subvector over $C$ equals $|C|$. -/
theorem card_restrictIndex {V : Type*} (C : Finset V) :
    Fintype.card C = C.card :=
  Fintype.card_coe C

/-- Restriction $[A_{i,j}]_{(i,j) \in S}$ of a matrix $A : \mathrm{Matrix}\,V\,W\,\mathbb{R}$ to a
finite index subset $S \subseteq V \times W$. -/
def restrictMat {V W : Type*} (S : Finset (V × W)) (A : Matrix V W ℝ) : S → ℝ :=
  fun p ↦ A p.1.1 p.1.2

lemma restrictMat_def {V W : Type*} (S : Finset (V × W)) (A : Matrix V W ℝ) :
    restrictMat S A = fun p ↦ A p.1.1 p.1.2 := rfl

@[simp, grind =]
lemma restrictMat_apply {V W : Type*} (S : Finset (V × W)) (A : Matrix V W ℝ) (p : S) :
    restrictMat S A p = A p.1.1 p.1.2 := rfl

@[simp]
lemma restrictMat_zero {V W : Type*} (S : Finset (V × W)) :
    restrictMat S (0 : Matrix V W ℝ) = 0 := rfl

@[simp]
lemma restrictMat_add {V W : Type*} (S : Finset (V × W)) (A B : Matrix V W ℝ) :
    restrictMat S (A + B) = restrictMat S A + restrictMat S B := rfl

@[simp]
lemma restrictMat_sub {V W : Type*} (S : Finset (V × W)) (A B : Matrix V W ℝ) :
    restrictMat S (A - B) = restrictMat S A - restrictMat S B := rfl

@[simp]
lemma restrictMat_neg {V W : Type*} (S : Finset (V × W)) (A : Matrix V W ℝ) :
    restrictMat S (-A) = -restrictMat S A := rfl

@[simp]
lemma restrictMat_smul {V W : Type*} (S : Finset (V × W)) (c : ℝ) (A : Matrix V W ℝ) :
    restrictMat S (c • A) = c • restrictMat S A := rfl

/-- Linear map sending a matrix $A$ to its entry vector restricted to $S \subseteq V \times W$. -/
def restrictMatLinearMap {V W : Type*} (S : Finset (V × W)) : Matrix V W ℝ →ₗ[ℝ] (S → ℝ) where
  toFun := restrictMat S
  map_add' := restrictMat_add S
  map_smul' := restrictMat_smul S

@[simp, grind =]
lemma restrictMatLinearMap_apply {V W : Type*} (S : Finset (V × W)) (A : Matrix V W ℝ) :
    restrictMatLinearMap S A = restrictMat S A := rfl

/-- Summing a restricted matrix over $S$ equals summing $A_{p_1, p_2}$ over $p \in S$. -/
theorem sum_restrictMat {V W : Type*} (S : Finset (V × W)) (A : Matrix V W ℝ) :
    ∑ p : S, restrictMat S A p = ∑ p ∈ S, A p.1 p.2 :=
  Finset.sum_coe_sort S fun p ↦ A p.1 p.2

/-- The index cardinality of a restricted matrix entry vector over $S$ equals $|S|$. -/
theorem card_restrictMatIndex {V W : Type*} (S : Finset (V × W)) :
    Fintype.card S = S.card :=
  Fintype.card_coe S

end Notation

/-! ### 2. AC Power Network and Complex Admittance Laplacian -/

/-- Steady-state AC power network over bus index type `V`, carrying directed transmission lines,
branch conductance and susceptance matrices, generator buses, and demand buses. -/
@[ext]
structure ACPowerNetwork (V : Type*) where
  /-- Set $\mathcal{L} \subseteq V \times V$ of directed transmission lines. -/
  lines : Finset (V × V)
  /-- Branch conductance matrix $g_{k,l}$. -/
  cond : Matrix V V ℝ
  /-- Branch susceptance matrix $b_{k,l}$. -/
  susc : Matrix V V ℝ
  /-- Subset $\mathcal{G} \subseteq V$ of generator buses. -/
  genBuses : Finset V
  /-- Subset $\mathcal{D} \subseteq V$ of demand buses. -/
  demBuses : Finset V

section Admittance

/-- Neighbor set $\mathcal{N}_k = \{l \in V \mid (k, l) \in \mathcal{L}\}$ of bus $k$. -/
def ACPowerNetwork.neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) : Finset V :=
  Finset.univ.filter fun l ↦ (k, l) ∈ net.lines

lemma neighbors_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    net.neighbors k = Finset.univ.filter fun l ↦ (k, l) ∈ net.lines := rfl

@[simp, grind =]
lemma mem_neighbors_iff {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k l : V) :
    l ∈ net.neighbors k ↔ (k, l) ∈ net.lines := by
  simp [neighbors_def]

/-- Off-diagonal branch conductances and susceptances vanish outside the transmission-line set
`net.lines`. -/
def ACPowerNetwork.IsLineSupported {V : Type*} (net : ACPowerNetwork V) : Prop :=
  ∀ k l, k ≠ l → (k, l) ∉ net.lines → net.cond k l = 0 ∧ net.susc k l = 0

lemma isLineSupported_def {V : Type*} (net : ACPowerNetwork V) :
    net.IsLineSupported =
      ∀ k l, k ≠ l → (k, l) ∉ net.lines → net.cond k l = 0 ∧ net.susc k l = 0 := rfl

@[simp, grind =]
lemma isLineSupported_iff {V : Type*} (net : ACPowerNetwork V) :
    net.IsLineSupported ↔
      ∀ k l, k ≠ l → (k, l) ∉ net.lines → net.cond k l = 0 ∧ net.susc k l = 0 := Iff.rfl

/-- Undirected symmetry of a power network: reversal-closed line set together with symmetric
conductance and susceptance matrices. -/
def ACPowerNetwork.IsSymmetricNetwork {V : Type*} (net : ACPowerNetwork V) : Prop :=
  (∀ k l, (k, l) ∈ net.lines ↔ (l, k) ∈ net.lines) ∧ net.cond.IsSymm ∧ net.susc.IsSymm

lemma isSymmetricNetwork_def {V : Type*} (net : ACPowerNetwork V) :
    net.IsSymmetricNetwork =
      ((∀ k l, (k, l) ∈ net.lines ↔ (l, k) ∈ net.lines) ∧
        net.cond.IsSymm ∧ net.susc.IsSymm) := rfl

@[simp, grind =]
lemma isSymmetricNetwork_iff {V : Type*} (net : ACPowerNetwork V) :
    net.IsSymmetricNetwork ↔
      (∀ k l, (k, l) ∈ net.lines ↔ (l, k) ∈ net.lines) ∧
        net.cond.IsSymm ∧ net.susc.IsSymm := Iff.rfl

/-- Real conductance Laplacian $G \in \mathbb{R}^{V \times V}$ with diagonal
$G_{k,k} = \sum_{i \neq k} g_{k,i}$ and off-diagonal $G_{k,l} = -g_{k,l}$. -/
def ACPowerNetwork.condLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) : Matrix V V ℝ :=
  Matrix.of fun k l ↦ if k = l then ∑ i ∈ Finset.univ.erase k, net.cond k i else -net.cond k l

lemma condLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) :
    net.condLaplacian =
      Matrix.of fun k l ↦
        if k = l then ∑ i ∈ Finset.univ.erase k, net.cond k i else -net.cond k l := rfl

@[simp]
lemma condLaplacian_apply_diag {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    net.condLaplacian k k = ∑ i ∈ Finset.univ.erase k, net.cond k i := by
  simp [condLaplacian_def]

lemma condLaplacian_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) {k l : V} (hkl : k ≠ l) :
    net.condLaplacian k l = -net.cond k l := by
  simp [condLaplacian_def, hkl]

/-- Real susceptance Laplacian $B \in \mathbb{R}^{V \times V}$ with diagonal
$B_{k,k} = \sum_{i \neq k} b_{k,i}$ and off-diagonal $B_{k,l} = -b_{k,l}$. -/
def ACPowerNetwork.suscLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) : Matrix V V ℝ :=
  Matrix.of fun k l ↦ if k = l then ∑ i ∈ Finset.univ.erase k, net.susc k i else -net.susc k l

lemma suscLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) :
    net.suscLaplacian =
      Matrix.of fun k l ↦
        if k = l then ∑ i ∈ Finset.univ.erase k, net.susc k i else -net.susc k l := rfl

@[simp]
lemma suscLaplacian_apply_diag {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    net.suscLaplacian k k = ∑ i ∈ Finset.univ.erase k, net.susc k i := by
  simp [suscLaplacian_def]

lemma suscLaplacian_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) {k l : V} (hkl : k ≠ l) :
    net.suscLaplacian k l = -net.susc k l := by
  simp [suscLaplacian_def, hkl]

/-- Complex Laplacian admittance matrix $G + \mathfrak{i} B \in \mathbb{C}^{V \times V}$. -/
noncomputable def ACPowerNetwork.admittanceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) : Matrix V V ℂ :=
  Matrix.of fun k l ↦
    (net.condLaplacian k l : ℂ) + Complex.I * (net.suscLaplacian k l : ℂ)

lemma admittanceMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) :
    net.admittanceMatrix =
      Matrix.of fun k l ↦
        (net.condLaplacian k l : ℂ) + Complex.I * (net.suscLaplacian k l : ℂ) := rfl

@[simp, grind =]
lemma admittanceMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k l : V) :
    net.admittanceMatrix k l =
      (net.condLaplacian k l : ℂ) + Complex.I * (net.suscLaplacian k l : ℂ) := rfl

lemma admittanceMatrix_re {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k l : V) :
    (net.admittanceMatrix k l).re = net.condLaplacian k l := by
  simp

lemma admittanceMatrix_im {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k l : V) :
    (net.admittanceMatrix k l).im = net.suscLaplacian k l := by
  simp

/-- Under `net.IsLineSupported`, any off-diagonal admittance entry with `(k, l) ∉ net.lines`
vanishes. -/
theorem admittanceMatrix_eq_zero_of_not_mem_lines {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSup : net.IsLineSupported) {k l : V}
    (hkl : k ≠ l) (hnot : (k, l) ∉ net.lines) :
    net.admittanceMatrix k l = 0 := by
  obtain ⟨hg, hb⟩ := hSup k l hkl hnot
  simp [condLaplacian_apply_of_ne net hkl, suscLaplacian_apply_of_ne net hkl, hg, hb]

/-- Every row of the conductance Laplacian sums to zero. -/
theorem sum_condLaplacian_row_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    ∑ l : V, net.condLaplacian k l = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), condLaplacian_apply_diag]
  have hrest :
      ∑ l ∈ Finset.univ.erase k, net.condLaplacian k l =
        -∑ l ∈ Finset.univ.erase k, net.cond k l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    exact condLaplacian_apply_of_ne net (Finset.ne_of_mem_erase hl).symm
  rw [hrest, add_neg_cancel]

/-- Every row of the susceptance Laplacian sums to zero. -/
theorem sum_suscLaplacian_row_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    ∑ l : V, net.suscLaplacian k l = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), suscLaplacian_apply_diag]
  have hrest :
      ∑ l ∈ Finset.univ.erase k, net.suscLaplacian k l =
        -∑ l ∈ Finset.univ.erase k, net.susc k l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    exact suscLaplacian_apply_of_ne net (Finset.ne_of_mem_erase hl).symm
  rw [hrest, add_neg_cancel]

/-- The all-ones vector lies in the right kernel of the complex admittance Laplacian. -/
theorem admittanceMatrix_mulVec_one_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) :
    net.admittanceMatrix *ᵥ 1 = 0 := by
  ext k
  have hG : ∑ l : V, (net.condLaplacian k l : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, sum_condLaplacian_row_eq_zero, Complex.ofReal_zero]
  have hB : ∑ l : V, (net.suscLaplacian k l : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, sum_suscLaplacian_row_eq_zero, Complex.ofReal_zero]
  simp only [Matrix.mulVec, dotProduct, admittanceMatrix_apply, Pi.one_apply, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, Pi.zero_apply]
  rw [hG, hB, mul_zero, add_zero]

/-- Symmetry of the branch conductance matrix implies symmetry of the conductance Laplacian. -/
theorem isSymm_condLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hCond : net.cond.IsSymm) :
    net.condLaplacian.IsSymm := by
  ext k l
  by_cases hkl : k = l
  · subst hkl; rfl
  · simp only [Matrix.transpose_apply, condLaplacian_apply_of_ne net hkl,
      condLaplacian_apply_of_ne net (Ne.symm hkl), hCond.apply k l]

/-- Symmetry of the branch susceptance matrix implies symmetry of the susceptance Laplacian. -/
theorem isSymm_suscLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSusc : net.susc.IsSymm) :
    net.suscLaplacian.IsSymm := by
  ext k l
  by_cases hkl : k = l
  · subst hkl; rfl
  · simp only [Matrix.transpose_apply, suscLaplacian_apply_of_ne net hkl,
      suscLaplacian_apply_of_ne net (Ne.symm hkl), hSusc.apply k l]

/-- Symmetric conductance and susceptance matrices yield a complex-symmetric admittance matrix. -/
theorem isSymm_admittanceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hCond : net.cond.IsSymm) (hSusc : net.susc.IsSymm) :
    net.admittanceMatrix.IsSymm := by
  have hG := isSymm_condLaplacian hCond
  have hB := isSymm_suscLaplacian hSusc
  ext k l
  simp [Matrix.transpose_apply, hG.apply k l, hB.apply k l]

end Admittance

/-! ### 3. Bus State Vector, Slack Bus Gauge, and State Dimension -/

/-- Bus voltage-magnitude and voltage-angle state $x = (v, \theta)$ over bus set `V`. -/
@[ext]
structure ACBusState (V : Type*) where
  /-- Voltage magnitude $v_k$ at bus $k$. -/
  volt : V → ℝ
  /-- Voltage phase angle $\theta_k$ at bus $k$. -/
  angle : V → ℝ

section StateSpace

/-- Zero bus state with zero voltages and zero angles. -/
instance instZeroACBusState (V : Type*) : Zero (ACBusState V) :=
  ⟨⟨0, 0⟩⟩

/-- Componentwise addition of bus states. -/
instance instAddACBusState (V : Type*) : Add (ACBusState V) :=
  ⟨fun x y ↦ ⟨x.volt + y.volt, x.angle + y.angle⟩⟩

/-- Componentwise negation of bus states. -/
instance instNegACBusState (V : Type*) : Neg (ACBusState V) :=
  ⟨fun x ↦ ⟨-x.volt, -x.angle⟩⟩

/-- Componentwise subtraction of bus states. -/
instance instSubACBusState (V : Type*) : Sub (ACBusState V) :=
  ⟨fun x y ↦ ⟨x.volt - y.volt, x.angle - y.angle⟩⟩

/-- Componentwise real scalar multiplication on bus states. -/
instance instSMulRealACBusState (V : Type*) : SMul ℝ (ACBusState V) :=
  ⟨fun c x ↦ ⟨c • x.volt, c • x.angle⟩⟩

/-- Componentwise natural-number scalar multiplication on bus states. -/
instance instSMulNatACBusState (V : Type*) : SMul ℕ (ACBusState V) :=
  ⟨fun n x ↦ ⟨n • x.volt, n • x.angle⟩⟩

/-- Componentwise integer scalar multiplication on bus states. -/
instance instSMulIntACBusState (V : Type*) : SMul ℤ (ACBusState V) :=
  ⟨fun z x ↦ ⟨z • x.volt, z • x.angle⟩⟩

@[simp] lemma volt_zero {V : Type*} : (0 : ACBusState V).volt = 0 := rfl
@[simp] lemma angle_zero {V : Type*} : (0 : ACBusState V).angle = 0 := rfl
@[simp] lemma volt_add {V : Type*} (x y : ACBusState V) : (x + y).volt = x.volt + y.volt := rfl
@[simp] lemma angle_add {V : Type*} (x y : ACBusState V) : (x + y).angle = x.angle + y.angle := rfl
@[simp] lemma volt_neg {V : Type*} (x : ACBusState V) : (-x).volt = -x.volt := rfl
@[simp] lemma angle_neg {V : Type*} (x : ACBusState V) : (-x).angle = -x.angle := rfl
@[simp] lemma volt_sub {V : Type*} (x y : ACBusState V) : (x - y).volt = x.volt - y.volt := rfl
@[simp] lemma angle_sub {V : Type*} (x y : ACBusState V) : (x - y).angle = x.angle - y.angle := rfl
@[simp] lemma volt_smul {V : Type*} (c : ℝ) (x : ACBusState V) : (c • x).volt = c • x.volt := rfl
@[simp] lemma angle_smul {V : Type*} (c : ℝ) (x : ACBusState V) :
    (c • x).angle = c • x.angle := rfl

/-- Additive commutative group structure on `ACBusState V`. -/
instance instAddCommGroupACBusState (V : Type*) : AddCommGroup (ACBusState V) where
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul n x := n • x
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  zsmul z x := z • x
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_comm x y := by ext <;> exact add_comm _ _

/-- Real vector space structure on `ACBusState V`. -/
instance instModuleRealACBusState (V : Type*) : Module ℝ (ACBusState V) where
  one_smul x := by ext <;> exact one_smul ℝ _
  mul_smul a b x := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a x y := by ext <;> exact smul_add a _ _
  add_smul a b x := by ext <;> exact add_smul a b _
  zero_smul x := by ext <;> exact zero_smul ℝ _

/-- Componentwise order
$x \le y \iff (\forall k, v_k \le v'_k) \wedge (\forall k, \theta_k \le \theta'_k)$
on `ACBusState V`. -/
instance instLEACBusState (V : Type*) : LE (ACBusState V) where
  le x y := (∀ k, x.volt k ≤ y.volt k) ∧ (∀ k, x.angle k ≤ y.angle k)

@[simp, grind =]
lemma acBusState_le_iff {V : Type*} (x y : ACBusState V) :
    x ≤ y ↔ (∀ k, x.volt k ≤ y.volt k) ∧ (∀ k, x.angle k ≤ y.angle k) := Iff.rfl

/-- Componentwise partial order on `ACBusState V`. -/
instance instPartialOrderACBusState (V : Type*) : PartialOrder (ACBusState V) where
  le_refl _ := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ hxy hyz :=
    ⟨fun k ↦ (hxy.1 k).trans (hyz.1 k), fun k ↦ (hxy.2 k).trans (hyz.2 k)⟩
  le_antisymm x y hxy hyx := by
    ext k
    · exact le_antisymm (hxy.1 k) (hyx.1 k)
    · exact le_antisymm (hxy.2 k) (hyx.2 k)

/-- Product topology on `ACBusState V` induced by `(x.volt, x.angle) : (V → ℝ) × (V → ℝ)`. -/
instance instTopologicalSpaceACBusState (V : Type*) : TopologicalSpace (ACBusState V) :=
  TopologicalSpace.induced (fun x : ACBusState V ↦ (x.volt, x.angle)) inferInstance

/-- Canonical homeomorphism between `ACBusState V` and `(V → ℝ) × (V → ℝ)`. -/
def acBusStateHomeomorph (V : Type*) : ACBusState V ≃ₜ ((V → ℝ) × (V → ℝ)) where
  toFun x := (x.volt, x.angle)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
lemma acBusStateHomeomorph_apply {V : Type*} (x : ACBusState V) :
    acBusStateHomeomorph V x = (x.volt, x.angle) := rfl

@[simp, grind =]
lemma acBusStateHomeomorph_symm_apply {V : Type*} (p : (V → ℝ) × (V → ℝ)) :
    (acBusStateHomeomorph V).symm p = ⟨p.1, p.2⟩ := rfl

/-- Evaluation of bus voltage at node `k` is continuous on `ACBusState V`. -/
theorem continuous_volt_apply {V : Type*} (k : V) :
    Continuous fun x : ACBusState V ↦ x.volt k :=
  (continuous_apply k).comp (continuous_fst.comp (acBusStateHomeomorph V).continuous)

/-- Evaluation of bus phase angle at node `k` is continuous on `ACBusState V`. -/
theorem continuous_angle_apply {V : Type*} (k : V) :
    Continuous fun x : ACBusState V ↦ x.angle k :=
  (continuous_apply k).comp (continuous_snd.comp (acBusStateHomeomorph V).continuous)

/-- Any order-interval box `{x : ACBusState V | xLo ≤ x ∧ x ≤ xHi}` is compact. -/
theorem isCompact_acBusStateBox {V : Type*} (xLo xHi : ACBusState V) :
    IsCompact {x : ACBusState V | xLo ≤ x ∧ x ≤ xHi} := by
  have hEq :
      {x : ACBusState V | xLo ≤ x ∧ x ≤ xHi} =
        (acBusStateHomeomorph V).symm ''
          ((Set.univ.pi fun k ↦ Set.Icc (xLo.volt k) (xHi.volt k)) ×ˢ
            (Set.univ.pi fun k ↦ Set.Icc (xLo.angle k) (xHi.angle k))) := by
    ext x
    constructor
    · rintro ⟨hLo, hHi⟩
      exact ⟨(x.volt, x.angle),
        ⟨fun k _ ↦ ⟨hLo.1 k, hHi.1 k⟩, fun k _ ↦ ⟨hLo.2 k, hHi.2 k⟩⟩, rfl⟩
    · rintro ⟨⟨v, θ⟩, ⟨hv, hθ⟩, rfl⟩
      exact ⟨⟨fun k ↦ (hv k (Set.mem_univ k)).1, fun k ↦ (hθ k (Set.mem_univ k)).1⟩,
        ⟨fun k ↦ (hv k (Set.mem_univ k)).2, fun k ↦ (hθ k (Set.mem_univ k)).2⟩⟩
  rw [hEq]
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image (acBusStateHomeomorph V).symm.continuous

/-- Linear equivalence flattening `ACBusState V` into a coordinate vector `V × Fin 2 → ℝ` with
index `0` storing voltage magnitude and index `1` storing phase angle. -/
def acBusStateEquiv (V : Type*) : ACBusState V ≃ₗ[ℝ] (V × Fin 2 → ℝ) where
  toFun x p := if p.2 = 0 then x.volt p.1 else x.angle p.1
  map_add' _ _ := by ext ⟨_, i⟩; fin_cases i <;> rfl
  map_smul' _ _ := by ext ⟨_, i⟩; fin_cases i <;> rfl
  invFun y := ⟨fun k ↦ y (k, 0), fun k ↦ y (k, 1)⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext ⟨_, i⟩; fin_cases i <;> rfl

@[simp, grind =]
lemma acBusStateEquiv_apply {V : Type*} (x : ACBusState V) (p : V × Fin 2) :
    acBusStateEquiv V x p = if p.2 = 0 then x.volt p.1 else x.angle p.1 := rfl

@[simp, grind =]
lemma acBusStateEquiv_symm_apply {V : Type*} (y : V × Fin 2 → ℝ) :
    (acBusStateEquiv V).symm y = ⟨fun k ↦ y (k, 0), fun k ↦ y (k, 1)⟩ := rfl

/-- The flattened bus-state index type `V × Fin 2` has cardinality $2|V|$. -/
theorem card_stateIndex {V : Type*} [Fintype V] :
    Fintype.card (V × Fin 2) = 2 * Fintype.card V := by
  simp [Nat.mul_comm]

/-- Slack-bus reference condition fixing $\theta_s = 0$ and $v_s = v_{\mathrm{ref}}$ at slack bus
`s`. -/
def ACBusState.IsSlackFixed {V : Type*} (vRef : ℝ) (s : V) (x : ACBusState V) : Prop :=
  x.angle s = 0 ∧ x.volt s = vRef

lemma isSlackFixed_def {V : Type*} (vRef : ℝ) (s : V) (x : ACBusState V) :
    x.IsSlackFixed vRef s = (x.angle s = 0 ∧ x.volt s = vRef) := rfl

@[simp, grind =]
lemma isSlackFixed_iff {V : Type*} (vRef : ℝ) (s : V) (x : ACBusState V) :
    x.IsSlackFixed vRef s ↔ x.angle s = 0 ∧ x.volt s = vRef := Iff.rfl

/-- Phase-angle difference $\theta_{k,l} = \theta_k - \theta_l$ between bus $k$ and bus $l$. -/
def ACBusState.angleDiff {V : Type*} (x : ACBusState V) (k l : V) : ℝ :=
  x.angle k - x.angle l

lemma angleDiff_def {V : Type*} (x : ACBusState V) (k l : V) :
    x.angleDiff k l = x.angle k - x.angle l := rfl

@[simp]
lemma angleDiff_self {V : Type*} (x : ACBusState V) (k : V) :
    x.angleDiff k k = 0 :=
  sub_self (x.angle k)

/-- Reversing the bus pair negates the phase-angle difference: $\theta_{l,k} = -\theta_{k,l}$. -/
theorem angleDiff_anticomm {V : Type*} (x : ACBusState V) (k l : V) :
    x.angleDiff l k = -x.angleDiff k l :=
  (neg_sub (x.angle k) (x.angle l)).symm

/-- Uniform phase-angle translation shifting every bus angle by a constant `c : ℝ` while preserving
all voltage magnitudes. -/
def ACBusState.shiftAngle {V : Type*} (x : ACBusState V) (c : ℝ) : ACBusState V :=
  ⟨x.volt, fun k ↦ x.angle k + c⟩

lemma shiftAngle_def {V : Type*} (x : ACBusState V) (c : ℝ) :
    x.shiftAngle c = ⟨x.volt, fun k ↦ x.angle k + c⟩ := rfl

@[simp]
lemma volt_shiftAngle {V : Type*} (x : ACBusState V) (c : ℝ) :
    (x.shiftAngle c).volt = x.volt := rfl

@[simp]
lemma angle_shiftAngle {V : Type*} (x : ACBusState V) (c : ℝ) (k : V) :
    (x.shiftAngle c).angle k = x.angle k + c := rfl

@[simp]
lemma angleDiff_shiftAngle {V : Type*} (x : ACBusState V) (c : ℝ) (k l : V) :
    (x.shiftAngle c).angleDiff k l = x.angleDiff k l := by
  simp [angleDiff_def]

/-- Shifting all bus angles by `-x.angle s` fixes slack angle zero and preserves `x.volt s` at
slack bus `s`. -/
theorem isSlackFixed_shiftAngle_neg {V : Type*} (x : ACBusState V) (s : V) :
    (x.shiftAngle (-x.angle s)).IsSlackFixed (x.volt s) s := by
  simp

/-- Complex voltage phasor $V_k = v_k e^{\mathfrak{i}\theta_k}$ at bus $k$. -/
noncomputable def ACBusState.busPhasor {V : Type*} (x : ACBusState V) (k : V) : ℂ :=
  (x.volt k : ℂ) * Complex.exp (Complex.I * (x.angle k : ℂ))

lemma busPhasor_def {V : Type*} (x : ACBusState V) (k : V) :
    x.busPhasor k = (x.volt k : ℂ) * Complex.exp (Complex.I * (x.angle k : ℂ)) := rfl

/-- Real part $\mathrm{Re}(V_k) = v_k \cos \theta_k$ of the complex bus voltage phasor. -/
theorem busPhasor_re {V : Type*} (x : ACBusState V) (k : V) :
    (x.busPhasor k).re = x.volt k * Real.cos (x.angle k) := by
  rw [busPhasor_def, mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part $\mathrm{Im}(V_k) = v_k \sin \theta_k$ of the complex bus voltage phasor. -/
theorem busPhasor_im {V : Type*} (x : ACBusState V) (k : V) :
    (x.busPhasor k).im = x.volt k * Real.sin (x.angle k) := by
  rw [busPhasor_def, mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]

end StateSpace

end Papers.arxiv_2211_06135
