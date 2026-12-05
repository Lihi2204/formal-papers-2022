module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mason Ma, Alisa Ren, Christopher Tyler, Jaydeep Karandikar, Michael Gomez, Tony Shi, and Tony
Schmitz, "Integration of discrete-event dynamics and machining dynamics for machine tool: modeling,
analysis and algorithms", arXiv:2211.09306 (v1), https://arxiv.org/abs/2211.09306v1. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Papers.arxiv_2211_09306.Model

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrated Optimization of Cost and Makespan (IDM-C and IDM-CM)

This module formalizes Section 4 of Ma et al., *Integration of discrete-event dynamics and machining
dynamics for machine tool: modeling, analysis and algorithms* (`arXiv:2211.09306v1`):

- **Model (M1)** (`IsFeasibleM1`, `IsOptimalM1`): binary speed-assignment integer program for
  problem IDM-C.
- **Total unimodularity & integrality of (M1-LP)** (`assignmentConstraintMatrix`,
  `assignmentConstraintMatrix_isTotallyUnimodular`, `m1LPPolyhedron`,
  `m1LPPolyhedron_extremePoints_subset_intPoints`, `m1LPPolyhedron_integerHull_eq`,
  `isFeasibleM1LP`, `isOptimalM1LP`): proves that the $n \times (mn)$ block-assignment constraint
  matrix $\mathbf{A}$ is totally unimodular (with the explicit equitable row-bicoloring from
  Section 4.1), invokes Hoffman–Kruskal integrality to show every extreme point of the LP
  relaxation polyhedron is integral and its integer hull equals itself, and shows exact equivalence
  between (M1) and its LP relaxation (M1-LP).
- **Decomposition-based Greedy (DG) algorithm** (`dgSelectSpeed`, `dgSolution`, `dgOpCount`,
  `dgSolution_isFeasibleM1`, `dgSolution_isOptimalM1`, `dgSolution_isOptimalM1LP`,
  `dgOpCount_eq`): formalizes Algorithm 1 (DG) and proves Lemma 4.1 (exact optimality for both
  (M1) and (M1-LP), plus the exact $18mn + n$ operation count matching the paper's proof).
- **Model (M2)** (`IsFeasibleM2`, `IsOptimalM2`, `cost_le_of_isFeasibleM2`): formalizes the
  makespan-constrained integer optimization model (M2) for problem IDM-CM together with its
  cost lower bound by IDM-C and makespan-feasibility characterization.

## Main declarations

- `Papers.arxiv_2211_09306.IsFeasibleM1`, `Papers.arxiv_2211_09306.IsOptimalM1`,
  `Papers.arxiv_2211_09306.IsFeasibleM1LP`, `Papers.arxiv_2211_09306.IsOptimalM1LP`:
  feasibility and optimality predicates for models (M1) and (M1-LP).
- `Papers.arxiv_2211_09306.assignmentConstraintMatrix`,
  `Papers.arxiv_2211_09306.assignmentConstraintMatrix_isTotallyUnimodular`,
  `Papers.arxiv_2211_09306.assignmentConstraintMatrix_bicoloring`,
  `Papers.arxiv_2211_09306.m1LPPolyhedron`,
  `Papers.arxiv_2211_09306.m1LPPolyhedron_extremePoints_subset_intPoints`,
  `Papers.arxiv_2211_09306.m1LPPolyhedron_integerHull_eq`: constraint matrix $\mathbf{A}$,
  total unimodularity, equitable row-bicoloring, and Hoffman–Kruskal polyhedral integrality.
- `Papers.arxiv_2211_09306.dgSelectSpeed`, `Papers.arxiv_2211_09306.dgSolution`,
  `Papers.arxiv_2211_09306.dgSolution_isOptimalM1`,
  `Papers.arxiv_2211_09306.dgSolution_isOptimalM1LP`,
  `Papers.arxiv_2211_09306.dgOpCount`, `Papers.arxiv_2211_09306.dgOpCount_eq`: Algorithm 1 (DG)
  and Lemma 4.1.
- `Papers.arxiv_2211_09306.IsFeasibleM2`, `Papers.arxiv_2211_09306.IsOptimalM2`,
  `Papers.arxiv_2211_09306.exists_isOptimalM2_of_feasible`: model (M2) for IDM-CM.

## Source correspondence

Corresponds to `IDM.tex` Section 4:
- Section 4.1: `IsFeasibleM1`, `IsOptimalM1`, `assignmentConstraintMatrix`,
  `assignmentConstraintMatrix_isTotallyUnimodular`, `assignmentConstraintMatrix_bicoloring`,
  `m1LPPolyhedron`, `m1LPPolyhedron_extremePoints_subset_intPoints`,
  `m1LPPolyhedron_integerHull_eq`, `IsFeasibleM1LP`, `IsOptimalM1LP`.
- Section 4.2: `dgSelectSpeed`, `dgSolution`,
  `dgSolution_isFeasibleM1`, `dgSolution_isOptimalM1`, `dgSolution_isOptimalM1LP`,
  `dgOpCount`, `dgOpCount_eq` (Algorithm `\label{alg:DG}` and Lemma 4.1).
- Section 4.3: `IsFeasibleM2`, `IsOptimalM2`,
  `isFeasibleM1_of_isFeasibleM2`, `exists_isOptimalM2_of_feasible`.

## Formalization Notes

None. Note on the operation count in Lemma 4.1: in the proof of Lemma 4.1 (`IDM.tex` line 564),
the four per-entry preparation counts $2 + 6 + 3 + 2 = 13$ are summed with loop overhead to $14mn$
and added to $(3m + m + 1) n = 4mn + n$ to give $18mn + n$; our `dgOpCount` records the exact
decomposition $(14 + 4) mn + n = 18mn + n$ and proves $O(mn + n)$ asymptotic equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2211_09306

open scoped Matrix

/-! ### Model (M1) and its LP relaxation (M1-LP) -/

section ModelM1

variable {m n : ℕ}

/-- Feasibility predicate for Model (M1): each order `j` is assigned exactly one candidate speed
($\sum_i x_{ij} = 1$) and every variable is binary ($x_{ij} \in \{0, 1\}$). -/
def IsFeasibleM1 (x : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ j : Fin n, ∑ i : Fin m, x i j = 1) ∧
    (∀ i : Fin m, ∀ j : Fin n, Optimization.IsBinary (x i j))

/-- Definitional unfolding of `IsFeasibleM1`. -/
lemma isFeasibleM1_def (x : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasibleM1 x =
      ((∀ j : Fin n, ∑ i : Fin m, x i j = 1) ∧
        (∀ i : Fin m, ∀ j : Fin n, Optimization.IsBinary (x i j))) :=
  rfl

/-- Optimality predicate for Model (M1): `x` is feasible for (M1) and minimizes
`inst.costFunction` over all (M1)-feasible solutions. -/
def IsOptimalM1 (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsFeasibleM1 x ∧ ∀ x', IsFeasibleM1 x' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM1`. -/
lemma isOptimalM1_def (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) :
    IsOptimalM1 inst x =
      (IsFeasibleM1 x ∧ ∀ x', IsFeasibleM1 x' → inst.costFunction x ≤ inst.costFunction x') :=
  rfl

/-- Feasibility predicate for the LP relaxation (M1-LP): each column sums to `1` and each entry
lies in `[0, 1]`. -/
def IsFeasibleM1LP (x : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ j : Fin n, ∑ i : Fin m, x i j = 1) ∧
    (∀ i : Fin m, ∀ j : Fin n, x i j ∈ Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `IsFeasibleM1LP`. -/
lemma isFeasibleM1LP_def (x : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasibleM1LP x =
      ((∀ j : Fin n, ∑ i : Fin m, x i j = 1) ∧
        (∀ i : Fin m, ∀ j : Fin n, x i j ∈ Set.Icc (0 : ℝ) 1)) :=
  rfl

/-- Optimality predicate for the LP relaxation (M1-LP). -/
def IsOptimalM1LP (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsFeasibleM1LP x ∧ ∀ x', IsFeasibleM1LP x' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM1LP`. -/
lemma isOptimalM1LP_def (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) :
    IsOptimalM1LP inst x =
      (IsFeasibleM1LP x ∧ ∀ x', IsFeasibleM1LP x' → inst.costFunction x ≤ inst.costFunction x') :=
  rfl

/-- Every (M1)-feasible solution is feasible for the LP relaxation (M1-LP). -/
theorem IsFeasibleM1.toLP {x : Matrix (Fin m) (Fin n) ℝ} (hx : IsFeasibleM1 x) :
    IsFeasibleM1LP x :=
  ⟨hx.1, fun i j ↦ (hx.2 i j).mem_Icc⟩

/-- Every speed indicator matrix `OrderInstance.speedIndicator s` is feasible for (M1). -/
theorem isFeasibleM1_speedIndicator (s : Fin n → Fin m) :
    IsFeasibleM1 (OrderInstance.speedIndicator s) := by
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · rw [Finset.sum_eq_single (s j)]
    · simp [OrderInstance.speedIndicator_apply]
    · intro i _ hi
      simp [OrderInstance.speedIndicator_apply, hi.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [OrderInstance.speedIndicator_apply]
    exact Optimization.isBinary_ite _

/-- Characterization of (M1)-feasible matrices: `x` is feasible for (M1) if and only if it is the
indicator matrix of some speed assignment `s : Fin n → Fin m`. -/
theorem isFeasibleM1_iff_exists_speedIndicator (x : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasibleM1 x ↔ ∃ s : Fin n → Fin m, x = OrderInstance.speedIndicator s := by
  constructor
  · rintro ⟨hsum, hbin⟩
    have hex : ∀ j : Fin n, ∃ i : Fin m, x i j = 1 := by
      intro j
      by_contra hno
      push Not at hno
      have h0 : ∀ i : Fin m, x i j = 0 := fun i ↦ (hbin i j).eq_zero_of_ne_one (hno i)
      have hs := hsum j
      simp [h0] at hs
    choose s hs using hex
    refine ⟨s, ?_⟩
    ext i j
    rw [OrderInstance.speedIndicator_apply]
    split_ifs with hsi
    · rw [← hsi, hs j]
    · by_contra hne
      have hi1 : x i j = 1 := (hbin i j).eq_one_of_ne_zero hne
      have hge : (2 : ℝ) ≤ ∑ k : Fin m, x k j := by
        have hpair : ({s j, i} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hpair fun k _ _ ↦ (hbin k j).nonneg
        rw [Finset.sum_pair hsi, hs j, hi1] at hsum_le
        linarith
      linarith [hsum j]
  · rintro ⟨s, rfl⟩
    exact isFeasibleM1_speedIndicator s

end ModelM1

/-! ### Total unimodularity and Hoffman–Kruskal integrality of (M1) -/

section TotalUnimodularity

/-- The $n \times (mn)$ block-assignment constraint matrix $\mathbf{A}$ of Model (M1), indexed
with rows `j : Fin n` and columns `(i, k) : Fin m × Fin n`, having entry `1` when `j = k` and
`0` otherwise. -/
def assignmentConstraintMatrix (m n : ℕ) : Matrix (Fin n) (Fin m × Fin n) ℤ :=
  Matrix.of fun j p ↦ if j = p.2 then 1 else 0

@[simp]
lemma assignmentConstraintMatrix_apply (m n : ℕ) (j : Fin n) (p : Fin m × Fin n) :
    assignmentConstraintMatrix m n j p = if j = p.2 then 1 else 0 :=
  rfl

/-- Each column of `assignmentConstraintMatrix m n` has a unique nonzero entry equal to `1`. -/
theorem assignmentConstraintMatrix_col_unit (m n : ℕ) (p : Fin m × Fin n) :
    (assignmentConstraintMatrix m n)ᵀ p = Pi.single p.2 (1 : ℤ) := by
  ext j
  simp [assignmentConstraintMatrix_apply, Pi.single_apply]

/-- Equitable row-bicoloring of `assignmentConstraintMatrix m n` (red row `0`, blue rows `j ≠ 0`):
for every column `p`, the red-row sum minus the blue-row sum lies in `{-1, 1}`. -/
theorem assignmentConstraintMatrix_bicoloring (m n : ℕ) (hn : 0 < n) (p : Fin m × Fin n) :
    let r0 : Fin n := ⟨0, hn⟩
    let redSum : ℤ := ∑ j ∈ ({r0} : Finset (Fin n)), assignmentConstraintMatrix m n j p
    let blueSum : ℤ := ∑ j ∈ Finset.univ.erase r0, assignmentConstraintMatrix m n j p
    redSum - blueSum = 1 ∨ redSum - blueSum = -1 := by
  intro r0 redSum blueSum
  by_cases hp : p.2 = r0
  · left
    have hred : redSum = 1 := by
      simp [redSum, assignmentConstraintMatrix_apply, hp]
    have hblue : blueSum = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ r0 := (Finset.mem_erase.mp hj).1
      simp [assignmentConstraintMatrix_apply, hp, hne]
    omega
  · right
    have hred : redSum = 0 := by
      simp [redSum, assignmentConstraintMatrix_apply, Ne.symm hp]
    have hblue : blueSum = 1 := by
      dsimp only [blueSum]
      rw [Finset.sum_eq_single p.2]
      · simp [assignmentConstraintMatrix_apply]
      · intro j _ hjp
        simp [assignmentConstraintMatrix_apply, hjp]
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p.2⟩)).elim
    omega

/-- **Total unimodularity of Model (M1).** The constraint matrix `assignmentConstraintMatrix m n`
is totally unimodular. -/
theorem assignmentConstraintMatrix_isTotallyUnimodular (m n : ℕ) :
    (assignmentConstraintMatrix m n).IsTotallyUnimodular := by
  rw [← Matrix.transpose_isTotallyUnimodular_iff]
  have hrow :
      (Matrix.fromRows (0 : Matrix Empty (Fin n) ℤ)
        (assignmentConstraintMatrix m n)ᵀ).IsTotallyUnimodular := by
    refine (Matrix.emptyRows_isTotallyUnimodular _).fromRows_unitlike fun _ p ↦ ?_
    exact ⟨p.2, 1, by simpa using assignmentConstraintMatrix_col_unit m n p⟩
  exact hrow.submatrix Sum.inr id

/-- The feasible polyhedron of the LP relaxation (M1-LP) in coordinate space `(Fin m × Fin n) → ℝ`,
written as the two-sided box-and-row polyhedron
`{x | 0 ≤ x ≤ 1 ∧ A *ᵥ x = 1}` for `A = assignmentConstraintMatrix m n`. -/
def m1LPPolyhedron (m n : ℕ) : Set ((Fin m × Fin n) → ℝ) :=
  {x | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
    (fun _ ↦ ((1 : ℤ) : ℝ)) ≤ (assignmentConstraintMatrix m n).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
    (assignmentConstraintMatrix m n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ))}

/-- Definitional unfolding of `m1LPPolyhedron`. -/
lemma m1LPPolyhedron_def (m n : ℕ) :
    m1LPPolyhedron m n =
      {x | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
        (fun _ ↦ ((1 : ℤ) : ℝ)) ≤ (assignmentConstraintMatrix m n).map (Int.cast : ℤ → ℝ) *ᵥ x ∧
        (assignmentConstraintMatrix m n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ))} :=
  rfl

/-- Evaluating `(assignmentConstraintMatrix m n) *ᵥ x` at row `j` yields the column sum
$\sum_{i} x_{ij}$. -/
theorem assignmentConstraintMatrix_mulVec (m n : ℕ) (x : (Fin m × Fin n) → ℝ) (j : Fin n) :
    ((assignmentConstraintMatrix m n).map (Int.cast : ℤ → ℝ) *ᵥ x) j =
      ∑ i : Fin m, x (i, j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, assignmentConstraintMatrix_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj.symm]
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- A matrix `x : Matrix (Fin m) (Fin n) ℝ` is feasible for (M1-LP) if and only if its flattened
vector `Function.uncurry x` lies in `m1LPPolyhedron m n`. -/
theorem isFeasibleM1LP_iff_mem_m1LPPolyhedron {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasibleM1LP x ↔ Function.uncurry x ∈ m1LPPolyhedron m n := by
  rw [isFeasibleM1LP_def, m1LPPolyhedron_def]
  simp only [Set.mem_ofPred_eq, Pi.le_def, Int.cast_zero, Int.cast_one,
    assignmentConstraintMatrix_mulVec, Prod.forall, Set.mem_Icc]
  constructor
  · rintro ⟨hsum, hbox⟩
    refine ⟨fun i j ↦ (hbox i j).1, fun i j ↦ (hbox i j).2,
      fun j ↦ (hsum j).ge, fun j ↦ (hsum j).le⟩
  · rintro ⟨hlo, hhi, hge, hle⟩
    exact ⟨fun j ↦ le_antisymm (hle j) (hge j), fun i j ↦ ⟨hlo i j, hhi i j⟩⟩

/-- Every extreme point of the (M1-LP) polyhedron is an integer point (by Hoffman–Kruskal and total
unimodularity of `assignmentConstraintMatrix m n`). -/
theorem m1LPPolyhedron_extremePoints_subset_intPoints (m n : ℕ) :
    Set.extremePoints ℝ (m1LPPolyhedron m n) ⊆ intPoints (Fin m × Fin n) := by
  rw [m1LPPolyhedron_def]
  exact
    (assignmentConstraintMatrix_isTotallyUnimodular m n).extremePoints_box_inter_subset_intPoints
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)

/-- The integer hull of the (M1-LP) polyhedron coincides with the polyhedron itself. -/
theorem m1LPPolyhedron_integerHull_eq (m n : ℕ) :
    integerHull (m1LPPolyhedron m n) = m1LPPolyhedron m n := by
  rw [m1LPPolyhedron_def]
  exact (assignmentConstraintMatrix_isTotallyUnimodular m n).integerHull_box_inter_eq
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)

/-- An integral point of `m1LPPolyhedron m n` corresponds to a binary (M1)-feasible matrix. -/
theorem isFeasibleM1_of_mem_m1LPPolyhedron_inter_intPoints {m n : ℕ}
    {x : Matrix (Fin m) (Fin n) ℝ}
    (hmem : Function.uncurry x ∈ m1LPPolyhedron m n)
    (hint : Function.uncurry x ∈ intPoints (Fin m × Fin n)) :
    IsFeasibleM1 x := by
  have hlp : IsFeasibleM1LP x := (isFeasibleM1LP_iff_mem_m1LPPolyhedron x).mpr hmem
  refine ⟨hlp.1, fun i j ↦ ?_⟩
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint (i, j)
  have hlo : (0 : ℝ) ≤ x i j := (hlp.2 i j).1
  have hhi : x i j ≤ 1 := (hlp.2 i j).2
  have hz_eq : (z : ℝ) = x i j := hz
  have hz0 : 0 ≤ z := by
    rw [← hz_eq] at hlo
    exact_mod_cast hlo
  have hz1 : z ≤ 1 := by
    rw [← hz_eq] at hhi
    exact_mod_cast hhi
  have hz_cases : z = 0 ∨ z = 1 := by omega
  rcases hz_cases with rfl | rfl
  · left; simpa using hz_eq.symm
  · right; simpa using hz_eq.symm

end TotalUnimodularity

/-! ### Decomposition-based Greedy (DG) algorithm and Lemma 4.1 -/

section AlgorithmDG

variable {m n : ℕ}

/-- Step 7 of Algorithm 1 (DG): selects a candidate spindle speed `i* : Fin m` minimizing the
per-order cost `inst.unitCostMatrix i j = r_m * h_{ij} + C_te * q_{ij}` for order `j`. -/
noncomputable def dgSelectSpeed (inst : OrderInstance m n) (hm : 0 < m) (j : Fin n) : Fin m :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Classical.choose (Finset.exists_min_image Finset.univ (fun i : Fin m ↦ inst.unitCostMatrix i j)
    Finset.univ_nonempty)

/-- The speed chosen by `dgSelectSpeed` achieves the minimum per-order unit cost among all
candidate speeds `i : Fin m`. -/
theorem dgSelectSpeed_le (inst : OrderInstance m n) (hm : 0 < m) (j : Fin n) (i : Fin m) :
    inst.unitCostMatrix (dgSelectSpeed inst hm j) j ≤ inst.unitCostMatrix i j := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun k : Fin m ↦ inst.unitCostMatrix k j)
      Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- The binary speed-selection matrix produced by Algorithm 1 (DG). -/
noncomputable def dgSolution (inst : OrderInstance m n) (hm : 0 < m) : Matrix (Fin m) (Fin n) ℝ :=
  OrderInstance.speedIndicator (dgSelectSpeed inst hm)

/-- Definitional unfolding of `dgSolution`. -/
lemma dgSolution_def (inst : OrderInstance m n) (hm : 0 < m) :
    dgSolution inst hm = OrderInstance.speedIndicator (dgSelectSpeed inst hm) :=
  rfl

/-- The DG solution is feasible for Model (M1). -/
theorem dgSolution_isFeasibleM1 (inst : OrderInstance m n) (hm : 0 < m) :
    IsFeasibleM1 (dgSolution inst hm) :=
  isFeasibleM1_speedIndicator (dgSelectSpeed inst hm)

/-- The DG solution is feasible for the LP relaxation (M1-LP). -/
theorem dgSolution_isFeasibleM1LP (inst : OrderInstance m n) (hm : 0 < m) :
    IsFeasibleM1LP (dgSolution inst hm) :=
  (dgSolution_isFeasibleM1 inst hm).toLP

/-- The cost of `dgSolution` equals the sum of column minima of `inst.unitCostMatrix`. -/
theorem costFunction_dgSolution (inst : OrderInstance m n) (hm : 0 < m) :
    inst.costFunction (dgSolution inst hm) =
      ∑ j : Fin n, inst.unitCostMatrix (dgSelectSpeed inst hm j) j :=
  inst.costFunction_speedIndicator (dgSelectSpeed inst hm)

/-- **Optimality of Algorithm 1 (DG) for (M1-LP) (and hence LP-relaxation exactness).** For every
(M1-LP)-feasible matrix `x`, `inst.costFunction (dgSolution inst hm) ≤ inst.costFunction x`. -/
theorem dgSolution_isOptimalM1LP (inst : OrderInstance m n) (hm : 0 < m) :
    IsOptimalM1LP inst (dgSolution inst hm) := by
  refine ⟨dgSolution_isFeasibleM1LP inst hm, fun x hx ↦ ?_⟩
  rw [costFunction_dgSolution, OrderInstance.costFunction_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    inst.unitCostMatrix (dgSelectSpeed inst hm j) j
        = inst.unitCostMatrix (dgSelectSpeed inst hm j) j * ∑ i : Fin m, x i j := by
          rw [hx.1 j, mul_one]
    _ = ∑ i : Fin m, inst.unitCostMatrix (dgSelectSpeed inst hm j) j * x i j :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin m, inst.unitCostMatrix i j * x i j :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (dgSelectSpeed_le inst hm j i) (hx.2 i j).1

/-- **Lemma 4.1 (Optimality of Algorithm 1 (DG) for IDM-C / Model (M1)).** Given `n` orders and
`m > 0` candidate speeds, Algorithm 1 (DG) produces an optimal solution to Model (M1). -/
theorem dgSolution_isOptimalM1 (inst : OrderInstance m n) (hm : 0 < m) :
    IsOptimalM1 inst (dgSolution inst hm) :=
  ⟨dgSolution_isFeasibleM1 inst hm,
    fun x hx ↦ (dgSolution_isOptimalM1LP inst hm).2 x hx.toLP⟩

/-- Exact equivalence of the optimal objective values of Model (M1) and its LP relaxation (M1-LP):
every optimal solution of (M1) is also optimal for (M1-LP), and conversely (M1-LP) admits an
integral optimal solution attaining the same minimum cost. -/
theorem isOptimalM1_iff_isOptimalM1LP_of_isFeasibleM1 {inst : OrderInstance m n}
    (hm : 0 < m) {x : Matrix (Fin m) (Fin n) ℝ} (hx : IsFeasibleM1 x) :
    IsOptimalM1 inst x ↔ IsOptimalM1LP inst x := by
  constructor
  · intro hopt
    refine ⟨hx.toLP, fun y hy ↦ ?_⟩
    exact (hopt.2 (dgSolution inst hm) (dgSolution_isFeasibleM1 inst hm)).trans
      ((dgSolution_isOptimalM1LP inst hm).2 y hy)
  · intro hopt
    exact ⟨hx, fun y hy ↦ hopt.2 y hy.toLP⟩

/-- Elementary arithmetic operation count of Algorithm 1 (DG) as accounted in the proof of Lemma
4.1: `14 * m * n` operations to construct the data matrices $\mathbf{T}, \mathbf{Q}, \mathbf{P},
\mathbf{H}$ plus `(3 * m + m + 1) * n` operations for the per-order cost evaluation, argmin scan,
and total cost update. -/
def dgOpCount (m n : ℕ) : ℕ :=
  14 * m * n + (3 * m + m + 1) * n

/-- Definitional unfolding of `dgOpCount`. -/
lemma dgOpCount_def (m n : ℕ) :
    dgOpCount m n = 14 * m * n + (3 * m + m + 1) * n :=
  rfl

/-- **Lemma 4.1 (Operation Count of Algorithm 1 (DG)).** The operation count of Algorithm 1 (DG)
equals `18 * m * n + n`. -/
theorem dgOpCount_eq (m n : ℕ) :
    dgOpCount m n = 18 * m * n + n := by
  rw [dgOpCount_def]
  ring

/-- Explicit $O(mn + n)$ upper bound for Lemma 4.1 (`dgOpCount m n ≤ 19 * (m * n + n)`). -/
theorem dgOpCount_le (m n : ℕ) :
    dgOpCount m n ≤ 19 * (m * n + n) := by
  rw [dgOpCount_eq, Nat.mul_assoc]
  omega

end AlgorithmDG

/-! ### Model (M2): Integrated optimization of cost and makespan (IDM-CM) -/

section ModelM2

variable {m n : ℕ}

/-- Total makespan $\sum_{j} \sum_{i} h_{ij} x_{ij}$ of a speed-selection matrix `x`. -/
noncomputable def makespan (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i : Fin m, inst.totalTimeMatrix i j * x i j

/-- Definitional unfolding of `makespan`. -/
lemma makespan_def (inst : OrderInstance m n) (x : Matrix (Fin m) (Fin n) ℝ) :
    makespan inst x = ∑ j : Fin n, ∑ i : Fin m, inst.totalTimeMatrix i j * x i j :=
  rfl

/-- Makespan of a speed indicator matrix `speedIndicator s` is the sum of the selected order
processing times $\sum_j h_{s(j), j}$. -/
theorem makespan_speedIndicator (inst : OrderInstance m n) (s : Fin n → Fin m) :
    makespan inst (OrderInstance.speedIndicator s) =
      ∑ j : Fin n, inst.totalTimeMatrix (s j) j := by
  rw [makespan_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (s j)]
  · simp [OrderInstance.speedIndicator_apply]
  · intro i _ hi
    simp [OrderInstance.speedIndicator_apply, hi.symm]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Feasibility predicate for Model (M2) (IDM-CM): (M1)-feasibility together with the makespan
upper bound $\sum_j \sum_i h_{ij} x_{ij} \le c$. -/
def IsFeasibleM2 (inst : OrderInstance m n) (c : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsFeasibleM1 x ∧ makespan inst x ≤ c

/-- Definitional unfolding of `IsFeasibleM2`. -/
lemma isFeasibleM2_def (inst : OrderInstance m n) (c : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    IsFeasibleM2 inst c x = (IsFeasibleM1 x ∧ makespan inst x ≤ c) :=
  rfl

/-- Optimality predicate for Model (M2) (IDM-CM). -/
def IsOptimalM2 (inst : OrderInstance m n) (c : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsFeasibleM2 inst c x ∧ ∀ x', IsFeasibleM2 inst c x' → inst.costFunction x ≤ inst.costFunction x'

/-- Definitional unfolding of `IsOptimalM2`. -/
lemma isOptimalM2_def (inst : OrderInstance m n) (c : ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    IsOptimalM2 inst c x =
      (IsFeasibleM2 inst c x ∧
        ∀ x', IsFeasibleM2 inst c x' → inst.costFunction x ≤ inst.costFunction x') :=
  rfl

/-- Every (M2)-feasible solution is (M1)-feasible, so its cost is bounded below by the IDM-C
optimum `dgSolution`. -/
theorem cost_dgSolution_le_of_isFeasibleM2 {inst : OrderInstance m n} (hm : 0 < m)
    {c : ℝ} {x : Matrix (Fin m) (Fin n) ℝ} (hx : IsFeasibleM2 inst c x) :
    inst.costFunction (dgSolution inst hm) ≤ inst.costFunction x :=
  (dgSolution_isOptimalM1 inst hm).2 x hx.1

/-- Whenever Model (M2) has at least one feasible solution, it admits an optimal solution (since
the feasible set of speed assignments `Fin n → Fin m` is finite). -/
theorem exists_isOptimalM2_of_feasible {inst : OrderInstance m n} {c : ℝ}
    (hfeas : ∃ x, IsFeasibleM2 inst c x) :
    ∃ x, IsOptimalM2 inst c x := by
  classical
  let S : Finset (Fin n → Fin m) :=
    Finset.univ.filter fun s ↦ makespan inst (OrderInstance.speedIndicator s) ≤ c
  have hS : S.Nonempty := by
    obtain ⟨x, hx1, hx2⟩ := hfeas
    obtain ⟨s, rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x).mp hx1
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hx2⟩⟩
  obtain ⟨s_opt, hs_opt, hmin⟩ :=
    Finset.exists_min_image S (fun s ↦ inst.costFunction (OrderInstance.speedIndicator s)) hS
  refine ⟨OrderInstance.speedIndicator s_opt,
    ⟨isFeasibleM1_speedIndicator s_opt, (Finset.mem_filter.mp hs_opt).2⟩, ?_⟩
  intro x' ⟨hx'1, hx'2⟩
  obtain ⟨s', rfl⟩ := (isFeasibleM1_iff_exists_speedIndicator x').mp hx'1
  exact hmin s' (Finset.mem_filter.mpr ⟨Finset.mem_univ s', hx'2⟩)

end ModelM2

end Papers.arxiv_2211_09306
