module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   vaccination at high reproductive numbers: sharp transitions and counter-intuitive
   allocations", arXiv:2202.03909 (v1), https://arxiv.org/abs/2202.03909, DOI:
   https://doi.org/10.1098/rspb.2022.1525. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Multi-Group SIR Model, Final Size Equations, and Greedy Vaccine Allocation LP

This module formalizes the $n$-group leaky-vaccine SIR epidemic model, the derivation of the
multi-group final size equation system from the differential equations, the exposure index and
transmission matrix identities, the feasible vaccine allocation polytope, the greedy
low-exposure asymptotic vaccine allocation, its optimality and uniqueness for the high-$R_0$
linear survivor optimization problem, and the concrete three-group homogeneous-mixing benchmark
from Gavish and Katriel (arXiv:2202.03909v1).

## Main declarations

* `Papers.«arxiv-2202.03909».exposureIndex`: group exposure index
  $e_j = \sigma_j \sum_k C_{jk} \eta_k$.
* `Papers.«arxiv-2202.03909».transmissionMatrix`: multi-group transmission matrix
  $D_{jk} = \sigma_j \eta_k C_{jk} / N_k$.
* `Papers.«arxiv-2202.03909».sum_mul_transmissionMatrix`: algebraic identity
  $\sum_k N_k D_{jk} = e_j$.
* `Papers.«arxiv-2202.03909».feasibleAllocations`: compact convex polytope $\mathcal{V}$ of
  vaccine allocations $\vec{v}$ satisfying $0 \le v_j \le N_j$ and $\sum_j v_j = v$.
* `Papers.«arxiv-2202.03909».asymptoticAllocation`: greedy low-exposure vaccine allocation
  $\vec{v}^*$ prioritizing groups in non-decreasing order of exposure index.
* `Papers.«arxiv-2202.03909».linearSurvivorObjective`: linear survivor objective
  $\Psi(\beta, \vec{v}) = \sum_j v_j \exp(-\varepsilon (\beta / \gamma) e_j)$.
* `Papers.«arxiv-2202.03909».isMaxOn_linearSurvivorObjective_asymptoticAllocation` and
  `Papers.«arxiv-2202.03909».eq_asymptoticAllocation_of_isMaxOn_linearSurvivorObjective`:
  optimality and uniqueness of $\vec{v}^*$ for the linear optimization problem.
* `Papers.«arxiv-2202.03909».SatisfiesMultiGroupSIR`: $n$-group SIR differential equation system
  with leaky vaccination.
* `Papers.«arxiv-2202.03909».multiGroupSIR_conservation`,
  `Papers.«arxiv-2202.03909».multiGroupSIR_S_eq`,
  `Papers.«arxiv-2202.03909».multiGroupSIR_V_eq`,
  `Papers.«arxiv-2202.03909».multiGroupSIR_finalSize_general`, and
  `Papers.«arxiv-2202.03909».multiGroupSIR_satisfiesFinalSizeEq`: conservation law, exact
  exponential trajectory laws, integral representations, and small-seed derivation of the final
  size equation system as $t \to \infty$ and $I_j(0) \to 0$.
* `Papers.«arxiv-2202.03909».SatisfiesFinalSizeEq`,
  `Papers.«arxiv-2202.03909».homogeneousMixing_finalSize_sum`, and
  `Papers.«arxiv-2202.03909».homogeneousContact_finalSize_sum`: multi-group final size system and
  its reduction under homogeneous mixing.
* `Papers.«arxiv-2202.03909».threeGroupN`, `Papers.«arxiv-2202.03909».threeGroupC`,
  `Papers.«arxiv-2202.03909».exposureIndex_threeGroup`, and
  `Papers.«arxiv-2202.03909».asymptoticAllocation_threeGroup`: concrete three-group example
  verifying the exposure indices $(9, 18, 36)$ and the low-contact priority allocation
  $(0.25, 0.15, 0)$ at vaccine coverage $v = 0.4$.

## Source correspondence

* Section 2, Equation `\label{eq:exposureIndex}` and Appendix A.2, Equation
  `\label{eq:SIexposureIndex}`: `exposureIndex`.
* Section 2, Equation `\label{opt1}`, Appendix A.2, Equation `\label{V}`, and Appendix A.3,
  Equation `\label{SIopt1}`: `feasibleAllocations`.
* Section 2, Equation `\label{eq:optimalAllocation}` and Appendix A.3, Equation
  `\label{eq:SIoptimalAllocation}`: `asymptoticAllocation`,
  `asymptoticAllocation_eq_self`, `asymptoticAllocation_eq_sub`,
  `asymptoticAllocation_eq_zero`.
* Section 5.1, Equations `\label{eq1}`--`\label{eq4}` and `\label{ic}`:
  `transmissionMatrix`, `SatisfiesMultiGroupSIR`.
* Section 5.2, Equation `\label{eq:FSE}` and Appendix A.1, Equations
  `\label{int}`--`\label{gfs}`: `multiGroupSIR_conservation`, `multiGroupSIR_S_eq`,
  `multiGroupSIR_V_eq`, `multiGroupSIR_R_sub_eq_integral`, `multiGroupSIR_S_eq_integral`,
  `multiGroupSIR_V_eq_integral`, `multiGroupSIR_finalSize_general`,
  `SatisfiesFinalSizeEq`, `multiGroupSIR_satisfiesFinalSizeEq`,
  `homogeneousMixing_finalSize_sum`, `homogeneousContact_finalSize_sum`.
* Section 5.3, Equation `\label{opt2}` and Appendix A.3, Equation `\label{SIopt2}`:
  `linearSurvivorObjective`, `sum_mul_le_asymptoticAllocation_of_antitone`,
  `isMaxOn_linearSurvivorObjective_asymptoticAllocation`,
  `eq_asymptoticAllocation_of_isMaxOn_linearSurvivorObjective`.
* Section 5.5 and Figure `\label{fig:3group}`: `threeGroupN`, `threeGroupC`,
  `exposureIndex_threeGroup`, `asymptoticAllocation_threeGroup`.
-/

public section

open Filter Topology BigOperators Matrix

namespace Papers.arxiv_2202_03909

/-! ### Exposure index and transmission matrix -/

/-- The exposure index $e_j = \sigma_j \sum_{k=1}^n C_{jk} \eta_k$ of group $j$ in an $n$-group
population with contact matrix $C$, relative susceptibilities $\sigma$, and relative
infectivities $\eta$. -/
def exposureIndex {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (σ η : Fin n → ℝ) (j : Fin n) : ℝ :=
  σ j * ∑ k, C j k * η k

/-- Unfolding lemma for `exposureIndex`. -/
theorem exposureIndex_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (σ η : Fin n → ℝ)
    (j : Fin n) :
    exposureIndex C σ η j = σ j * ∑ k, C j k * η k := by
  rfl

/-- Evaluation simp lemma for `exposureIndex`. -/
@[simp]
theorem exposureIndex_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (σ η : Fin n → ℝ)
    (j : Fin n) :
    exposureIndex C σ η j = σ j * ∑ k, C j k * η k := by
  rfl

/-- The exposure index of group $j$ is non-negative when susceptibility, contact rates, and
infectivities are non-negative. -/
theorem exposureIndex_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {σ η : Fin n → ℝ}
    {j : Fin n} (hσ : 0 ≤ σ j) (hC : ∀ k, 0 ≤ C j k) (hη : ∀ k, 0 ≤ η k) :
    0 ≤ exposureIndex C σ η j :=
  mul_nonneg hσ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hC k) (hη k))

/-- The exposure index of group $j$ is strictly positive when $\sigma_j > 0$, all contact rates
and infectivities are non-negative, and at least one group $k$ has $C_{jk} > 0$ and
$\eta_k > 0$. -/
theorem exposureIndex_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {σ η : Fin n → ℝ}
    {j : Fin n} (hσ : 0 < σ j) (hC : ∀ k, 0 ≤ C j k) (hη : ∀ k, 0 ≤ η k)
    (hk : ∃ k, 0 < C j k ∧ 0 < η k) :
    0 < exposureIndex C σ η j := by
  rcases hk with ⟨k₀, hkC, hkη⟩
  refine mul_pos hσ (Finset.sum_pos' (fun k _ ↦ mul_nonneg (hC k) (hη k)) ?_)
  exact ⟨k₀, Finset.mem_univ k₀, mul_pos hkC hkη⟩

/-- The multi-group transmission matrix $D_{jk} = \sigma_j \eta_k (C_{jk} / N_k)$ for group
population fractions $N$, susceptibilities $\sigma$, infectivities $\eta$, and contact matrix
$C$. -/
noncomputable def transmissionMatrix {n : ℕ} (N σ η : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ σ j * η k * (C j k / N k)

/-- Unfolding lemma for `transmissionMatrix`. -/
theorem transmissionMatrix_def {n : ℕ} (N σ η : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    transmissionMatrix N σ η C = Matrix.of fun j k ↦ σ j * η k * (C j k / N k) := by
  rfl

/-- Entrywise evaluation simp lemma for `transmissionMatrix`. -/
@[simp]
theorem transmissionMatrix_apply {n : ℕ} (N σ η : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    transmissionMatrix N σ η C j k = σ j * η k * (C j k / N k) := by
  rfl

/-- Every entry of the transmission matrix is non-negative when the parameters are
non-negative. -/
theorem transmissionMatrix_nonneg {n : ℕ} {N σ η : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {j k : Fin n}
    (hN : 0 ≤ N k) (hσ : 0 ≤ σ j) (hη : 0 ≤ η k) (hC : 0 ≤ C j k) :
    0 ≤ transmissionMatrix N σ η C j k :=
  mul_nonneg (mul_nonneg hσ hη) (div_nonneg hC hN)

/-- Every entry of the transmission matrix is strictly positive when the parameters are strictly
positive. -/
theorem transmissionMatrix_pos {n : ℕ} {N σ η : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {j k : Fin n}
    (hN : 0 < N k) (hσ : 0 < σ j) (hη : 0 < η k) (hC : 0 < C j k) :
    0 < transmissionMatrix N σ η C j k :=
  mul_pos (mul_pos hσ hη) (div_pos hC hN)

/-- Multiplying the $(j, k)$ entry of the transmission matrix by $N_k \neq 0$ recovers
$\sigma_j C_{jk} \eta_k$. -/
theorem mul_transmissionMatrix_apply {n : ℕ} {N σ η : Fin n → ℝ}
    (C : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) (hN : N k ≠ 0) :
    N k * transmissionMatrix N σ η C j k = σ j * (C j k * η k) := by
  simp only [transmissionMatrix_apply]
  have h1 : N k * (C j k / N k) = C j k := mul_div_cancel₀ (C j k) hN
  calc
    N k * (σ j * η k * (C j k / N k)) = σ j * (N k * (C j k / N k) * η k) := by ring
    _ = σ j * (C j k * η k) := by rw [h1]

/-- Key identity $\sum_{k=1}^n N_k D_{jk} = e_j$ relating the row sum of the population-weighted
transmission matrix to the exposure index of group $j$. -/
theorem sum_mul_transmissionMatrix {n : ℕ} {N σ η : Fin n → ℝ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hN : ∀ k, N k ≠ 0) (j : Fin n) :
    ∑ k, N k * transmissionMatrix N σ η C j k = exposureIndex C σ η j := by
  simp_rw [mul_transmissionMatrix_apply C j _ (hN _), ← Finset.mul_sum, exposureIndex_def]

/-- Commuted form $\sum_{k=1}^n D_{jk} N_k = e_j$ of the population-weighted row sum of the
transmission matrix. -/
theorem sum_transmissionMatrix_mul {n : ℕ} {N σ η : Fin n → ℝ}
    (C : Matrix (Fin n) (Fin n) ℝ) (hN : ∀ k, N k ≠ 0) (j : Fin n) :
    ∑ k, transmissionMatrix N σ η C j k * N k = exposureIndex C σ η j := by
  simp_rw [mul_comm (transmissionMatrix N σ η C j _) (N _)]
  exact sum_mul_transmissionMatrix C hN j

/-! ### Feasible vaccine allocations and the greedy low-exposure asymptotic allocation -/

/-- The feasible vaccine allocation set
$\mathcal{V} = \{\vec{v} \in \mathbb{R}^n \mid (\forall j,\, 0 \le v_j \le N_j) \land
\sum_j v_j = v\}$ for group sizes $N$ and total vaccine coverage $v$. -/
def feasibleAllocations {n : ℕ} (N : Fin n → ℝ) (v : ℝ) : Set (Fin n → ℝ) :=
  {alloc | (∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) ∧ ∑ j, alloc j = v}

/-- Unfolding lemma for `feasibleAllocations`. -/
theorem feasibleAllocations_def {n : ℕ} (N : Fin n → ℝ) (v : ℝ) :
    feasibleAllocations N v =
      {alloc | (∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) ∧ ∑ j, alloc j = v} := by
  rfl

/-- Membership characterization for `feasibleAllocations`. -/
@[simp]
theorem mem_feasibleAllocations_iff {n : ℕ} {N : Fin n → ℝ} {v : ℝ} {alloc : Fin n → ℝ} :
    alloc ∈ feasibleAllocations N v ↔
      (∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) ∧ ∑ j, alloc j = v := by
  rfl

/-- The feasible allocation set $\mathcal{V}$ is closed in $\mathbb{R}^n$. -/
theorem isClosed_feasibleAllocations {n : ℕ} (N : Fin n → ℝ) (v : ℝ) :
    IsClosed (feasibleAllocations N v) := by
  have h1 : IsClosed {alloc : Fin n → ℝ | ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦
      (isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_apply j) continuous_const)
  have hcont : Continuous (fun alloc : Fin n → ℝ ↦ ∑ j, alloc j) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_apply j).fun_add ih
  exact h1.inter (isClosed_eq hcont continuous_const)

/-- The feasible allocation set $\mathcal{V}$ is compact in $\mathbb{R}^n$. -/
theorem isCompact_feasibleAllocations {n : ℕ} (N : Fin n → ℝ) (v : ℝ) :
    IsCompact (feasibleAllocations N v) := by
  have hbox : IsCompact (Set.pi Set.univ fun j : Fin n ↦ Set.Icc 0 (N j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_feasibleAllocations N v) ?_
  intro alloc halloc j _
  exact halloc.1 j

/-- The feasible allocation set $\mathcal{V}$ is convex in $\mathbb{R}^n$. -/
theorem convex_feasibleAllocations {n : ℕ} (N : Fin n → ℝ) (v : ℝ) :
    Convex ℝ (feasibleAllocations N v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 j).1) (mul_nonneg hb (hy.1 j).1)
  · calc
      a * x j + b * y j ≤ a * N j + b * N j :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 j).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1 j).2 hb)
      _ = (a + b) * N j := (add_mul a b (N j)).symm
      _ = N j := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2]
    calc
      a * v + b * v = (a + b) * v := (add_mul a b v).symm
      _ = v := by rw [hab, one_mul]

/-- The greedy low-exposure asymptotic vaccine allocation
$v^*_j = \min(N_j, \max(0, v - \sum_{k < j} N_k))$ that allocates available vaccine supply $v$
sequentially to groups $0, 1, \dots, n - 1$. -/
def asymptoticAllocation {n : ℕ} (N : Fin n → ℝ) (v : ℝ) (j : Fin n) : ℝ :=
  min (N j) (max 0 (v - ∑ k ∈ Finset.univ.filter (· < j), N k))

/-- Unfolding lemma for `asymptoticAllocation`. -/
theorem asymptoticAllocation_def {n : ℕ} (N : Fin n → ℝ) (v : ℝ) (j : Fin n) :
    asymptoticAllocation N v j =
      min (N j) (max 0 (v - ∑ k ∈ Finset.univ.filter (· < j), N k)) := by
  rfl

/-- Evaluation simp lemma for `asymptoticAllocation`. -/
@[simp]
theorem asymptoticAllocation_apply {n : ℕ} (N : Fin n → ℝ) (v : ℝ) (j : Fin n) :
    asymptoticAllocation N v j =
      min (N j) (max 0 (v - ∑ k ∈ Finset.univ.filter (· < j), N k)) := by
  rfl

/-- Each component of the asymptotic allocation is non-negative when $N_j \ge 0$. -/
theorem asymptoticAllocation_nonneg {n : ℕ} {N : Fin n → ℝ} (v : ℝ) {j : Fin n}
    (hN : 0 ≤ N j) :
    0 ≤ asymptoticAllocation N v j :=
  le_min hN (le_max_left 0 _)

/-- Each component of the asymptotic allocation is bounded above by the group size $N_j$. -/
theorem asymptoticAllocation_le {n : ℕ} (N : Fin n → ℝ) (v : ℝ) (j : Fin n) :
    asymptoticAllocation N v j ≤ N j :=
  min_le_left (N j) _

/-- Helper identity splitting the prefix filter `{j : Fin n | j.val < m + 1}` into
`{j : Fin n | j.val < m}` and `⟨m, hm⟩`. -/
private theorem filter_val_lt_succ {n : ℕ} {m : ℕ} (hm : m < n) :
    Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) =
      insert (⟨m, hm⟩ : Fin n) (Finset.univ.filter (fun j : Fin n ↦ j.val < m)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Helper identity equating `{k : Fin n | k < ⟨m, hm⟩}` with `{k : Fin n | k.val < m}`. -/
private theorem filter_lt_mk_eq_filter_val_lt {n : ℕ} {m : ℕ} (hm : m < n) :
    Finset.univ.filter (fun k : Fin n ↦ k < (⟨m, hm⟩ : Fin n)) =
      Finset.univ.filter (fun k : Fin n ↦ k.val < m) := by
  ext k
  simp [Fin.lt_def]

/-- Prefix sum identity for `asymptoticAllocation`: for any $m \le n$, the sum of
`asymptoticAllocation N v` over groups $j < m$ equals $\min(v, \sum_{j < m} N_j)$. -/
theorem sum_filter_val_lt_asymptoticAllocation {n : ℕ} (N : Fin n → ℝ) (v : ℝ)
    (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) :
    ∀ m ≤ n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), asymptoticAllocation N v j =
        min v (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), N j)
  | 0, _ => by
      simp [hv]
  | m + 1, hm1 => by
      have hm : m < n := Nat.lt_of_succ_le hm1
      have hnotmem :
          (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < m) := by
        simp
      rw [filter_val_lt_succ hm, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
        sum_filter_val_lt_asymptoticAllocation N v hN hv m (le_of_lt hm)]
      simp only [asymptoticAllocation_apply, filter_lt_mk_eq_filter_val_lt hm]
      set S := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < m), N k
      have hNm : 0 ≤ N ⟨m, hm⟩ := hN ⟨m, hm⟩
      rcases le_total v S with hvS | hSv
      · have hmax : max 0 (v - S) = 0 := max_eq_left (sub_nonpos.mpr hvS)
        rw [hmax, min_eq_right hNm, min_eq_left hvS, zero_add,
          min_eq_left (by linarith)]
      · have hmax : max 0 (v - S) = v - S := max_eq_right (sub_nonneg.mpr hSv)
        rw [hmax, min_eq_right hSv]
        rcases le_total (N ⟨m, hm⟩) (v - S) with hNv | hvN
        · rw [min_eq_left hNv, min_eq_right (by linarith)]
        · rw [min_eq_right hvN, sub_add_cancel, min_eq_left (by linarith)]

/-- Total vaccine sum identity: when $0 \le v \le \sum_j N_j$ and $N_j \ge 0$, the asymptotic
allocation sums to $v$. -/
theorem sum_asymptoticAllocation {n : ℕ} {N : Fin n → ℝ} {v : ℝ}
    (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) (hvN : v ≤ ∑ j, N j) :
    ∑ j, asymptoticAllocation N v j = v := by
  have huniv : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j
    simp
  have h := sum_filter_val_lt_asymptoticAllocation N v hN hv n le_rfl
  rw [huniv] at h
  rw [h, min_eq_left hvN]

/-- The asymptotic allocation $\vec{v}^*$ belongs to the feasible allocation set
$\mathcal{V}$ whenever $N_j \ge 0$ and $0 \le v \le \sum_j N_j$. -/
theorem asymptoticAllocation_mem_feasibleAllocations {n : ℕ} {N : Fin n → ℝ} {v : ℝ}
    (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) (hvN : v ≤ ∑ j, N j) :
    asymptoticAllocation N v ∈ feasibleAllocations N v :=
  ⟨fun j ↦ ⟨asymptoticAllocation_nonneg v (hN j), asymptoticAllocation_le N v j⟩,
    sum_asymptoticAllocation hN hv hvN⟩

/-- Helper decomposition of the inclusive prefix sum $\sum_{k \le j} N_k$ into $N_j$ plus the
strict prefix sum $\sum_{k < j} N_k$. -/
private theorem sum_filter_le_eq_add_sum_filter_lt {n : ℕ} (N : Fin n → ℝ) (j : Fin n) :
    ∑ k ∈ Finset.univ.filter (· ≤ j), N k =
      N j + ∑ k ∈ Finset.univ.filter (· < j), N k := by
  have hfilt :
      Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_lt_or_eq, eq_comm]
    tauto
  have hnotmem : j ∉ Finset.univ.filter (· < j) := by simp
  rw [hfilt, Finset.sum_insert hnotmem]

/-- Explicit piecewise formula for `asymptoticAllocation` on fully vaccinated low-exposure
groups: if $\sum_{k \le j} N_k \le v$, then $v^*_j = N_j$. -/
theorem asymptoticAllocation_eq_self {n : ℕ} {N : Fin n → ℝ} {v : ℝ} {j : Fin n}
    (hN : 0 ≤ N j) (hle : ∑ k ∈ Finset.univ.filter (· ≤ j), N k ≤ v) :
    asymptoticAllocation N v j = N j := by
  rw [sum_filter_le_eq_add_sum_filter_lt] at hle
  simp only [asymptoticAllocation_apply]
  have h1 : N j ≤ v - ∑ k ∈ Finset.univ.filter (· < j), N k := by linarith
  rw [max_eq_right (le_trans hN h1), min_eq_left h1]

/-- Explicit piecewise formula for `asymptoticAllocation` on the transition group $j^* + 1$: if
$\sum_{k < j} N_k \le v \le \sum_{k \le j} N_k$, then $v^*_j = v - \sum_{k < j} N_k$. -/
theorem asymptoticAllocation_eq_sub {n : ℕ} {N : Fin n → ℝ} {v : ℝ} {j : Fin n}
    (hlow : ∑ k ∈ Finset.univ.filter (· < j), N k ≤ v)
    (hhigh : v ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), N k) :
    asymptoticAllocation N v j = v - ∑ k ∈ Finset.univ.filter (· < j), N k := by
  rw [sum_filter_le_eq_add_sum_filter_lt] at hhigh
  simp only [asymptoticAllocation_apply]
  rw [max_eq_right (sub_nonneg.mpr hlow), min_eq_right (by linarith)]

/-- Explicit piecewise formula for `asymptoticAllocation` on unvaccinated high-exposure groups:
if $v \le \sum_{k < j} N_k$, then $v^*_j = 0$. -/
theorem asymptoticAllocation_eq_zero {n : ℕ} {N : Fin n → ℝ} {v : ℝ} {j : Fin n}
    (hN : 0 ≤ N j) (hle : v ≤ ∑ k ∈ Finset.univ.filter (· < j), N k) :
    asymptoticAllocation N v j = 0 := by
  simp only [asymptoticAllocation_apply]
  rw [max_eq_left (sub_nonpos.mpr hle), min_eq_right hN]

/-- At index $0$, the asymptotic allocation is $\min(N_0, v)$ whenever $v \ge 0$. -/
theorem asymptoticAllocation_zero {n : ℕ} [NeZero n] (N : Fin n → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    asymptoticAllocation N v 0 = min (N 0) v := by
  simp [asymptoticAllocation_apply, max_eq_right hv]

/-- At index $0$, the asymptotic allocation is strictly positive whenever $N_0 > 0$ and
$v > 0$. -/
theorem asymptoticAllocation_zero_pos {n : ℕ} [NeZero n] {N : Fin n → ℝ} {v : ℝ}
    (hN0 : 0 < N 0) (hv : 0 < v) :
    0 < asymptoticAllocation N v 0 := by
  rw [asymptoticAllocation_zero N (le_of_lt hv)]
  exact lt_min hN0 hv

/-! ### Linear survivor optimization problem and greedy LP optimality -/

/-- Any feasible allocation has prefix sums bounded above by the corresponding prefix sums of
`asymptoticAllocation`. -/
theorem sum_filter_val_lt_le_asymptoticAllocation {n : ℕ} {N : Fin n → ℝ} {v : ℝ}
    {alloc : Fin n → ℝ} (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v)
    (halloc : alloc ∈ feasibleAllocations N v) (m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), alloc j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), asymptoticAllocation N v j := by
  rw [sum_filter_val_lt_asymptoticAllocation N v hN hv m hm, le_min_iff]
  refine ⟨?_, Finset.sum_le_sum fun j _ ↦ (halloc.1 j).2⟩
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), alloc j ≤
        ∑ j ∈ Finset.univ, alloc j :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ (halloc.1 j).1
    _ = v := halloc.2

/-- Prefix summation-by-parts lower bound: if $D_k = \sum_{j < k} (b_j - a_j) \ge 0$ for all
$k \le n$ and $w$ is antitone, then for every $m < n$,
$\sum_{j < m + 1} (b_j - a_j) w_j \ge D_{m + 1} w_m$. -/
private theorem prefix_sum_sub_mul_ge_of_antitone {n : ℕ} {a b w : Fin n → ℝ}
    (hpref : ∀ k ≤ n,
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j))
    (hw : Antitone w) :
    ∀ (m : ℕ) (hm : m < n),
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j)) *
          w ⟨m, hm⟩ ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j) * w j
  | 0, h0 => by
      have h1 :
          Finset.univ.filter (fun j : Fin n ↦ j.val < 1) = {⟨0, h0⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [h1, Finset.sum_singleton, Finset.sum_singleton]
  | m + 1, hm1 => by
      have hm : m < n := Nat.lt_of_succ_lt hm1
      have hnotmem :
          (⟨m + 1, hm1⟩ : Fin n) ∉
            Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) := by
        simp
      rw [filter_val_lt_succ hm1, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have ih := prefix_sum_sub_mul_ge_of_antitone hpref hw m hm
      have hDm1 :
          0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j) :=
        hpref (m + 1) (le_of_lt hm1)
      have hwm : w ⟨m + 1, hm1⟩ ≤ w ⟨m, hm⟩ := hw (Fin.mk_le_mk.mpr (Nat.le_succ m))
      have hstep :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j)) *
              w ⟨m + 1, hm1⟩ ≤
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j)) *
              w ⟨m, hm⟩ :=
        mul_le_mul_of_nonneg_left hwm hDm1
      linarith

/-- Greedy linear programming inequality: for any antitone weight vector $w$ and any feasible
allocation `alloc`, the weighted sum $\sum_j \mathrm{alloc}_j w_j$ is maximized by
`asymptoticAllocation N v`. -/
theorem sum_mul_le_asymptoticAllocation_of_antitone {n : ℕ} {N : Fin n → ℝ} {v : ℝ}
    {alloc w : Fin n → ℝ} (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) (hvN : v ≤ ∑ j, N j)
    (halloc : alloc ∈ feasibleAllocations N v) (hw : Antitone w) :
    ∑ j, alloc j * w j ≤ ∑ j, asymptoticAllocation N v j * w j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpref :
        ∀ k ≤ n,
          0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
            (asymptoticAllocation N v j - alloc j) := by
      intro k hk
      rw [Finset.sum_sub_distrib, sub_nonneg]
      exact sum_filter_val_lt_le_asymptoticAllocation hN hv halloc k hk
    have hm : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have h1 := prefix_sum_sub_mul_ge_of_antitone hpref hw (n - 1) hm
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hsub] at h1
    have huniv : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
      ext j
      simp
    rw [huniv] at h1
    have htot :
        ∑ j : Fin n, (asymptoticAllocation N v j - alloc j) = 0 := by
      rw [Finset.sum_sub_distrib, sum_asymptoticAllocation hN hv hvN, halloc.2, sub_self]
    rw [htot, zero_mul] at h1
    simp only [sub_mul, Finset.sum_sub_distrib, sub_nonneg] at h1
    exact h1

/-- Strict prefix summation-by-parts bound: when $w$ is strictly antitone and
$\sum_j a_j w_j = \sum_j b_j w_j$, every prefix sum difference
$\sum_{j < k} (b_j - a_j)$ vanishes. -/
private theorem prefix_sum_sub_eq_zero_of_strictAnti {n : ℕ} {a b w : Fin n → ℝ}
    (hpref : ∀ k ≤ n,
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j))
    (htot : ∑ j, a j = ∑ j, b j) (hw : StrictAnti w)
    (heq : ∑ j, a j * w j = ∑ j, b j * w j) :
    ∀ k ≤ n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j) = 0 := by
  intro k hk
  by_contra hne
  have hpos :
      0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j) :=
    lt_of_le_of_ne (hpref k hk) (Ne.symm hne)
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hempty : Finset.univ.filter (fun j : Fin n ↦ j.val < 0) = ∅ := by
      ext j
      simp
    rw [hempty, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  have hkn : k < n := by
    refine lt_of_le_of_ne hk ?_
    intro hkn_eq
    have huniv : Finset.univ.filter (fun j : Fin n ↦ j.val < k) = Finset.univ := by
      ext j
      simp [hkn_eq]
    rw [huniv, Finset.sum_sub_distrib, htot, sub_self] at hpos
    exact lt_irrefl 0 hpos
  have hkm1 : k - 1 < n := lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos) hkn
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
  have hlow := prefix_sum_sub_mul_ge_of_antitone hpref hw.antitone (k - 1) hkm1
  have hstrict_step :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j)) *
          w ⟨k, hkn⟩ <
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k - 1 + 1), (b j - a j)) *
          w ⟨k - 1, hkm1⟩ := by
    have hlt : (⟨k - 1, hkm1⟩ : Fin n) < ⟨k, hkn⟩ := by
      simp only [Fin.lt_def]
      omega
    have hwlt : w ⟨k, hkn⟩ < w ⟨k - 1, hkm1⟩ := hw hlt
    simpa [hk_eq] using mul_lt_mul_of_pos_left hwlt hpos
  have hstrict_at_k :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1), (b j - a j)) *
          w ⟨k, hkn⟩ <
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1), (b j - a j) * w j := by
    have hnotmem :
        (⟨k, hkn⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
      simp
    rw [filter_val_lt_succ hkn, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    have hlow' :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j)) *
            w ⟨k - 1, hkm1⟩ ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j) * w j := by
      simpa [hk_eq] using hlow
    have hstrict' :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j)) *
            w ⟨k, hkn⟩ <
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (b j - a j)) *
            w ⟨k - 1, hkm1⟩ := by
      simpa [hk_eq] using hstrict_step
    linarith
  have hpropagate :
      ∀ (m : ℕ) (hm : m < n), k ≤ m →
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j)) *
            w ⟨m, hm⟩ <
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j) * w j := by
    intro m
    induction m with
    | zero =>
        intro hm hkm
        omega
    | succ m ih =>
        intro hm1 hkm
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact hstrict_at_k
        · have hm : m < n := Nat.lt_of_succ_lt hm1
          have ih' := ih hm (Nat.le_of_lt_succ hlt)
          have hnotmem :
              (⟨m + 1, hm1⟩ : Fin n) ∉
                Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) := by
            simp
          rw [filter_val_lt_succ hm1, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
          have hDm1 :
              0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1),
                (b j - a j) :=
            hpref (m + 1) (le_of_lt hm1)
          have hwm : w ⟨m + 1, hm1⟩ ≤ w ⟨m, hm⟩ :=
            hw.antitone (Fin.mk_le_mk.mpr (Nat.le_succ m))
          have hstep :
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j)) *
                  w ⟨m + 1, hm1⟩ ≤
                (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1), (b j - a j)) *
                  w ⟨m, hm⟩ :=
            mul_le_mul_of_nonneg_left hwm hDm1
          linarith
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hnm1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hfin := hpropagate (n - 1) hnm1 (Nat.le_sub_one_of_lt hkn)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hsub] at hfin
  have huniv : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j
    simp
  rw [huniv, Finset.sum_sub_distrib, htot, sub_self, zero_mul] at hfin
  simp only [sub_mul, Finset.sum_sub_distrib] at hfin
  linarith

/-- Uniqueness of the greedy linear programming maximizer: if $w$ is strictly antitone and a
feasible allocation `alloc` achieves $\sum_j \mathrm{alloc}_j w_j = \sum_j v^*_j w_j$, then
$\mathrm{alloc} = \vec{v}^*$. -/
theorem eq_asymptoticAllocation_of_sum_mul_eq_of_strictAnti {n : ℕ} {N : Fin n → ℝ} {v : ℝ}
    {alloc w : Fin n → ℝ} (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) (hvN : v ≤ ∑ j, N j)
    (halloc : alloc ∈ feasibleAllocations N v) (hw : StrictAnti w)
    (heq : ∑ j, alloc j * w j = ∑ j, asymptoticAllocation N v j * w j) :
    alloc = asymptoticAllocation N v := by
  have hpref :
      ∀ k ≤ n,
        0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          (asymptoticAllocation N v j - alloc j) := by
    intro k hk
    rw [Finset.sum_sub_distrib, sub_nonneg]
    exact sum_filter_val_lt_le_asymptoticAllocation hN hv halloc k hk
  have htot : ∑ j, alloc j = ∑ j, asymptoticAllocation N v j := by
    rw [halloc.2, sum_asymptoticAllocation hN hv hvN]
  have hzero := prefix_sum_sub_eq_zero_of_strictAnti hpref htot hw heq
  ext j
  have h1 := hzero (j.val + 1) (Nat.succ_le_of_lt j.isLt)
  have h2 := hzero j.val (le_of_lt j.isLt)
  have hnotmem :
      (⟨j.val, j.isLt⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ i.val < j.val) := by
    simp
  rw [filter_val_lt_succ j.isLt, Finset.sum_insert hnotmem, h2, add_zero] at h1
  simp only [Fin.eta] at h1
  linarith

/-- The linear survivor objective
$\Psi(\beta, \vec{v}) = \sum_{j=1}^n v_j \exp(-\varepsilon (\beta / \gamma) e_j)$ that governs
the leading-order survival fraction $1 - Z(\beta, \vec{v})$ as $\beta \to \infty$. -/
noncomputable def linearSurvivorObjective {n : ℕ} (e : Fin n → ℝ) (ε β γ : ℝ)
    (alloc : Fin n → ℝ) : ℝ :=
  ∑ j, alloc j * Real.exp (-ε * (β / γ) * e j)

/-- Unfolding lemma for `linearSurvivorObjective`. -/
theorem linearSurvivorObjective_def {n : ℕ} (e : Fin n → ℝ) (ε β γ : ℝ)
    (alloc : Fin n → ℝ) :
    linearSurvivorObjective e ε β γ alloc =
      ∑ j, alloc j * Real.exp (-ε * (β / γ) * e j) := by
  rfl

/-- Evaluation simp lemma for `linearSurvivorObjective`. -/
@[simp]
theorem linearSurvivorObjective_apply {n : ℕ} (e : Fin n → ℝ) (ε β γ : ℝ)
    (alloc : Fin n → ℝ) :
    linearSurvivorObjective e ε β γ alloc =
      ∑ j, alloc j * Real.exp (-ε * (β / γ) * e j) := by
  rfl

/-- When the exposure indices $e_j$ are non-decreasing (`Monotone e`) and
$\varepsilon, \beta \ge 0$, $\gamma > 0$, the exponential survivor weights
$\exp(-\varepsilon (\beta / \gamma) e_j)$ are antitone. -/
theorem antitone_exp_neg_exposure {n : ℕ} {e : Fin n → ℝ} {ε β γ : ℝ}
    (he : Monotone e) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hγ : 0 < γ) :
    Antitone (fun j ↦ Real.exp (-ε * (β / γ) * e j)) := by
  intro i j hij
  rw [Real.exp_le_exp]
  have hcoeff : -ε * (β / γ) ≤ 0 := by
    have : 0 ≤ ε * (β / γ) := mul_nonneg hε (div_nonneg hβ (le_of_lt hγ))
    linarith
  exact mul_le_mul_of_nonpos_left (he hij) hcoeff

/-- When the exposure indices $e_j$ are strictly increasing (`StrictMono e`) and
$\varepsilon, \beta, \gamma > 0$, the exponential survivor weights
$\exp(-\varepsilon (\beta / \gamma) e_j)$ are strictly antitone. -/
theorem strictAnti_exp_neg_exposure {n : ℕ} {e : Fin n → ℝ} {ε β γ : ℝ}
    (he : StrictMono e) (hε : 0 < ε) (hβ : 0 < β) (hγ : 0 < γ) :
    StrictAnti (fun j ↦ Real.exp (-ε * (β / γ) * e j)) := by
  intro i j hij
  rw [Real.exp_lt_exp]
  have hcoeff : -ε * (β / γ) < 0 := by
    have : 0 < ε * (β / γ) := mul_pos hε (div_pos hβ hγ)
    linarith
  exact mul_lt_mul_of_neg_left (he hij) hcoeff

/-- When the exposure indices are ordered $e_0 \le e_1 \le \dots \le e_{n-1}$, the greedy
low-exposure allocation `asymptoticAllocation N v` maximizes `linearSurvivorObjective` over all
feasible vaccine allocations. -/
theorem linearSurvivorObjective_le_asymptoticAllocation {n : ℕ} {N e : Fin n → ℝ}
    {v ε β γ : ℝ} {alloc : Fin n → ℝ}
    (he : Monotone e) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) (hvN : v ≤ ∑ j, N j)
    (halloc : alloc ∈ feasibleAllocations N v) :
    linearSurvivorObjective e ε β γ alloc ≤
      linearSurvivorObjective e ε β γ (asymptoticAllocation N v) :=
  sum_mul_le_asymptoticAllocation_of_antitone hN hv hvN halloc
    (antitone_exp_neg_exposure he hε hβ hγ)

/-- `asymptoticAllocation N v` is a global maximizer of `linearSurvivorObjective e ε β γ` on
`feasibleAllocations N v` whenever $e$ is monotone. -/
theorem isMaxOn_linearSurvivorObjective_asymptoticAllocation {n : ℕ} {N e : Fin n → ℝ}
    {v ε β γ : ℝ} (he : Monotone e) (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) (hvN : v ≤ ∑ j, N j) :
    IsMaxOn (linearSurvivorObjective e ε β γ) (feasibleAllocations N v)
      (asymptoticAllocation N v) :=
  fun _ halloc ↦ linearSurvivorObjective_le_asymptoticAllocation he hε hβ hγ hN hv hvN halloc

/-- When the exposure indices are strictly increasing ($e_0 < e_1 < \dots < e_{n-1}$) and
$\varepsilon, \beta, \gamma > 0$, `asymptoticAllocation N v` is the unique maximizer of
`linearSurvivorObjective` on `feasibleAllocations N v`. -/
theorem eq_asymptoticAllocation_of_isMaxOn_linearSurvivorObjective {n : ℕ} {N e : Fin n → ℝ}
    {v ε β γ : ℝ} {alloc : Fin n → ℝ}
    (he : StrictMono e) (hε : 0 < ε) (hβ : 0 < β) (hγ : 0 < γ)
    (hN : ∀ j, 0 ≤ N j) (hv : 0 ≤ v) (hvN : v ≤ ∑ j, N j)
    (halloc : alloc ∈ feasibleAllocations N v)
    (hmax : IsMaxOn (linearSurvivorObjective e ε β γ) (feasibleAllocations N v) alloc) :
    alloc = asymptoticAllocation N v := by
  have hle1 :
      linearSurvivorObjective e ε β γ alloc ≤
        linearSurvivorObjective e ε β γ (asymptoticAllocation N v) :=
    linearSurvivorObjective_le_asymptoticAllocation he.monotone (le_of_lt hε) (le_of_lt hβ) hγ
      hN hv hvN halloc
  have hle2 :
      linearSurvivorObjective e ε β γ (asymptoticAllocation N v) ≤
        linearSurvivorObjective e ε β γ alloc :=
    hmax (asymptoticAllocation_mem_feasibleAllocations hN hv hvN)
  exact eq_asymptoticAllocation_of_sum_mul_eq_of_strictAnti hN hv hvN halloc
    (strictAnti_exp_neg_exposure he hε hβ hγ) (le_antisymm hle1 hle2)

/-! ### Multi-group SIR differential equation system and Final Size Formula derivation -/

/-- The $n$-group SIR differential equation system with leaky vaccination:
$S_j'(t) = -\beta S_j(t) \sum_k D_{jk} I_k(t)$,
$V_j'(t) = -\varepsilon \beta V_j(t) \sum_k D_{jk} I_k(t)$,
$I_j'(t) = \beta (S_j(t) + \varepsilon V_j(t)) \sum_k D_{jk} I_k(t) - \gamma I_j(t)$, and
$R_j'(t) = \gamma I_j(t)$. -/
def SatisfiesMultiGroupSIR {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ)
    (S V I R : ℝ → Fin n → ℝ) : Prop :=
  ∀ t j,
    HasDerivAt (fun s ↦ S s j) (-β * S t j * ∑ k, D j k * I t k) t ∧
    HasDerivAt (fun s ↦ V s j) (-ε * β * V t j * ∑ k, D j k * I t k) t ∧
    HasDerivAt (fun s ↦ I s j)
      (β * (S t j + ε * V t j) * ∑ k, D j k * I t k - γ * I t j) t ∧
    HasDerivAt (fun s ↦ R s j) (γ * I t j) t

/-- Unfolding lemma for `SatisfiesMultiGroupSIR`. -/
theorem satisfiesMultiGroupSIR_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ)
    (S V I R : ℝ → Fin n → ℝ) :
    SatisfiesMultiGroupSIR D β γ ε S V I R ↔
      ∀ t j,
        HasDerivAt (fun s ↦ S s j) (-β * S t j * ∑ k, D j k * I t k) t ∧
        HasDerivAt (fun s ↦ V s j) (-ε * β * V t j * ∑ k, D j k * I t k) t ∧
        HasDerivAt (fun s ↦ I s j)
          (β * (S t j + ε * V t j) * ∑ k, D j k * I t k - γ * I t j) t ∧
        HasDerivAt (fun s ↦ R s j) (γ * I t j) t := by
  rfl

/-- Groupwise population conservation for the $n$-group SIR ODE system: for every time $t$ and
group $j$, $S_j(t) + V_j(t) + I_j(t) + R_j(t) = S_j(0) + V_j(0) + I_j(0) + R_j(0)$. -/
theorem multiGroupSIR_sum_const {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R)
    (t : ℝ) (j : Fin n) :
    S t j + V t j + I t j + R t j = S 0 j + V 0 j + I 0 j + R 0 j := by
  let f : ℝ → ℝ := fun s ↦ S s j + V s j + I s j + R s j
  have hf : ∀ s, HasDerivAt f 0 s := by
    intro s
    obtain ⟨hS, hV, hI, hR⟩ := hSIR s j
    have hsum := ((hS.add hV).add hI).add hR
    have h0 :
        -β * S s j * ∑ k, D j k * I s k + -ε * β * V s j * ∑ k, D j k * I s k +
            (β * (S s j + ε * V s j) * ∑ k, D j k * I s k - γ * I s j) +
          γ * I s j = 0 := by
      ring
    rw [← h0]
    exact hsum
  have hdiff : Differentiable ℝ f := fun s ↦ (hf s).differentiableAt
  have hderiv : ∀ s, deriv f s = 0 := fun s ↦ (hf s).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Groupwise population conservation with initial group fractions $N_j$: if
$S_j(0) + V_j(0) + I_j(0) + R_j(0) = N_j$, then $S_j(t) + V_j(t) + I_j(t) + R_j(t) = N_j$ for
all $t$. -/
theorem multiGroupSIR_conservation {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} {N : Fin n → ℝ}
    (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R)
    (hN : ∀ j, S 0 j + V 0 j + I 0 j + R 0 j = N j) (t : ℝ) (j : Fin n) :
    S t j + V t j + I t j + R t j = N j := by
  rw [multiGroupSIR_sum_const hSIR t j, hN j]

/-- Exact trajectory formula for unvaccinated susceptibles in the $n$-group SIR system:
$S_j(t) = S_j(0) \exp(-(\beta / \gamma) \sum_k D_{jk} (R_k(t) - R_k(0)))$. -/
theorem multiGroupSIR_S_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R)
    (hγ : γ ≠ 0) (t : ℝ) (j : Fin n) :
    S t j = S 0 j * Real.exp (-(β / γ) * ∑ k, D j k * (R t k - R 0 k)) := by
  let E : ℝ → ℝ := fun s ↦ (β / γ) * ∑ k, D j k * (R s k - R 0 k)
  let g : ℝ → ℝ := fun s ↦ S s j * Real.exp (E s)
  have hE : ∀ s, HasDerivAt E (β * ∑ k, D j k * I s k) s := by
    intro s
    have hsum :
        HasDerivAt (fun τ ↦ ∑ k, D j k * (R τ k - R 0 k))
          (∑ k, D j k * (γ * I s k)) s :=
      HasDerivAt.fun_sum fun k _ ↦
        ((hSIR s k).2.2.2.sub_const (R 0 k)).const_mul (D j k)
    have hmul : HasDerivAt E ((β / γ) * ∑ k, D j k * (γ * I s k)) s :=
      hsum.const_mul (β / γ)
    have hderiv_eq : (β / γ) * ∑ k, D j k * (γ * I s k) = β * ∑ k, D j k * I s k := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        β / γ * (D j k * (γ * I s k)) = (β / γ * γ) * (D j k * I s k) := by ring
        _ = β * (D j k * I s k) := by rw [div_mul_cancel₀ β hγ]
    rw [← hderiv_eq]
    exact hmul
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hprod := (hSIR s j).1.mul (hE s).exp
    have h0 :
        -β * S s j * (∑ k, D j k * I s k) * Real.exp (E s) +
            S s j * (Real.exp (E s) * (β * ∑ k, D j k * I s k)) = 0 := by
      ring
    rw [← h0]
    exact hprod
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = S 0 j := by simp [g, E]
  rw [hg0] at hconst
  calc
    S t j = g t * Real.exp (-E t) := by
      simp only [g, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = S 0 j * Real.exp (-(β / γ) * ∑ k, D j k * (R t k - R 0 k)) := by
      rw [hconst]
      simp [E, neg_mul]

/-- Exact trajectory formula for vaccinated individuals in the $n$-group SIR system:
$V_j(t) = V_j(0) \exp(-\varepsilon (\beta / \gamma) \sum_k D_{jk} (R_k(t) - R_k(0)))$. -/
theorem multiGroupSIR_V_eq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R)
    (hγ : γ ≠ 0) (t : ℝ) (j : Fin n) :
    V t j = V 0 j * Real.exp (-ε * (β / γ) * ∑ k, D j k * (R t k - R 0 k)) := by
  let E : ℝ → ℝ := fun s ↦ ε * (β / γ) * ∑ k, D j k * (R s k - R 0 k)
  let g : ℝ → ℝ := fun s ↦ V s j * Real.exp (E s)
  have hE : ∀ s, HasDerivAt E (ε * β * ∑ k, D j k * I s k) s := by
    intro s
    have hsum :
        HasDerivAt (fun τ ↦ ∑ k, D j k * (R τ k - R 0 k))
          (∑ k, D j k * (γ * I s k)) s :=
      HasDerivAt.fun_sum fun k _ ↦
        ((hSIR s k).2.2.2.sub_const (R 0 k)).const_mul (D j k)
    have hmul : HasDerivAt E (ε * (β / γ) * ∑ k, D j k * (γ * I s k)) s :=
      hsum.const_mul (ε * (β / γ))
    have hderiv_eq :
        ε * (β / γ) * ∑ k, D j k * (γ * I s k) = ε * β * ∑ k, D j k * I s k := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        ε * (β / γ) * (D j k * (γ * I s k)) = ε * (β / γ * γ) * (D j k * I s k) := by ring
        _ = ε * β * (D j k * I s k) := by rw [div_mul_cancel₀ β hγ]
    rw [← hderiv_eq]
    exact hmul
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hprod := (hSIR s j).2.1.mul (hE s).exp
    have h0 :
        -ε * β * V s j * (∑ k, D j k * I s k) * Real.exp (E s) +
            V s j * (Real.exp (E s) * (ε * β * ∑ k, D j k * I s k)) = 0 := by
      ring
    rw [← h0]
    exact hprod
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = V 0 j := by simp [g, E]
  rw [hg0] at hconst
  calc
    V t j = g t * Real.exp (-E t) := by
      simp only [g, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = V 0 j * Real.exp (-ε * (β / γ) * ∑ k, D j k * (R t k - R 0 k)) := by
      rw [hconst]
      simp [E, neg_mul]

/-- Integral representation of cumulative recoveries:
$R_j(t) - R_j(0) = \gamma \int_0^t I_j(s)\,ds$. -/
theorem multiGroupSIR_R_sub_eq_integral {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R)
    (j : Fin n) (hI : Continuous fun s ↦ I s j) (t : ℝ) :
    R t j - R 0 j = γ * ∫ s in (0 : ℝ)..t, I s j := by
  have hint : IntervalIntegrable (fun s ↦ γ * I s j) MeasureTheory.volume 0 t :=
    (continuous_const.mul hI).intervalIntegrable 0 t
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hSIR s j).2.2.2) hint
  rw [← hftc, intervalIntegral.integral_const_mul]

/-- Integral form of the susceptible trajectory:
$S_j(t) = S_j(0) \exp(-\beta \sum_k D_{jk} \int_0^t I_k(s)\,ds)$. -/
theorem multiGroupSIR_S_eq_integral {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R)
    (hγ : γ ≠ 0) (hI : ∀ k, Continuous fun s ↦ I s k) (t : ℝ) (j : Fin n) :
    S t j = S 0 j * Real.exp (-β * ∑ k, D j k * ∫ s in (0 : ℝ)..t, I s k) := by
  rw [multiGroupSIR_S_eq hSIR hγ t j]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multiGroupSIR_R_sub_eq_integral hSIR k (hI k) t]
  calc
    -(β / γ) * (D j k * (γ * ∫ s in (0 : ℝ)..t, I s k)) =
        -(β / γ * γ) * (D j k * ∫ s in (0 : ℝ)..t, I s k) := by ring
    _ = -β * (D j k * ∫ s in (0 : ℝ)..t, I s k) := by rw [div_mul_cancel₀ β hγ]

/-- Integral form of the vaccinated trajectory:
$V_j(t) = V_j(0) \exp(-\varepsilon \beta \sum_k D_{jk} \int_0^t I_k(s)\,ds)$. -/
theorem multiGroupSIR_V_eq_integral {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R)
    (hγ : γ ≠ 0) (hI : ∀ k, Continuous fun s ↦ I s k) (t : ℝ) (j : Fin n) :
    V t j = V 0 j * Real.exp (-ε * β * ∑ k, D j k * ∫ s in (0 : ℝ)..t, I s k) := by
  rw [multiGroupSIR_V_eq hSIR hγ t j]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multiGroupSIR_R_sub_eq_integral hSIR k (hI k) t]
  calc
    -ε * (β / γ) * (D j k * (γ * ∫ s in (0 : ℝ)..t, I s k)) =
        -ε * (β / γ * γ) * (D j k * ∫ s in (0 : ℝ)..t, I s k) := by ring
    _ = -ε * β * (D j k * ∫ s in (0 : ℝ)..t, I s k) := by rw [div_mul_cancel₀ β hγ]

/-- General post-vaccination final size equation derived from the $n$-group SIR ODE system: as
$t \to \infty$, if $I_j(t) \to 0$ and $R_j(t) \to R_{\infty, j}$, then the post-vaccination
attack sizes $z_j = R_{\infty, j} - R_j(0)$ satisfy
$N_j - R_j(0) - z_j = S_j(0) \exp(-(\beta / \gamma) \sum_k D_{jk} z_k) +
V_j(0) \exp(-\varepsilon (\beta / \gamma) \sum_k D_{jk} z_k)$. -/
theorem multiGroupSIR_finalSize_general {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ℝ → Fin n → ℝ} {N R_inf : Fin n → ℝ}
    (hSIR : SatisfiesMultiGroupSIR D β γ ε S V I R) (hγ : γ ≠ 0)
    (hN : ∀ j, S 0 j + V 0 j + I 0 j + R 0 j = N j)
    (hI_lim : ∀ j, Tendsto (fun t ↦ I t j) atTop (nhds 0))
    (hR_lim : ∀ j, Tendsto (fun t ↦ R t j) atTop (nhds (R_inf j))) (j : Fin n) :
    N j - R 0 j - (R_inf j - R 0 j) =
      S 0 j * Real.exp (-(β / γ) * ∑ k, D j k * (R_inf k - R 0 k)) +
        V 0 j * Real.exp (-ε * (β / γ) * ∑ k, D j k * (R_inf k - R 0 k)) := by
  have hident :
      ∀ t,
        N j - I t j - R t j =
          S 0 j * Real.exp (-(β / γ) * ∑ k, D j k * (R t k - R 0 k)) +
            V 0 j * Real.exp (-ε * (β / γ) * ∑ k, D j k * (R t k - R 0 k)) := by
    intro t
    have hcons := multiGroupSIR_conservation hSIR hN t j
    have hS := multiGroupSIR_S_eq hSIR hγ t j
    have hV := multiGroupSIR_V_eq hSIR hγ t j
    linarith
  have hLHS :
      Tendsto (fun t ↦ N j - I t j - R t j) atTop
        (nhds (N j - R 0 j - (R_inf j - R 0 j))) := by
    have h1 :
        Tendsto (fun t ↦ N j - I t j - R t j) atTop (nhds (N j - 0 - R_inf j)) :=
      ((tendsto_const_nhds (x := N j)).sub (hI_lim j)).sub (hR_lim j)
    have heq : N j - 0 - R_inf j = N j - R 0 j - (R_inf j - R 0 j) := by ring
    rw [← heq]
    exact h1
  have hsum :
      Tendsto (fun t ↦ ∑ k, D j k * (R t k - R 0 k)) atTop
        (nhds (∑ k, D j k * (R_inf k - R 0 k))) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (((hR_lim k).sub tendsto_const_nhds).const_mul (D j k)).add ih
  have hRHS :
      Tendsto
        (fun t ↦
          S 0 j * Real.exp (-(β / γ) * ∑ k, D j k * (R t k - R 0 k)) +
            V 0 j * Real.exp (-ε * (β / γ) * ∑ k, D j k * (R t k - R 0 k)))
        atTop
        (nhds
          (S 0 j * Real.exp (-(β / γ) * ∑ k, D j k * (R_inf k - R 0 k)) +
            V 0 j * Real.exp (-ε * (β / γ) * ∑ k, D j k * (R_inf k - R 0 k)))) := by
    have hS_lim :=
      ((hsum.const_mul (-(β / γ))).rexp).const_mul (S 0 j)
    have hV_lim :=
      ((hsum.const_mul (-ε * (β / γ))).rexp).const_mul (V 0 j)
    exact hS_lim.add hV_lim
  simp_rw [hident] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- The right-hand side of the $n$-group final size equation for group $j$:
$(N_j - v_j) \exp(-(\beta / \gamma) \sum_k D_{jk} z_k) +
v_j \exp(-\varepsilon (\beta / \gamma) \sum_k D_{jk} z_k)$. -/
noncomputable def finalSizeRHS {n : ℕ} (N : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (β γ ε : ℝ) (alloc z : Fin n → ℝ) (j : Fin n) : ℝ :=
  (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z k) +
    alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k)

/-- Unfolding lemma for `finalSizeRHS`. -/
theorem finalSizeRHS_def {n : ℕ} (N : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (β γ ε : ℝ) (alloc z : Fin n → ℝ) (j : Fin n) :
    finalSizeRHS N D β γ ε alloc z j =
      (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z k) +
        alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) := by
  rfl

/-- Evaluation simp lemma for `finalSizeRHS`. -/
@[simp]
theorem finalSizeRHS_apply {n : ℕ} (N : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (β γ ε : ℝ) (alloc z : Fin n → ℝ) (j : Fin n) :
    finalSizeRHS N D β γ ε alloc z j =
      (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z k) +
        alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) := by
  rfl

/-- The fixed-point map $T_j(z) = N_j - \mathrm{finalSizeRHS}_j(z)$ whose fixed points are the
solutions of the multi-group final size equation system. -/
noncomputable def finalSizeFixedPointMap {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc z : Fin n → ℝ) (j : Fin n) : ℝ :=
  N j - finalSizeRHS N D β γ ε alloc z j

/-- Unfolding lemma for `finalSizeFixedPointMap`. -/
theorem finalSizeFixedPointMap_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc z : Fin n → ℝ) (j : Fin n) :
    finalSizeFixedPointMap N D β γ ε alloc z j =
      N j - finalSizeRHS N D β γ ε alloc z j := by
  rfl

/-- Evaluation simp lemma for `finalSizeFixedPointMap`. -/
@[simp]
theorem finalSizeFixedPointMap_apply {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc z : Fin n → ℝ) (j : Fin n) :
    finalSizeFixedPointMap N D β γ ε alloc z j =
      N j - finalSizeRHS N D β γ ε alloc z j := by
  rfl

/-- Predicate stating that the group attack size vector $z \in \mathbb{R}^n$ satisfies the
multi-group final size equation system $N_j - z_j = \mathrm{finalSizeRHS}_j(z)$ for all
$j$. -/
def SatisfiesFinalSizeEq {n : ℕ} (N : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (β γ ε : ℝ) (alloc z : Fin n → ℝ) : Prop :=
  ∀ j, N j - z j = finalSizeRHS N D β γ ε alloc z j

/-- Unfolding lemma for `SatisfiesFinalSizeEq`. -/
theorem satisfiesFinalSizeEq_def {n : ℕ} (N : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (β γ ε : ℝ) (alloc z : Fin n → ℝ) :
    SatisfiesFinalSizeEq N D β γ ε alloc z ↔
      ∀ j, N j - z j = finalSizeRHS N D β γ ε alloc z j := by
  rfl

/-- Equivalence between `SatisfiesFinalSizeEq` and the fixed-point equation
`finalSizeFixedPointMap N D β γ ε alloc z = z`. -/
theorem satisfiesFinalSizeEq_iff_fixedPoint {n : ℕ} {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc z : Fin n → ℝ} :
    SatisfiesFinalSizeEq N D β γ ε alloc z ↔
      finalSizeFixedPointMap N D β γ ε alloc z = z := by
  rw [satisfiesFinalSizeEq_def, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [finalSizeFixedPointMap_apply, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm (z j),
    eq_comm]

/-- Derivation of the standard multi-group final size equation system from the SIR differential
equations in the small-seed limit $I_j(0) \to 0$ with $R_j(0) = 0$, $V_j(0) = v_j$, and
$S_j(0) = N_j - v_j - I_j(0)$. -/
theorem multiGroupSIR_satisfiesFinalSizeEq {n : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ}
    {S V I R : ι → ℝ → Fin n → ℝ} {N alloc z : Fin n → ℝ} {R_inf : ι → Fin n → ℝ}
    (hSIR : ∀ᶠ m in l, SatisfiesMultiGroupSIR D β γ ε (S m) (V m) (I m) (R m))
    (hγ : γ ≠ 0)
    (hS0 : ∀ᶠ m in l, ∀ j, S m 0 j = N j - alloc j - I m 0 j)
    (hV0 : ∀ᶠ m in l, ∀ j, V m 0 j = alloc j)
    (hR0 : ∀ᶠ m in l, ∀ j, R m 0 j = 0)
    (hI_lim : ∀ᶠ m in l, ∀ j, Tendsto (fun t ↦ I m t j) atTop (𝓝 0))
    (hR_lim : ∀ᶠ m in l, ∀ j, Tendsto (fun t ↦ R m t j) atTop (𝓝 (R_inf m j)))
    (hI0_lim : ∀ j, Tendsto (fun m ↦ I m 0 j) l (𝓝 0))
    (hz_lim : ∀ j, Tendsto (fun m ↦ R_inf m j) l (𝓝 (z j))) :
    SatisfiesFinalSizeEq N D β γ ε alloc z := by
  intro j
  have hev :
      ∀ᶠ m in l,
        N j - R_inf m j =
          (N j - alloc j - I m 0 j) * Real.exp (-(β / γ) * ∑ k, D j k * R_inf m k) +
            alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * R_inf m k) := by
    filter_upwards [hSIR, hS0, hV0, hR0, hI_lim, hR_lim] with
      m hmSIR hmS0 hmV0 hmR0 hmI hmR
    have hN : ∀ k, S m 0 k + V m 0 k + I m 0 k + R m 0 k = N k := fun k ↦ by
      rw [hmS0 k, hmV0 k, hmR0 k]; ring
    have hgen := multiGroupSIR_finalSize_general hmSIR hγ hN hmI hmR j
    simp only [hmR0, sub_zero, hmS0, hmV0] at hgen
    exact hgen
  have hLHS : Tendsto (fun m ↦ N j - R_inf m j) l (𝓝 (N j - z j)) :=
    tendsto_const_nhds.sub (hz_lim j)
  have hsum : Tendsto (fun m ↦ ∑ k, D j k * R_inf m k) l (𝓝 (∑ k, D j k * z k)) := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact ((hz_lim k).const_mul (D j k)).add ih
  have hRHS :
      Tendsto
        (fun m ↦
          (N j - alloc j - I m 0 j) * Real.exp (-(β / γ) * ∑ k, D j k * R_inf m k) +
            alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * R_inf m k))
        l (𝓝 (finalSizeRHS N D β γ ε alloc z j)) := by
    have h1 :
        Tendsto
          (fun m ↦
            (N j - alloc j - I m 0 j) * Real.exp (-(β / γ) * ∑ k, D j k * R_inf m k))
          l (𝓝 ((N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z k))) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub (hI0_lim j)).mul (hsum.const_mul (-(β / γ))).rexp
    have h2 :
        Tendsto (fun m ↦ alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * R_inf m k)) l
          (𝓝 (alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k))) :=
      tendsto_const_nhds.mul (hsum.const_mul (-ε * (β / γ))).rexp
    simpa only [finalSizeRHS_apply] using h1.add h2
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

/-- Homogeneous mixing reduction of the multi-group final size equations when susceptibility is
encoded in $\sigma$ and the contact matrix satisfies $C_{jk} = c N_k$ (so $D_{jk} = \sigma_j c$):
summing the $n$ final size equations yields the scalar equation for the total attack rate
$Z = \sum_j z_j$:
$1 - Z = \sum_j ((N_j - v_j) \exp(-(c \beta \sigma_j / \gamma) Z) +
v_j \exp(-\varepsilon (c \beta \sigma_j / \gamma) Z))$. -/
theorem homogeneousMixing_finalSize_sum {n : ℕ} {N σ η : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {c β γ ε : ℝ} {alloc z : Fin n → ℝ}
    (hC : ∀ j k, C j k = c * N k) (hη : ∀ k, η k = 1)
    (hN_ne : ∀ k, N k ≠ 0) (hN_sum : ∑ j, N j = 1)
    (hz : SatisfiesFinalSizeEq N (transmissionMatrix N σ η C) β γ ε alloc z) :
    1 - ∑ j, z j =
      ∑ j,
        ((N j - alloc j) * Real.exp (-(c * β * σ j / γ) * ∑ k, z k) +
          alloc j * Real.exp (-ε * (c * β * σ j / γ) * ∑ k, z k)) := by
  have hD : ∀ j k, transmissionMatrix N σ η C j k = c * σ j := by
    intro j k
    simp only [transmissionMatrix_apply, hη k, mul_one, hC j k,
      mul_div_cancel_right₀ _ (hN_ne k)]
    ring
  have hsum_eq :
      ∑ j, (N j - z j) = ∑ j, finalSizeRHS N (transmissionMatrix N σ η C) β γ ε alloc z j :=
    Finset.sum_congr rfl fun j _ ↦ hz j
  rw [Finset.sum_sub_distrib, hN_sum] at hsum_eq
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [finalSizeRHS_apply]
  have hrow :
      ∑ k, transmissionMatrix N σ η C j k * z k = c * σ j * ∑ k, z k := by
    simp_rw [hD, ← Finset.mul_sum]
  rw [hrow]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

/-- Variant of the homogeneous mixing final size reduction when group heterogeneity is written
in the contact matrix $C_{jk} = \sigma_j c N_k$ with unit relative susceptibility
(so $D_{jk} = \sigma_j c$). -/
theorem homogeneousContact_finalSize_sum {n : ℕ} {N σ η : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {c β γ ε : ℝ} {alloc z : Fin n → ℝ}
    (hC : ∀ j k, C j k = σ j * c * N k) (hη : ∀ k, η k = 1)
    (hN_ne : ∀ k, N k ≠ 0) (hN_sum : ∑ j, N j = 1)
    (hz : SatisfiesFinalSizeEq N (transmissionMatrix N (fun _ ↦ 1) η C) β γ ε alloc z) :
    1 - ∑ j, z j =
      ∑ j,
        ((N j - alloc j) * Real.exp (-(c * β * σ j / γ) * ∑ k, z k) +
          alloc j * Real.exp (-ε * (c * β * σ j / γ) * ∑ k, z k)) := by
  have hD : ∀ j k, transmissionMatrix N (fun _ ↦ 1) η C j k = c * σ j := by
    intro j k
    simp only [transmissionMatrix_apply, hη k, mul_one, hC j k,
      mul_div_cancel_right₀ _ (hN_ne k)]
    ring
  have hsum_eq :
      ∑ j, (N j - z j) =
        ∑ j, finalSizeRHS N (transmissionMatrix N (fun _ ↦ 1) η C) β γ ε alloc z j :=
    Finset.sum_congr rfl fun j _ ↦ hz j
  rw [Finset.sum_sub_distrib, hN_sum] at hsum_eq
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [finalSizeRHS_apply]
  have hrow :
      ∑ k, transmissionMatrix N (fun _ ↦ 1) η C j k * z k = c * σ j * ∑ k, z k := by
    simp_rw [hD, ← Finset.mul_sum]
  rw [hrow]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

/-! ### Concrete Three-Group Homogeneous-Mixing Benchmark -/

/-- Population group fractions $N = (0.25, 0.5, 0.25)$ for the three-group random-mixing example
with low-contact, medium-contact, and high-contact groups. -/
noncomputable def threeGroupN : Fin 3 → ℝ :=
  ![1 / 4, 1 / 2, 1 / 4]

/-- Unfolding lemma for `threeGroupN`. -/
theorem threeGroupN_def : threeGroupN = ![1 / 4, 1 / 2, 1 / 4] := by
  rfl

/-- Evaluation simp lemma for `threeGroupN` at group $0$. -/
@[simp]
theorem threeGroupN_zero : threeGroupN 0 = 1 / 4 := by
  rfl

/-- Evaluation simp lemma for `threeGroupN` at group $1$. -/
@[simp]
theorem threeGroupN_one : threeGroupN 1 = 1 / 2 := by
  rfl

/-- Evaluation simp lemma for `threeGroupN` at group $2$. -/
@[simp]
theorem threeGroupN_two : threeGroupN 2 = 1 / 4 := by
  rfl

/-- Contact matrix $C = \begin{pmatrix} 1 & 4 & 4 \\ 2 & 8 & 8 \\ 4 & 16 & 16 \end{pmatrix}$ for
the three-group example. -/
def threeGroupC : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 4, 4], ![2, 8, 8], ![4, 16, 16]]

/-- Unfolding lemma for `threeGroupC`. -/
theorem threeGroupC_def :
    threeGroupC = Matrix.of ![![1, 4, 4], ![2, 8, 8], ![4, 16, 16]] := by
  rfl

/-- Entrywise evaluation simp lemma for `threeGroupC`. -/
@[simp]
theorem threeGroupC_apply (j k : Fin 3) :
    threeGroupC j k = (![![1, 4, 4], ![2, 8, 8], ![4, 16, 16]] : Fin 3 → Fin 3 → ℝ) j k := by
  rfl

/-- Uniform relative susceptibility profile $\sigma = (1, 1, 1)$ for the three-group example. -/
def threeGroupSigma : Fin 3 → ℝ :=
  fun _ ↦ 1

/-- Unfolding lemma for `threeGroupSigma`. -/
theorem threeGroupSigma_def : threeGroupSigma = fun _ ↦ 1 := by
  rfl

/-- Evaluation simp lemma for `threeGroupSigma`. -/
@[simp]
theorem threeGroupSigma_apply (j : Fin 3) : threeGroupSigma j = 1 := by
  rfl

/-- Uniform relative infectivity profile $\eta = (1, 1, 1)$ for the three-group example. -/
def threeGroupEta : Fin 3 → ℝ :=
  fun _ ↦ 1

/-- Unfolding lemma for `threeGroupEta`. -/
theorem threeGroupEta_def : threeGroupEta = fun _ ↦ 1 := by
  rfl

/-- Evaluation simp lemma for `threeGroupEta`. -/
@[simp]
theorem threeGroupEta_apply (j : Fin 3) : threeGroupEta j = 1 := by
  rfl

/-- The group fractions in the three-group example sum to $1$. -/
theorem sum_threeGroupN : ∑ j : Fin 3, threeGroupN j = 1 := by
  simp [threeGroupN, Fin.sum_univ_three]
  norm_num

/-- Every group fraction in the three-group example is non-negative. -/
theorem threeGroupN_nonneg (j : Fin 3) : 0 ≤ threeGroupN j := by
  fin_cases j <;> simp [threeGroupN]

/-- Exact exposure indices $(e_0, e_1, e_2) = (9, 18, 36)$ for the low-contact, medium-contact,
and high-contact groups in the three-group example. -/
theorem exposureIndex_threeGroup :
    exposureIndex threeGroupC threeGroupSigma threeGroupEta 0 = 9 ∧
    exposureIndex threeGroupC threeGroupSigma threeGroupEta 1 = 18 ∧
    exposureIndex threeGroupC threeGroupSigma threeGroupEta 2 = 36 := by
  simp [exposureIndex, threeGroupC, Fin.sum_univ_three]
  norm_num

/-- The exposure indices in the three-group example are strictly increasing:
$e_0 = 9 < e_1 = 18 < e_2 = 36$. -/
theorem strictMono_exposureIndex_threeGroup :
    StrictMono (exposureIndex threeGroupC threeGroupSigma threeGroupEta) := by
  obtain ⟨h0, h1, h2⟩ := exposureIndex_threeGroup
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> norm_num

/-- At $40\%$ vaccine coverage ($v = 2/5$), the greedy low-exposure asymptotic vaccine allocation
for the three-group example allocates $(1/4, 3/20, 0) = (0.25, 0.15, 0)$: the low-contact group
$0$ is fully vaccinated, the medium-contact group $1$ receives the remaining $15\%$ coverage, and
the high-contact group $2$ is left completely unvaccinated. -/
theorem asymptoticAllocation_threeGroup :
    asymptoticAllocation threeGroupN (2 / 5) 0 = 1 / 4 ∧
    asymptoticAllocation threeGroupN (2 / 5) 1 = 3 / 20 ∧
    asymptoticAllocation threeGroupN (2 / 5) 2 = 0 := by
  have hfilt0 : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by
    ext k
    fin_cases k <;> simp
  have hfilt1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by
    ext k
    fin_cases k <;> simp
  have hfilt2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by
    ext k
    fin_cases k <;> simp
  simp only [asymptoticAllocation_apply, hfilt0, hfilt1, hfilt2, Finset.sum_empty,
    Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [threeGroupN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

end Papers.arxiv_2202_03909
