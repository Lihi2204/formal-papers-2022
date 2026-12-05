module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Wen Li, Hehui Wang, "The
   perturbation bound of the extended vertical linear complementarity problem",
   arXiv:2210.01268, https://arxiv.org/abs/2210.01268. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Extended Vertical Linear Complementarity Problem: Models, Row $\mathcal{W}$-Property, and Norms

This module defines the componentwise vector lattice operations, the extended vertical linear
complementarity problem (EVLCP) and vertical linear complementarity problem (VLCP) solution
predicates, the diagonal partition set $\mathcal{D}$, the weighted matrix sum $S_{\mathbf{M}}$,
the row $\mathcal{W}$-property, and the vector/matrix operator $p$-norms ($p \ge 1$) from
Section 1 of Wu, Li, and Wang (`arXiv:2210.01268v1`).

## Main declarations

* `Papers.arxiv_2210_01268.vecMin`, `Papers.arxiv_2210_01268.vecMax`: componentwise minimum
  and maximum of a finite tuple of vectors.
* `Papers.arxiv_2210_01268.IsEVLCPSolution`, `Papers.arxiv_2210_01268.IsVLCPSolution`:
  solutions of the extended vertical linear complementarity problem $\mathrm{EVLCP}(\mathbf{M},
  \mathbf{q})$ and vertical linear complementarity problem $\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$.
* `Papers.arxiv_2210_01268.diagPartitionSet`, `Papers.arxiv_2210_01268.weightedSumMatrix`,
  `Papers.arxiv_2210_01268.HasRowWProperty`: the diagonal partition set $\mathcal{D}$, weighted
  matrix sum $S_{\mathbf{M}}$, and row $\mathcal{W}$-property.
* `Papers.arxiv_2210_01268.vecLpNorm`, `Papers.arxiv_2210_01268.matLpNorm`: vector $p$-norm
  and subordinate matrix operator $p$-norm for $p \ge 1$.
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix Complementarity
open scoped ENNReal NNReal BigOperators

/-! ### Componentwise Vector Operations and Complementarity Models -/

section VectorOps

variable {ι : Type*}

/-- Componentwise positive part $q_+ = \max(0, q)$ of a real vector $q$. -/
def vecPosPart (q : ι → ℝ) : ι → ℝ :=
  fun s ↦ max 0 (q s)

theorem vecPosPart_def (q : ι → ℝ) : vecPosPart q = fun s ↦ max 0 (q s) := by rfl

@[simp]
theorem vecPosPart_apply (q : ι → ℝ) (s : ι) : vecPosPart q s = max 0 (q s) := by rfl

@[simp]
theorem vecPosPart_zero : vecPosPart (0 : ι → ℝ) = 0 := by
  ext s; simp

theorem vecPosPart_nonneg (q : ι → ℝ) (s : ι) : 0 ≤ vecPosPart q s :=
  le_max_left 0 (q s)

theorem le_vecPosPart (q : ι → ℝ) (s : ι) : q s ≤ vecPosPart q s :=
  le_max_right 0 (q s)

/-- Componentwise negative part $q_- = \max(0, -q)$ of a real vector $q$. -/
def vecNegPart (q : ι → ℝ) : ι → ℝ :=
  fun s ↦ max 0 (-q s)

theorem vecNegPart_def (q : ι → ℝ) : vecNegPart q = fun s ↦ max 0 (-q s) := by rfl

@[simp]
theorem vecNegPart_apply (q : ι → ℝ) (s : ι) : vecNegPart q s = max 0 (-q s) := by rfl

theorem vecNegPart_eq_vecPosPart_neg (q : ι → ℝ) : vecNegPart q = vecPosPart (-q) := by rfl

theorem vecPosPart_sub_self (q : ι → ℝ) : vecPosPart q - q = vecPosPart (-q) := by
  ext s
  simp only [Pi.sub_apply, vecPosPart_apply, Pi.neg_apply]
  rcases le_total 0 (q s) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_self]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub]

/-- The all-ones vector $e = (1, 1, \dots, 1)^T$. -/
def onesVec (ι : Type*) : ι → ℝ :=
  fun _ ↦ 1

theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := by rfl

@[simp]
theorem onesVec_apply (s : ι) : onesVec ι s = 1 := by rfl

/-- Componentwise minimum $\min_{0 \le i \le k} r_i$ of a tuple of $k + 1$ vectors. -/
def vecMin {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) : ι → ℝ :=
  fun s ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ r i s)

theorem vecMin_def {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) :
    vecMin r = fun s ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ r i s) := by rfl

@[simp]
theorem vecMin_apply {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) (s : ι) :
    vecMin r s = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ r i s) := by rfl

theorem vecMin_le {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) (i : Fin (k + 1)) (s : ι) :
    vecMin r s ≤ r i s := by
  rw [vecMin_apply]
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem le_vecMin_iff {k : ℕ} {r : Fin (k + 1) → (ι → ℝ)} {s : ι} {c : ℝ} :
    c ≤ vecMin r s ↔ ∀ i : Fin (k + 1), c ≤ r i s := by
  simp [vecMin_apply]

theorem vecMin_le_iff {k : ℕ} {r : Fin (k + 1) → (ι → ℝ)} {s : ι} {c : ℝ} :
    vecMin r s ≤ c ↔ ∃ i : Fin (k + 1), r i s ≤ c := by
  simp [vecMin_apply]

theorem exists_eq_vecMin {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) (s : ι) :
    ∃ i : Fin (k + 1), r i s = vecMin r s := by
  rw [vecMin_apply]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin (k + 1) ↦ r i s)
  exact ⟨i, hi.symm⟩

/-- Componentwise maximum $\max_{0 \le i \le k} r_i$ of a tuple of $k + 1$ vectors. -/
def vecMax {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) : ι → ℝ :=
  fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ r i s)

theorem vecMax_def {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) :
    vecMax r = fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ r i s) := by rfl

@[simp]
theorem vecMax_apply {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) (s : ι) :
    vecMax r s = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ r i s) := by rfl

theorem le_vecMax {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) (i : Fin (k + 1)) (s : ι) :
    r i s ≤ vecMax r s := by
  rw [vecMax_apply]
  exact Finset.le_sup' (fun j : Fin (k + 1) ↦ r j s) (Finset.mem_univ i)

theorem vecMax_le_iff {k : ℕ} {r : Fin (k + 1) → (ι → ℝ)} {s : ι} {c : ℝ} :
    vecMax r s ≤ c ↔ ∀ i : Fin (k + 1), r i s ≤ c := by
  simp [vecMax_apply]

theorem le_vecMax_iff {k : ℕ} {r : Fin (k + 1) → (ι → ℝ)} {s : ι} {c : ℝ} :
    c ≤ vecMax r s ↔ ∃ i : Fin (k + 1), c ≤ r i s := by
  simp [vecMax_apply]

theorem exists_eq_vecMax {k : ℕ} (r : Fin (k + 1) → (ι → ℝ)) (s : ι) :
    ∃ i : Fin (k + 1), r i s = vecMax r s := by
  rw [vecMax_apply]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin (k + 1) ↦ r i s)
  exact ⟨i, hi.symm⟩

/-- The block matrix $(I, M_1, \dots, M_k)$ associated with
$\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$. -/
def vlcpBlockMatrix [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ) :
    Fin (k + 1) → Matrix ι ι ℝ :=
  Fin.cons 1 M

theorem vlcpBlockMatrix_def [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ) :
    vlcpBlockMatrix M = Fin.cons 1 M := by rfl

@[simp]
theorem vlcpBlockMatrix_zero [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ) :
    vlcpBlockMatrix M 0 = 1 := by rfl

@[simp]
theorem vlcpBlockMatrix_succ [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ) (i : Fin k) :
    vlcpBlockMatrix M i.succ = M i := by rfl

@[simp]
theorem vlcpBlockMatrix_one [DecidableEq ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) :
    vlcpBlockMatrix M 1 = M 0 := by rfl

/-- The block vector $(0, q_1, \dots, q_k)$ associated with
$\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$. -/
def vlcpBlockVec {k : ℕ} (q : Fin k → (ι → ℝ)) : Fin (k + 1) → (ι → ℝ) :=
  Fin.cons 0 q

theorem vlcpBlockVec_def {k : ℕ} (q : Fin k → (ι → ℝ)) :
    vlcpBlockVec q = Fin.cons 0 q := by rfl

@[simp]
theorem vlcpBlockVec_zero {k : ℕ} (q : Fin k → (ι → ℝ)) :
    vlcpBlockVec q 0 = 0 := by rfl

@[simp]
theorem vlcpBlockVec_succ {k : ℕ} (q : Fin k → (ι → ℝ)) (i : Fin k) :
    vlcpBlockVec q i.succ = q i := by rfl

@[simp]
theorem vlcpBlockVec_one {k : ℕ} (q : Fin (k + 1) → (ι → ℝ)) :
    vlcpBlockVec q 1 = q 0 := by rfl

end VectorOps

/-! ### EVLCP, VLCP, and LCP Formulations -/

section Models

variable {ι : Type*} [Fintype ι]

/-- The residual map $F(x) = \min_{0 \le i \le k} (M_i x + q_i)$ of the extended vertical linear
complementarity problem $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$. -/
def evlcpMap {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) (q : Fin (k + 1) → (ι → ℝ))
    (x : ι → ℝ) : ι → ℝ :=
  vecMin (fun i ↦ M i *ᵥ x + q i)

theorem evlcpMap_def {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) (q : Fin (k + 1) → (ι → ℝ))
    (x : ι → ℝ) : evlcpMap M q x = vecMin (fun i ↦ M i *ᵥ x + q i) := by rfl

@[simp]
theorem evlcpMap_apply {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) (q : Fin (k + 1) → (ι → ℝ))
    (x : ι → ℝ) (s : ι) :
    evlcpMap M q x s = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (M i *ᵥ x + q i) s) := by
  rfl

/-- A vector $x$ solves $\mathrm{EVLCP}(\mathbf{M}, \mathbf{q})$ if
$\min_{0 \le i \le k} (M_i x + q_i) = 0$. -/
def IsEVLCPSolution {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) (q : Fin (k + 1) → (ι → ℝ))
    (x : ι → ℝ) : Prop :=
  evlcpMap M q x = 0

theorem isEVLCPSolution_def {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (q : Fin (k + 1) → (ι → ℝ)) (x : ι → ℝ) :
    IsEVLCPSolution M q x ↔ evlcpMap M q x = 0 := by rfl

@[simp]
theorem isEVLCPSolution_iff {k : ℕ} {M : Fin (k + 1) → Matrix ι ι ℝ}
    {q : Fin (k + 1) → (ι → ℝ)} {x : ι → ℝ} :
    IsEVLCPSolution M q x ↔
      (∀ i s, 0 ≤ (M i *ᵥ x + q i) s) ∧ ∀ s, ∃ i, (M i *ᵥ x + q i) s = 0 := by
  rw [isEVLCPSolution_def]
  constructor
  · intro h
    have hs : ∀ s, vecMin (fun i ↦ M i *ᵥ x + q i) s = 0 := fun s ↦ congrFun h s
    refine ⟨fun i s ↦ ?_, fun s ↦ ?_⟩
    · rw [← hs s]; exact vecMin_le _ i s
    · obtain ⟨i, hi⟩ := exists_eq_vecMin (fun i ↦ M i *ᵥ x + q i) s
      exact ⟨i, hi.trans (hs s)⟩
  · rintro ⟨hnn, hex⟩
    ext s
    obtain ⟨i, hi⟩ := hex s
    apply le_antisymm
    · rw [evlcpMap_apply]
      exact (Finset.inf'_le (fun j : Fin (k + 1) ↦ (M j *ᵥ x + q j) s)
        (Finset.mem_univ i)).trans hi.le
    · rw [evlcpMap_apply, Finset.le_inf'_iff]
      exact fun j _ ↦ hnn j s

/-- A vector $x$ solves the vertical linear complementarity problem
$\mathrm{VLCP}(\mathbf{M}, \mathbf{q})$ if $\min\{x, M_1 x + q_1, \dots, M_k x + q_k\} = 0$. -/
def IsVLCPSolution [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ) (q : Fin k → (ι → ℝ))
    (x : ι → ℝ) : Prop :=
  IsEVLCPSolution (vlcpBlockMatrix M) (vlcpBlockVec q) x

theorem isVLCPSolution_def [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ)
    (q : Fin k → (ι → ℝ)) (x : ι → ℝ) :
    IsVLCPSolution M q x ↔ IsEVLCPSolution (vlcpBlockMatrix M) (vlcpBlockVec q) x := by rfl

/-- For any vector $q$, $x = 0$ solves $\mathrm{VLCP}(\mathbf{M}, \mathbf{q}_+)$ where
$(\mathbf{q}_+)_i = (q_i)_+$. -/
theorem isVLCPSolution_zero_vecPosPart [DecidableEq ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ)
    (q : Fin k → (ι → ℝ)) :
    IsVLCPSolution M (fun i ↦ vecPosPart (q i)) 0 := by
  rw [isVLCPSolution_def, isEVLCPSolution_iff]
  refine ⟨fun i s ↦ ?_, fun s ↦ ⟨0, by simp⟩⟩
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

/-- When $k = 1$, $\mathrm{VLCP}((M), (q))$ is equivalent to the classical linear complementarity
problem $\mathrm{LCP}(M, q)$ defined by $\min(x, M x + q) = 0$. -/
theorem isVLCPSolution_fin_one_iff_isLCPSolution [DecidableEq ι] (M : Matrix ι ι ℝ)
    (q x : ι → ℝ) :
    IsVLCPSolution (fun _ : Fin 1 ↦ M) (fun _ : Fin 1 ↦ q) x ↔ IsLCPSolution M q x := by
  rw [isVLCPSolution_def, isEVLCPSolution_iff, isLCPSolution_iff]
  constructor
  · rintro ⟨hnn, hex⟩
    refine ⟨fun s ↦ by simpa using hnn 0 s, fun s ↦ by simpa using hnn 1 s, fun s ↦ ?_⟩
    obtain ⟨i, hi⟩ := hex s
    refine Fin.cases ?_ ?_ i hi
    · intro h0
      have hx0 : x s = 0 := by simpa using h0
      rw [hx0, zero_mul]
    · intro j hj
      have hMx0 : (M *ᵥ x + q) s = 0 := by simpa using hj
      rw [hMx0, mul_zero]
  · rintro ⟨hx, hMx, hcompl⟩
    refine ⟨fun i s ↦ ?_, fun s ↦ ?_⟩
    · refine Fin.cases ?_ ?_ i
      · simpa using hx s
      · intro j; simpa using hMx s
    · rcases mul_eq_zero.mp (hcompl s) with h0 | h1
      · exact ⟨0, by simpa using h0⟩
      · exact ⟨1, by simpa using h1⟩

end Models

/-! ### Diagonal Partition Set $\mathcal{D}$ and the Row $\mathcal{W}$-Property -/

section RowWProperty

variable {ι : Type*}

/-- The set of coordinatewise simplex weight tuples $d = (d_0, \dots, d_k)$ with
$d_i \in [0, 1]^\iota$ and $\sum_{i=0}^k d_i = e$. -/
def weightSimplexSet (ι : Type*) (k : ℕ) : Set (Fin (k + 1) → (ι → ℝ)) :=
  {d | (∀ i s, d i s ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, ∑ i : Fin (k + 1), d i s = 1}

theorem weightSimplexSet_def (ι : Type*) (k : ℕ) :
    weightSimplexSet ι k =
      {d | (∀ i s, d i s ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, ∑ i : Fin (k + 1), d i s = 1} := by rfl

@[simp]
theorem mem_weightSimplexSet_iff {k : ℕ} {d : Fin (k + 1) → (ι → ℝ)} :
    d ∈ weightSimplexSet ι k ↔
      (∀ i s, d i s ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ s, ∑ i : Fin (k + 1), d i s = 1 := by rfl

/-- Map sending a weight tuple $d = (d_0, \dots, d_k)$ to the tuple of diagonal matrices
$(\mathrm{diag}(d_0), \dots, \mathrm{diag}(d_k))$. -/
def diagOfWeights [DecidableEq ι] {k : ℕ} (d : Fin (k + 1) → (ι → ℝ))
    (i : Fin (k + 1)) : Matrix ι ι ℝ :=
  Matrix.diagonal (d i)

theorem diagOfWeights_def [DecidableEq ι] {k : ℕ} (d : Fin (k + 1) → (ι → ℝ))
    (i : Fin (k + 1)) :
    diagOfWeights d i = Matrix.diagonal (d i) := by rfl

@[simp]
theorem diagOfWeights_apply [DecidableEq ι] {k : ℕ} (d : Fin (k + 1) → (ι → ℝ))
    (i : Fin (k + 1)) :
    diagOfWeights d i = Matrix.diagonal (d i) := by rfl

/-- The diagonal partition set
$\mathcal{D} = \{(D_0, \dots, D_k) \mid D_i = \mathrm{diag}(d_i),\ d_i \in [0, 1]^\iota,\
\sum_{i=0}^k D_i = I\}$. -/
def diagPartitionSet (ι : Type*) [DecidableEq ι] (k : ℕ) : Set (Fin (k + 1) → Matrix ι ι ℝ) :=
  {D | (∃ d : Fin (k + 1) → (ι → ℝ), (∀ i s, d i s ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i, D i = Matrix.diagonal (d i)) ∧ ∑ i : Fin (k + 1), D i = 1}

theorem diagPartitionSet_def (ι : Type*) [DecidableEq ι] (k : ℕ) :
    diagPartitionSet ι k =
      {D | (∃ d : Fin (k + 1) → (ι → ℝ), (∀ i s, d i s ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ i, D i = Matrix.diagonal (d i)) ∧ ∑ i : Fin (k + 1), D i = 1} := by rfl

theorem mem_diagPartitionSet_iff_exists_weights [DecidableEq ι] {k : ℕ}
    {D : Fin (k + 1) → Matrix ι ι ℝ} :
    D ∈ diagPartitionSet ι k ↔ ∃ d ∈ weightSimplexSet ι k, D = diagOfWeights d := by
  rw [diagPartitionSet_def]
  constructor
  · rintro ⟨⟨d, hd, hD⟩, hsum⟩
    refine ⟨d, ⟨hd, fun s ↦ ?_⟩, funext fun i ↦ by rw [hD i, diagOfWeights_def]⟩
    have hss := congrArg (fun A : Matrix ι ι ℝ ↦ A s s) hsum
    simpa [Matrix.sum_apply, hD] using hss
  · rintro ⟨d, ⟨hd, hsum⟩, rfl⟩
    refine ⟨⟨d, hd, fun i ↦ by rw [diagOfWeights_def]⟩, ?_⟩
    ext s t
    by_cases hst : s = t
    · subst hst; simpa [Matrix.sum_apply] using hsum s
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hst,
        Matrix.one_apply_ne hst]

theorem diagOfWeights_mem_diagPartitionSet [DecidableEq ι] {k : ℕ} {d : Fin (k + 1) → (ι → ℝ)}
    (hd : d ∈ weightSimplexSet ι k) : diagOfWeights d ∈ diagPartitionSet ι k :=
  mem_diagPartitionSet_iff_exists_weights.mpr ⟨d, hd, rfl⟩

theorem diagPartitionSet_nonempty [DecidableEq ι] (k : ℕ) : (diagPartitionSet ι k).Nonempty := by
  let d : Fin (k + 1) → (ι → ℝ) := fun i _ ↦ if i = 0 then 1 else 0
  have hd : d ∈ weightSimplexSet ι k := by
    refine ⟨fun i s ↦ ?_, fun s ↦ ?_⟩
    · by_cases hi : i = 0 <;> simp [d, hi]
    · simp [d]
  exact ⟨diagOfWeights d, diagOfWeights_mem_diagPartitionSet hd⟩

/-- The weighted matrix sum $S_{\mathbf{M}}(D) = \sum_{i=0}^k D_i M_i$. -/
def weightedSumMatrix [Fintype ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (D : Fin (k + 1) → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin (k + 1), D i * M i

theorem weightedSumMatrix_def [Fintype ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (D : Fin (k + 1) → Matrix ι ι ℝ) :
    weightedSumMatrix M D = ∑ i : Fin (k + 1), D i * M i := by rfl

@[simp]
theorem weightedSumMatrix_apply [Fintype ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (D : Fin (k + 1) → Matrix ι ι ℝ) (s t : ι) :
    weightedSumMatrix M D s t = ∑ i : Fin (k + 1), (D i * M i) s t := by
  rw [weightedSumMatrix_def, Matrix.sum_apply]

theorem weightedSumMatrix_diagOfWeights_apply [Fintype ι] [DecidableEq ι] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (d : Fin (k + 1) → (ι → ℝ)) (s t : ι) :
    weightedSumMatrix M (diagOfWeights d) s t = ∑ i : Fin (k + 1), d i s * M i s t := by
  rw [weightedSumMatrix_apply]
  simp

/-- A block matrix $\mathbf{M} = (M_0, M_1, \dots, M_k)$ has the row $\mathcal{W}$-property if
$\min(M_0 x, \dots, M_k x) \le 0 \le \max(M_0 x, \dots, M_k x)$ implies $x = 0$. -/
def HasRowWProperty [Fintype ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ,
    (∀ s, vecMin (fun i ↦ M i *ᵥ x) s ≤ 0) →
    (∀ s, 0 ≤ vecMax (fun i ↦ M i *ᵥ x) s) →
    x = 0

theorem hasRowWProperty_def [Fintype ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) :
    HasRowWProperty M ↔
      ∀ x : ι → ℝ,
        (∀ s, vecMin (fun i ↦ M i *ᵥ x) s ≤ 0) →
        (∀ s, 0 ≤ vecMax (fun i ↦ M i *ᵥ x) s) →
        x = 0 := by rfl

end RowWProperty

/-! ### Vector $p$-Norms and Subordinate Matrix Operator $p$-Norms ($p \ge 1$) -/

section LpNorms

variable {ι : Type*} [Fintype ι]

/-- The vector $p$-norm $\|x\|_p$ on $\mathbb{R}^\iota$ via `WithLp p (ι → ℝ)`. -/
noncomputable def vecLpNorm (p : ℝ≥0∞) (x : ι → ℝ) : ℝ :=
  ‖WithLp.toLp p x‖

theorem vecLpNorm_def (p : ℝ≥0∞) (x : ι → ℝ) :
    vecLpNorm p x = ‖WithLp.toLp p x‖ := by rfl

@[simp]
theorem vecLpNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : vecLpNorm p (0 : ι → ℝ) = 0 := by
  simp [vecLpNorm_def]

@[simp]
theorem vecLpNorm_neg (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → ℝ) :
    vecLpNorm p (-x) = vecLpNorm p x := by
  rw [vecLpNorm_def, vecLpNorm_def]
  exact norm_neg (WithLp.toLp p x)

theorem vecLpNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → ℝ) : 0 ≤ vecLpNorm p x := by
  rw [vecLpNorm_def]
  exact norm_nonneg (WithLp.toLp p x)

theorem vecLpNorm_eq_zero_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : ι → ℝ} :
    vecLpNorm p x = 0 ↔ x = 0 := by
  rw [vecLpNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩

theorem vecLpNorm_pos_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : ι → ℝ} :
    0 < vecLpNorm p x ↔ x ≠ 0 :=
  (vecLpNorm_nonneg p x).lt_iff_ne'.trans (not_congr (vecLpNorm_eq_zero_iff p))

theorem vecLpNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : ι → ℝ) :
    vecLpNorm p (x + y) ≤ vecLpNorm p x + vecLpNorm p y := by
  rw [vecLpNorm_def, vecLpNorm_def, vecLpNorm_def]
  exact norm_add_le (WithLp.toLp p x) (WithLp.toLp p y)

theorem vecLpNorm_sub_rev (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : ι → ℝ) :
    vecLpNorm p (x - y) = vecLpNorm p (y - x) := by
  rw [← neg_sub, vecLpNorm_neg]

theorem vecLpNorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) (x : ι → ℝ) :
    vecLpNorm p (c • x) = |c| * vecLpNorm p x := by
  rw [vecLpNorm_def, vecLpNorm_def]
  change ‖c • WithLp.toLp p x‖ = |c| * ‖WithLp.toLp p x‖
  rw [norm_smul, Real.norm_eq_abs]

theorem vecLpNorm_sum_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : Type*} (s : Finset α)
    (f : α → (ι → ℝ)) :
    vecLpNorm p (∑ a ∈ s, f a) ≤ ∑ a ∈ s, vecLpNorm p (f a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (vecLpNorm_add_le p _ _).trans (add_le_add_right ih _)

@[simp]
theorem vecLpNorm_top (x : ι → ℝ) : vecLpNorm ⊤ x = ‖x‖ := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · rw [Subsingleton.elim x 0, vecLpNorm_zero, norm_zero]
  · apply le_antisymm
    · rw [vecLpNorm_def, PiLp.norm_eq_ciSup]
      exact ciSup_le fun s ↦ norm_le_pi_norm x s
    · rw [pi_norm_le_iff_of_nonneg (vecLpNorm_nonneg ⊤ x)]
      intro s
      rw [vecLpNorm_def, PiLp.norm_eq_ciSup]
      exact le_ciSup (Finite.bddAbove_range fun i : ι ↦ ‖x i‖) s

@[simp]
theorem vecLpNorm_abs (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → ℝ) :
    vecLpNorm p (fun s ↦ |x s|) = vecLpNorm p x := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp [Pi.norm_def]
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [vecLpNorm_def, vecLpNorm_def, PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    simp

theorem vecLpNorm_mono (p : ℝ≥0∞) [Fact (1 ≤ p)] {x y : ι → ℝ}
    (h : ∀ s, |x s| ≤ |y s|) : vecLpNorm p x ≤ vecLpNorm p y := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [vecLpNorm_top, vecLpNorm_top, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    exact fun s ↦ (h s).trans (norm_le_pi_norm y s)
  · have hp0 : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [vecLpNorm_def, vecLpNorm_def, PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ by positivity) ?_ (by positivity)
    refine Finset.sum_le_sum fun s _ ↦ ?_
    simpa [Real.norm_eq_abs] using Real.rpow_le_rpow (abs_nonneg (x s)) (h s) hp0.le

/-- The continuous linear operator on `WithLp p (ι → ℝ)` induced by a matrix `A`. -/
noncomputable def matLpLin (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) :
    WithLp p (ι → ℝ) →L[ℝ] WithLp p (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv p ℝ (ι → ℝ)).symm.toLinearMap ∘ₗ
      A.mulVecLin ∘ₗ (WithLp.linearEquiv p ℝ (ι → ℝ)).toLinearMap)

@[simp]
theorem matLpLin_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) (x : WithLp p (ι → ℝ)) :
    matLpLin p A x = WithLp.toLp p (A *ᵥ WithLp.ofLp x) := by rfl

@[simp]
theorem matLpLin_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    matLpLin p (0 : Matrix ι ι ℝ) = 0 := by
  ext x s; simp [matLpLin]

@[simp]
theorem matLpLin_one [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    matLpLin p (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ (WithLp p (ι → ℝ)) := by
  ext x s; simp [matLpLin]

@[simp]
theorem matLpLin_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℝ) :
    matLpLin p (A + B) = matLpLin p A + matLpLin p B := by
  ext x s; simp [matLpLin]

@[simp]
theorem matLpLin_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℝ) :
    matLpLin p (A - B) = matLpLin p A - matLpLin p B := by
  ext x s; simp [matLpLin]

@[simp]
theorem matLpLin_neg (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) :
    matLpLin p (-A) = -matLpLin p A := by
  ext x s; simp [matLpLin]

@[simp]
theorem matLpLin_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) (A : Matrix ι ι ℝ) :
    matLpLin p (c • A) = c • matLpLin p A := by
  ext x s; simp [matLpLin]

@[simp]
theorem matLpLin_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℝ) :
    matLpLin p (A * B) = (matLpLin p A).comp (matLpLin p B) := by
  ext x s; simp [matLpLin, mulVec_mulVec]

/-- The subordinate matrix operator $p$-norm $\|A\|_p = \sup_{\|x\|_p \le 1} \|A x\|_p$. -/
noncomputable def matLpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) : ℝ :=
  ‖matLpLin p A‖

theorem matLpNorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) :
    matLpNorm p A = ‖matLpLin p A‖ := by rfl

@[simp]
theorem matLpNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    matLpNorm p (0 : Matrix ι ι ℝ) = 0 := by
  simp [matLpNorm_def]

@[simp]
theorem matLpNorm_neg (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) :
    matLpNorm p (-A) = matLpNorm p A := by
  simp [matLpNorm_def]

theorem matLpNorm_sub_rev (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℝ) :
    matLpNorm p (A - B) = matLpNorm p (B - A) := by
  rw [← neg_sub, matLpNorm_neg]

theorem matLpNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) :
    0 ≤ matLpNorm p A := by
  rw [matLpNorm_def]
  exact norm_nonneg (matLpLin p A)

theorem matLpNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℝ) :
    matLpNorm p (A + B) ≤ matLpNorm p A + matLpNorm p B := by
  simpa [matLpNorm_def] using norm_add_le (matLpLin p A) (matLpLin p B)

theorem matLpNorm_sum_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℝ) :
    matLpNorm p (∑ a ∈ s, f a) ≤ ∑ a ∈ s, matLpNorm p (f a) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (matLpNorm_add_le p _ _).trans (add_le_add_right ih _)

theorem matLpNorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) (A : Matrix ι ι ℝ) :
    matLpNorm p (c • A) = |c| * matLpNorm p A := by
  simp [matLpNorm_def, norm_smul, Real.norm_eq_abs]

theorem vecLpNorm_mulVec_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    vecLpNorm p (A *ᵥ x) ≤ matLpNorm p A * vecLpNorm p x := by
  simpa [vecLpNorm_def, matLpNorm_def] using (matLpLin p A).le_opNorm (WithLp.toLp p x)

theorem matLpNorm_mul_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℝ) :
    matLpNorm p (A * B) ≤ matLpNorm p A * matLpNorm p B := by
  simpa [matLpNorm_def] using (matLpLin p A).opNorm_comp_le (matLpLin p B)

theorem matLpNorm_le_of_entrywise_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : Matrix ι ι ℝ}
    (h : ∀ s t, |A s t| ≤ B s t) : matLpNorm p A ≤ matLpNorm p B := by
  rw [matLpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (matLpNorm_nonneg p B) fun x ↦ ?_
  let u : ι → ℝ := fun t ↦ |WithLp.ofLp x t|
  have hpoint : ∀ s, |(A *ᵥ WithLp.ofLp x) s| ≤ |(B *ᵥ u) s| := fun s ↦ by
    have h1 : |(A *ᵥ WithLp.ofLp x) s| ≤ ∑ t : ι, |A s t| * u t := by
      simpa [mulVec, dotProduct, abs_mul, u] using
        Finset.abs_sum_le_sum_abs (fun t : ι ↦ A s t * WithLp.ofLp x t) Finset.univ
    have h2 : ∑ t : ι, |A s t| * u t ≤ (B *ᵥ u) s := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (h s t) (abs_nonneg _)
    exact h1.trans (h2.trans (le_abs_self _))
  calc
    ‖matLpLin p A x‖ = vecLpNorm p (A *ᵥ WithLp.ofLp x) := by rw [matLpLin_apply, vecLpNorm_def]
    _ ≤ vecLpNorm p (B *ᵥ u) := vecLpNorm_mono p hpoint
    _ ≤ matLpNorm p B * vecLpNorm p u := vecLpNorm_mulVec_le p B u
    _ = matLpNorm p B * ‖x‖ := by
      rw [show vecLpNorm p u = vecLpNorm p (WithLp.ofLp x) from vecLpNorm_abs p _, vecLpNorm_def]

theorem matLpNorm_le_matLpNorm_entrywiseAbs (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℝ) :
    matLpNorm p A ≤ matLpNorm p A.entrywiseAbs :=
  matLpNorm_le_of_entrywise_le p fun s t ↦ by
    rw [Matrix.entrywiseAbs_apply, Real.norm_eq_abs]

theorem matLpNorm_diagonal_le_one [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] {d : ι → ℝ}
    (hd : ∀ s, d s ∈ Set.Icc (0 : ℝ) 1) :
    matLpNorm p (Matrix.diagonal d) ≤ 1 := by
  rw [matLpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, matLpLin_apply, ← vecLpNorm_def]
  change vecLpNorm p (Matrix.diagonal d *ᵥ WithLp.ofLp x) ≤ vecLpNorm p (WithLp.ofLp x)
  refine vecLpNorm_mono p fun s ↦ ?_
  simp only [mulVec_diagonal, abs_mul, abs_of_nonneg (hd s).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hd s).2

/-- At $p = \infty$ (`⊤`), `matLpNorm ⊤ A` agrees with the standard $\ell_\infty$ matrix operator
norm `A.linftyOpNorm = max_i ∑_j |A_{ij}|`. -/
theorem matLpNorm_top_eq_linftyOpNorm (A : Matrix ι ι ℝ) :
    matLpNorm ⊤ A = A.linftyOpNorm := by
  apply le_antisymm
  · rw [matLpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.linftyOpNorm_nonneg A) fun x ↦ ?_
    rw [matLpLin_apply, ← vecLpNorm_def, vecLpNorm_top]
    have hxv : ‖x‖ = ‖WithLp.ofLp x‖ := vecLpNorm_top (WithLp.ofLp x)
    rw [hxv, pi_norm_le_iff_of_nonneg
      (mul_nonneg (Matrix.linftyOpNorm_nonneg A) (norm_nonneg (WithLp.ofLp x)))]
    intro s
    have hrow : ∑ t : ι, |A s t| ≤ A.linftyOpNorm := by
      rw [Matrix.linftyOpNorm_def]
      have hle : (∑ t : ι, ‖A s t‖₊) ≤ Finset.univ.sup (fun i : ι ↦ ∑ j : ι, ‖A i j‖₊) :=
        Finset.le_sup (f := fun i : ι ↦ ∑ j : ι, ‖A i j‖₊) (Finset.mem_univ s)
      simpa [NNReal.coe_sum, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle
    calc
      ‖(A *ᵥ WithLp.ofLp x) s‖ = |∑ t : ι, A s t * WithLp.ofLp x t| := by
        simp [mulVec, dotProduct, Real.norm_eq_abs]
      _ ≤ ∑ t : ι, |A s t * WithLp.ofLp x t| :=
        Finset.abs_sum_le_sum_abs (fun t : ι ↦ A s t * WithLp.ofLp x t) Finset.univ
      _ ≤ ∑ t : ι, |A s t| * ‖WithLp.ofLp x‖ := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (WithLp.ofLp x) t) (abs_nonneg _)
      _ = (∑ t : ι, |A s t|) * ‖WithLp.ofLp x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ A.linftyOpNorm * ‖WithLp.ofLp x‖ :=
        mul_le_mul_of_nonneg_right hrow (norm_nonneg _)
  · rw [Matrix.linftyOpNorm_def]
    have hsup : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖A i j‖₊) ≤
        (⟨matLpNorm ⊤ A, matLpNorm_nonneg ⊤ A⟩ : ℝ≥0) := by
      refine Finset.sup_le fun s _ ↦ NNReal.coe_le_coe.mp ?_
      rw [NNReal.coe_sum]
      change ∑ t : ι, ‖A s t‖ ≤ matLpNorm ⊤ A
      let x : ι → ℝ := fun t ↦ if 0 ≤ A s t then 1 else -1
      have hx : ‖WithLp.toLp ⊤ x‖ ≤ 1 := by
        rw [← vecLpNorm_def, vecLpNorm_top, pi_norm_le_iff_of_nonneg zero_le_one]
        intro t; by_cases h : 0 ≤ A s t <;> simp [x, h]
      have hAs : ∑ t : ι, ‖A s t‖ = (A *ᵥ x) s := by
        simp only [mulVec, dotProduct, x, Real.norm_eq_abs]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h : 0 ≤ A s t
        · simp [h, abs_of_nonneg h]
        · have hneg : A s t < 0 := not_le.mp h
          simp [h, abs_of_neg hneg]
      calc
        ∑ t : ι, ‖A s t‖ = (A *ᵥ x) s := hAs
        _ ≤ ‖A *ᵥ x‖ := le_trans (le_abs_self _) (norm_le_pi_norm (A *ᵥ x) s)
        _ = ‖matLpLin ⊤ A (WithLp.toLp ⊤ x)‖ := by
          rw [matLpLin_apply, ← vecLpNorm_def, vecLpNorm_top]
        _ ≤ ‖matLpLin ⊤ A‖ * ‖WithLp.toLp ⊤ x‖ := (matLpLin ⊤ A).le_opNorm _
        _ ≤ matLpNorm ⊤ A * 1 := by
          rw [← matLpNorm_def]
          exact mul_le_mul_of_nonneg_left hx (matLpNorm_nonneg ⊤ A)
        _ = matLpNorm ⊤ A := mul_one _
    exact NNReal.coe_le_coe.mpr hsup

end LpNorms

end Papers.arxiv_2210_01268
