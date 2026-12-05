module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Wan, L. Jeff Hong, "Large-Scale
   Inventory Optimization: A Recurrent-Neural-Networks-Inspired Simulation Approach",
   arXiv:2201.05868v1, https://arxiv.org/abs/2201.05868. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05868.Defs
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Computational Complexity of Tensorized Simulation, IPA, and Back-Propagation

Loop-summed arithmetic operation-count models (dense and sparse) for Algorithm 1
(`alg:simulation`), finite-difference gradient estimation, Algorithm 2 (`alg:IPA`), and
Algorithms 3–4 (`alg:bp-part1`, `alg:bp-part2`), together with proofs of Theorems 1, 2, and 3
and Remark 2 (`remark.finite`) from Tan Wang and L. Jeff Hong (`arXiv:2201.05868v1`,
`main.tex:399-435, 449, 468-512, 536-617`), under standard Lean axioms. Both general-depth
bounds (retaining `bomLayerCount`) and bounded-depth / linear-edge-count forms
(`bomLayerCount ≤ L`, `c ≤ n * ρ`, sharp per `ErrataCounterexamples`) are proved.
-/

public section

namespace Papers.arxiv_2201_05868

open Asymptotics BigOperators Filter Matrix

/-! ### Section 4.3 & Section 5.1: Primitive and Loop-Summed Operation-Count Models -/

/-- Scalar operations (`2 * n ^ 2`) to multiply a `1 × n` vector by an `n × n` dense matrix. -/
def denseVecMatOpCount (n : ℕ) : ℕ := 2 * n ^ 2
theorem denseVecMatOpCount_def (n : ℕ) : denseVecMatOpCount n = 2 * n ^ 2 := by rfl

/-- Scalar operations (`2 * bomEdgeCount A`) for sparse `1 × n` vector-matrix multiplication. -/
noncomputable def sparseVecMatOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  2 * bomEdgeCount A
theorem sparseVecMatOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    sparseVecMatOpCount A = 2 * bomEdgeCount A := by rfl

/-- Scalar operations (`2 * n ^ 3`) to multiply two `n × n` dense matrices. -/
def denseMatMulOpCount (n : ℕ) : ℕ := 2 * n ^ 3
theorem denseMatMulOpCount_def (n : ℕ) : denseMatMulOpCount n = 2 * n ^ 3 := by rfl

/-- Scalar operations (`2 * bomEdgeCount A * n`) to multiply sparse `A` by a dense Jacobian. -/
noncomputable def sparseMatMulOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  2 * bomEdgeCount A * n
theorem sparseMatMulOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    sparseMatMulOpCount A = 2 * bomEdgeCount A * n := by rfl

/-- Per-period item-loop cost in Algorithm 1 (`main.tex:408-415`). -/
noncomputable def alg1ItemLoopOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ∑ i : Fin n, if (upstreamItems A i).Nonempty then (upstreamItems A i).card + 3 else 1
theorem alg1ItemLoopOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : alg1ItemLoopOpCount A =
    ∑ i : Fin n, if (upstreamItems A i).Nonempty then (upstreamItems A i).card + 3 else 1 := by
  rfl

/-- Loop-summed operation count of dense Algorithm 1 (`alg:simulation`, `main.tex:399-421`). -/
noncomputable def alg1DenseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  ∑ _t ∈ Finset.range T, ((3 * n + denseVecMatOpCount n) + 3 * n +
    (∑ _l ∈ Finset.range (bomLayerCount A - 1), (2 * n + denseVecMatOpCount n + 2 * n)) + 6 * n +
    (2 * n + denseVecMatOpCount n) + alg1ItemLoopOpCount A + 2 * n + (n + denseVecMatOpCount n) +
    3 * n + 1)
theorem alg1DenseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    alg1DenseOpCount A T = ∑ _t ∈ Finset.range T, ((3 * n + denseVecMatOpCount n) + 3 * n +
      (∑ _l ∈ Finset.range (bomLayerCount A - 1), (2 * n + denseVecMatOpCount n + 2 * n)) +
      6 * n + (2 * n + denseVecMatOpCount n) + alg1ItemLoopOpCount A + 2 * n +
      (n + denseVecMatOpCount n) + 3 * n + 1) := by rfl

/-- Loop-summed operation count of sparse Algorithm 1 (`alg:simulation`, `main.tex:399-421`). -/
noncomputable def alg1SparseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  ∑ _t ∈ Finset.range T, ((3 * n + sparseVecMatOpCount A) + 3 * n +
    (∑ _l ∈ Finset.range (bomLayerCount A - 1), (2 * n + sparseVecMatOpCount A + 2 * n)) + 6 * n +
    (2 * n + sparseVecMatOpCount A) + alg1ItemLoopOpCount A + 2 * n +
    (n + sparseVecMatOpCount A) + 3 * n + 1)
theorem alg1SparseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    alg1SparseOpCount A T = ∑ _t ∈ Finset.range T, ((3 * n + sparseVecMatOpCount A) + 3 * n +
      (∑ _l ∈ Finset.range (bomLayerCount A - 1), (2 * n + sparseVecMatOpCount A + 2 * n)) +
      6 * n + (2 * n + sparseVecMatOpCount A) + alg1ItemLoopOpCount A + 2 * n +
      (n + sparseVecMatOpCount A) + 3 * n + 1) := by rfl

/-- Operation count of `(n + 1)`-replication sparse finite-difference estimation (`Remark 2`). -/
noncomputable def finiteDiffSparseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  (n + 1) * alg1SparseOpCount A T
theorem finiteDiffSparseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    finiteDiffSparseOpCount A T = (n + 1) * alg1SparseOpCount A T := by rfl

/-- Per-period item-loop Jacobian row operations in Algorithm 2 (`main.tex:480-482, 488-492`). -/
noncomputable def alg2ItemLoopOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ∑ i : Fin n, if (upstreamItems A i).Nonempty then 6 * n else n
theorem alg2ItemLoopOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : alg2ItemLoopOpCount A =
    ∑ i : Fin n, if (upstreamItems A i).Nonempty then 6 * n else n := by rfl

/-- Loop-summed operation count of dense Algorithm 2 (`alg:IPA`, `main.tex:468-500`). -/
noncomputable def alg2DenseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  ∑ _t ∈ Finset.range T, ((2 * n ^ 2 + denseMatMulOpCount n) + 2 * n ^ 2 +
    (∑ _k ∈ Finset.range (bomLayerCount A - 1), (n ^ 2 + denseMatMulOpCount n + 2 * n ^ 2)) +
    4 * n ^ 2 + (n ^ 2 + denseMatMulOpCount n) + 4 * n ^ 2 + alg2ItemLoopOpCount A +
    (n ^ 2 + denseMatMulOpCount n) + 2 * n ^ 2 + (2 * denseVecMatOpCount n + n) + n)
theorem alg2DenseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    alg2DenseOpCount A T = ∑ _t ∈ Finset.range T, ((2 * n ^ 2 + denseMatMulOpCount n) +
      2 * n ^ 2 + (∑ _k ∈ Finset.range (bomLayerCount A - 1),
        (n ^ 2 + denseMatMulOpCount n + 2 * n ^ 2)) + 4 * n ^ 2 +
      (n ^ 2 + denseMatMulOpCount n) + 4 * n ^ 2 + alg2ItemLoopOpCount A +
      (n ^ 2 + denseMatMulOpCount n) + 2 * n ^ 2 + (2 * denseVecMatOpCount n + n) + n) := by rfl

/-- Loop-summed operation count of sparse Algorithm 2 (`alg:IPA`, `main.tex:468-500`). -/
noncomputable def alg2SparseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  ∑ _t ∈ Finset.range T, ((2 * n ^ 2 + sparseMatMulOpCount A) + 2 * n ^ 2 +
    (∑ _k ∈ Finset.range (bomLayerCount A - 1), (n ^ 2 + sparseMatMulOpCount A + 2 * n ^ 2)) +
    4 * n ^ 2 + (n ^ 2 + sparseMatMulOpCount A) + 4 * n ^ 2 + alg2ItemLoopOpCount A +
    (n ^ 2 + sparseMatMulOpCount A) + 2 * n ^ 2 + (2 * denseVecMatOpCount n + n) + n)
theorem alg2SparseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    alg2SparseOpCount A T = ∑ _t ∈ Finset.range T, ((2 * n ^ 2 + sparseMatMulOpCount A) +
      2 * n ^ 2 + (∑ _k ∈ Finset.range (bomLayerCount A - 1),
        (n ^ 2 + sparseMatMulOpCount A + 2 * n ^ 2)) + 4 * n ^ 2 +
      (n ^ 2 + sparseMatMulOpCount A) + 4 * n ^ 2 + alg2ItemLoopOpCount A +
      (n ^ 2 + sparseMatMulOpCount A) + 2 * n ^ 2 + (2 * denseVecMatOpCount n + n) + n) := by rfl

/-- Forward-recording operation count of Algorithm 3 (`alg:bp-part1`, `main.tex:536-555`). -/
noncomputable def bpPart1OpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  ∑ _t ∈ Finset.range T, (n + (∑ _k ∈ Finset.range (bomLayerCount A - 1), n) + 2 * n +
    (∑ _i : Fin n, 2) + 4 * n + (∑ i : Fin n, if (upstreamItems A i).Nonempty then 4 else 0))
theorem bpPart1OpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    bpPart1OpCount A T = ∑ _t ∈ Finset.range T, (n +
      (∑ _k ∈ Finset.range (bomLayerCount A - 1), n) + 2 * n + (∑ _i : Fin n, 2) + 4 * n +
      (∑ i : Fin n, if (upstreamItems A i).Nonempty then 4 else 0)) := by rfl

/-- Backward-sweep operation count of dense Algorithm 4 (`alg:bp-part2`, `main.tex:565-610`). -/
noncomputable def bpPart2DenseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  ∑ _t ∈ Finset.range T, (2 * n + (2 * n + denseVecMatOpCount n) + 2 * n +
    (∑ i : Fin n, if (upstreamItems A i).Nonempty then 2 * n else 0) + 2 * n + n +
    (n + denseVecMatOpCount n) + 3 * n + (2 * n + denseVecMatOpCount n) +
    (∑ _k ∈ Finset.range (bomLayerCount A - 1), (3 * n + denseVecMatOpCount n)) + 5 * n +
    (∑ _i : Fin n, 2))
theorem bpPart2DenseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    bpPart2DenseOpCount A T = ∑ _t ∈ Finset.range T, (2 * n + (2 * n + denseVecMatOpCount n) +
      2 * n + (∑ i : Fin n, if (upstreamItems A i).Nonempty then 2 * n else 0) + 2 * n + n +
      (n + denseVecMatOpCount n) + 3 * n + (2 * n + denseVecMatOpCount n) +
      (∑ _k ∈ Finset.range (bomLayerCount A - 1), (3 * n + denseVecMatOpCount n)) + 5 * n +
      (∑ _i : Fin n, 2)) := by rfl

/-- Backward-sweep operation count of sparse Algorithm 4 (`alg:bp-part2`, `main.tex:565-610`). -/
noncomputable def bpPart2SparseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  ∑ _t ∈ Finset.range T, (2 * n + (2 * n + sparseVecMatOpCount A) + 2 * n +
    (∑ i : Fin n, 2 * (upstreamItems A i).card) + 2 * n + n + (n + sparseVecMatOpCount A) +
    3 * n + (2 * n + sparseVecMatOpCount A) +
    (∑ _k ∈ Finset.range (bomLayerCount A - 1), (3 * n + sparseVecMatOpCount A)) + 5 * n +
    (∑ _i : Fin n, 2))
theorem bpPart2SparseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    bpPart2SparseOpCount A T = ∑ _t ∈ Finset.range T, (2 * n + (2 * n + sparseVecMatOpCount A) +
      2 * n + (∑ i : Fin n, 2 * (upstreamItems A i).card) + 2 * n + n +
      (n + sparseVecMatOpCount A) + 3 * n + (2 * n + sparseVecMatOpCount A) +
      (∑ _k ∈ Finset.range (bomLayerCount A - 1), (3 * n + sparseVecMatOpCount A)) + 5 * n +
      (∑ _i : Fin n, 2)) := by rfl

/-- Combined Back-Propagation operation count (Algorithms 3 and 4) using dense matrices. -/
noncomputable def bpDenseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  bpPart1OpCount A T + bpPart2DenseOpCount A T
theorem bpDenseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    bpDenseOpCount A T = bpPart1OpCount A T + bpPart2DenseOpCount A T := by rfl

/-- Combined Back-Propagation operation count (Algorithms 3 and 4) using sparse BOM matrices. -/
noncomputable def bpSparseOpCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℕ :=
  bpPart1OpCount A T + bpPart2SparseOpCount A T
theorem bpSparseOpCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    bpSparseOpCount A T = bpPart1OpCount A T + bpPart2SparseOpCount A T := by rfl

/-! ### BOM Upstream-Neighborhood, Edge-Count, and Density Bounds -/

/-- The sum of upstream neighborhood sizes across all `n` items is at most `n ^ 2`. -/
theorem sum_card_upstreamItems_le_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, (upstreamItems A i).card ≤ n ^ 2 :=
  (Finset.sum_le_sum fun i _ ↦ by simpa using Finset.card_le_univ (upstreamItems A i)).trans
    (by simp [sq])

/-- For a nonnegative loopless BOM matrix, `∑ i, (upstreamItems A i).card = bomEdgeCount A`. -/
theorem sum_card_upstreamItems_eq_bomEdgeCount {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hDiag : ∀ i, A i i = 0) :
    ∑ i : Fin n, (upstreamItems A i).card = bomEdgeCount A := by
  rw [bomEdgeCount_def, ← Finset.card_sigma (Finset.univ : Finset (Fin n)) (upstreamItems A)]
  refine Finset.card_bij (fun x _ ↦ (x.2, x.1)) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ ?_) fun e he ↦ ?_
  · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_upstreamItems_iff] at hx
    exact (mem_bomEdgeSet_iff A _).mpr
      ⟨fun heq : x.2 = x.1 ↦ hx (heq ▸ hDiag x.1), lt_of_le_of_ne (hA x.2 x.1) (Ne.symm hx)⟩
  · rw [Prod.mk.injEq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
  · rw [mem_bomEdgeSet_iff] at he
    exact ⟨⟨e.2, e.1⟩, by simp [mem_upstreamItems_iff, ne_of_gt he.2], rfl⟩

/-- A directed BOM network on `n` items has at most `n * (n - 1)` off-diagonal edges. -/
theorem bomEdgeCount_le_mul_pred {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bomEdgeCount A ≤ n * (n - 1) := by
  rw [bomEdgeCount_def]
  refine (Finset.card_le_card (s := bomEdgeSet A) (t := (Finset.univ : Finset (Fin n)).offDiag)
    fun e he ↦ ?_).trans (by rcases n with _ | m <;> simp [Finset.offDiag_card, Nat.mul_succ])
  rw [mem_bomEdgeSet_iff] at he; simp [Finset.mem_offDiag, he.1]

/-- The BOM density `bomDensity A` is always nonnegative. -/
theorem bomDensity_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ bomDensity A := by
  rw [bomDensity_def]; split_ifs with h
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 2 ≤ n by omega)]))

/-- For `2 ≤ n`, the directed edge count equals `bomDensity A * (n * (n - 1))`. -/
theorem bomEdgeCount_eq_bomDensity_mul {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (bomEdgeCount A : ℝ) = bomDensity A * ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [bomDensity_of_two_le hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  exact (div_mul_cancel₀ _ (mul_ne_zero hn0 hn1)).symm

/-- For `2 ≤ n`, `(bomEdgeCount A : ℝ) ≤ bomDensity A * (n : ℝ) ^ 2`. -/
theorem bomEdgeCount_le_bomDensity_mul_sq {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (bomEdgeCount A : ℝ) ≤ bomDensity A * (n : ℝ) ^ 2 := by
  rw [bomEdgeCount_eq_bomDensity_mul hn]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]) (bomDensity_nonneg A)

/-! ### Explicit Polynomial Lower Bounds on Operation Counts -/

private lemma one_le_layers {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 1 ≤ bomLayerCount A := by
  rw [bomLayerCount_def]; omega
private lemma add_sub_one_mul_le {L X Y : ℕ} (hL : 1 ≤ L) : (L - 1) * X + Y ≤ L * (X + Y) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right X (Nat.sub_le L 1)) (Nat.le_mul_of_pos_left Y hL)
private lemma mul_layer_bound (a b c : ℕ) {T L X body : ℕ} (hL : 1 ≤ L)
    (h : body ≤ (L - 1) * (a * X) + b * X) (hc : a + b = c := by omega) :
    T * body ≤ c * (T * L * X) := by
  rw [← hc, show (a + b) * (T * L * X) = T * (L * (a * X + b * X)) by ring]
  exact Nat.mul_le_mul_left T (h.trans (add_sub_one_mul_le hL))
private lemma cast_sparse_bound {c T L u v op : ℕ} {w : ℝ} (hNat : op ≤ c * (T * L * (u + v)))
    (hv : (v : ℝ) ≤ w) : (op : ℝ) ≤ (c : ℝ) * ((T : ℝ) * (L : ℝ) * ((u : ℝ) + w)) := by
  refine ((by exact_mod_cast hNat :
    (op : ℝ) ≤ (c : ℝ) * ((T : ℝ) * (L : ℝ) * ((u : ℝ) + (v : ℝ))))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (Nat.cast_nonneg c)
private lemma alg1ItemLoop_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    alg1ItemLoopOpCount A ≤ (∑ i : Fin n, (upstreamItems A i).card) + 3 * n := by
  rw [alg1ItemLoopOpCount_def]
  exact (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega :
    _ ≤ ∑ i : Fin n, ((upstreamItems A i).card + 3)).trans_eq
    (by simp [Finset.sum_add_distrib, Nat.mul_comm])
private lemma alg2ItemLoop_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    alg2ItemLoopOpCount A ≤ 6 * n ^ 2 := by
  rw [alg2ItemLoopOpCount_def]
  exact (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega : _ ≤ ∑ _i : Fin n, 6 * n).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)
private lemma bpPart1OpCount_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    bpPart1OpCount A T ≤ 14 * T * bomLayerCount A * n := by
  simp only [bpPart1OpCount_def, Finset.sum_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hSum := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ by
    split_ifs <;> omega : (∑ i : Fin n, if (upstreamItems A i).Nonempty then 4 else 0) ≤
      ∑ _i : Fin n, 4).trans_eq (by simp [Nat.mul_comm] : _ = 4 * n)
  have hIn : (bomLayerCount A - 1) * n ≤ (bomLayerCount A - 1) * (1 * n) := by simp
  exact (mul_layer_bound 1 13 14 (X := n) (one_le_layers A) (by omega)).trans_eq (by ring)

section LowerBounds

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ)

/-- Dense Algorithm 1 executes at least `T * (bomLayerCount A - 1) * (2 * n ^ 2)` operations. -/
theorem alg1DenseOpCount_ge : T * (bomLayerCount A - 1) * (2 * n ^ 2) ≤ alg1DenseOpCount A T := by
  simp only [alg1DenseOpCount_def, denseVecMatOpCount_def, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_assoc]
  have := Nat.mul_le_mul_left (bomLayerCount A - 1)
    (by omega : 2 * n ^ 2 ≤ 2 * n + 2 * n ^ 2 + 2 * n)
  exact Nat.mul_le_mul_left T (by omega)

/-- Sparse Algorithm 1 executes at least `T * (bomLayerCount A - 1) * (4 * n)` inner-loop ops. -/
theorem alg1SparseOpCount_ge_layers :
    T * (bomLayerCount A - 1) * (4 * n) ≤ alg1SparseOpCount A T := by
  simp only [alg1SparseOpCount_def, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_assoc]
  have := Nat.mul_le_mul_left (bomLayerCount A - 1)
    (by omega : 4 * n ≤ 2 * n + sparseVecMatOpCount A + 2 * n)
  exact Nat.mul_le_mul_left T (by omega)

/-- Sparse Algorithm 1 executes at least `T * n` operations over `T` periods. -/
theorem alg1SparseOpCount_ge : T * n ≤ alg1SparseOpCount A T := by
  simp only [alg1SparseOpCount_def, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact Nat.mul_le_mul_left T (by omega)

/-- Finite-difference gradient estimation executes at least `T * n ^ 2` operations. -/
theorem finiteDiffSparseOpCount_ge : T * n ^ 2 ≤ finiteDiffSparseOpCount A T := by
  rw [finiteDiffSparseOpCount_def, show T * n ^ 2 = n * (T * n) by ring]
  exact Nat.mul_le_mul (Nat.le_succ n) (alg1SparseOpCount_ge A T)

/-- Dense Algorithm 2 executes at least `T * (bomLayerCount A - 1) * (2 * n ^ 3)` operations. -/
theorem alg2DenseOpCount_ge : T * (bomLayerCount A - 1) * (2 * n ^ 3) ≤ alg2DenseOpCount A T := by
  simp only [alg2DenseOpCount_def, denseMatMulOpCount_def, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_assoc]
  have := Nat.mul_le_mul_left (bomLayerCount A - 1)
    (by omega : 2 * n ^ 3 ≤ n ^ 2 + 2 * n ^ 3 + 2 * n ^ 2)
  exact Nat.mul_le_mul_left T (by omega)

/-- Sparse Algorithm 2 executes at least `T * (bomLayerCount A - 1) * (3 * n ^ 2)` inner ops. -/
theorem alg2SparseOpCount_ge_layers :
    T * (bomLayerCount A - 1) * (3 * n ^ 2) ≤ alg2SparseOpCount A T := by
  simp only [alg2SparseOpCount_def, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_assoc]
  have := Nat.mul_le_mul_left (bomLayerCount A - 1)
    (by omega : 3 * n ^ 2 ≤ n ^ 2 + sparseMatMulOpCount A + 2 * n ^ 2)
  exact Nat.mul_le_mul_left T (by omega)

/-- Sparse Algorithm 2 executes at least `T * n ^ 2` operations over `T` periods. -/
theorem alg2SparseOpCount_ge : T * n ^ 2 ≤ alg2SparseOpCount A T := by
  simp only [alg2SparseOpCount_def, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact Nat.mul_le_mul_left T (by omega)

/-- Dense Back-Propagation executes at least `T * (bomLayerCount A - 1) * (2 * n ^ 2)` ops. -/
theorem bpDenseOpCount_ge : T * (bomLayerCount A - 1) * (2 * n ^ 2) ≤ bpDenseOpCount A T := by
  rw [bpDenseOpCount_def]; simp only [bpPart2DenseOpCount_def, denseVecMatOpCount_def,
    Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_assoc]
  have := Nat.mul_le_mul_left (bomLayerCount A - 1) (by omega : 2 * n ^ 2 ≤ 3 * n + 2 * n ^ 2)
  exact le_add_of_le_right (Nat.mul_le_mul_left T (by omega))

/-- Sparse Back-Propagation executes at least `T * (bomLayerCount A - 1) * (3 * n)` inner ops. -/
theorem bpSparseOpCount_ge_layers :
    T * (bomLayerCount A - 1) * (3 * n) ≤ bpSparseOpCount A T := by
  rw [bpSparseOpCount_def]; simp only [bpPart2SparseOpCount_def, Finset.sum_const,
    Finset.card_range, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]
  have := Nat.mul_le_mul_left (bomLayerCount A - 1)
    (by omega : 3 * n ≤ 3 * n + sparseVecMatOpCount A)
  exact le_add_of_le_right (Nat.mul_le_mul_left T (by omega))

/-- Sparse Back-Propagation executes at least `T * n` operations over `T` periods. -/
theorem bpSparseOpCount_ge : T * n ≤ bpSparseOpCount A T := by
  rw [bpSparseOpCount_def]
  simp only [bpPart1OpCount_def, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact le_add_of_le_left (Nat.mul_le_mul_left T (by omega))

end LowerBounds

/-! ### General-Depth and Bounded-Depth Asymptotic Complexity Bounds -/

private lemma isBigO_of_nat_bound {ι : Type*} {l : Filter ι} (c : ℝ) {f : ι → ℕ} {g : ι → ℝ}
    (hg : ∀ᶠ k in l, 0 ≤ g k) (h : ∀ᶠ k in l, (f k : ℝ) ≤ c * g k) :
    (fun k ↦ (f k : ℝ)) =O[l] g :=
  IsBigO.of_bound c ((hg.and h).mono fun _ ⟨hgk, hk⟩ ↦ by
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hgk])
private lemma isTheta_of_isBigO_ge {ι : Type*} {l : Filter ι} {f : ι → ℕ} {g : ι → ℝ}
    (hO : (fun k ↦ (f k : ℝ)) =O[l] g) (hg : ∀ k, 0 ≤ g k) (hle : ∀ k, g k ≤ (f k : ℝ)) :
    (fun k ↦ (f k : ℝ)) =Θ[l] g :=
  ⟨hO, IsBigO.of_bound' <| Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (hg k), Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hle k⟩
private lemma isBigO_drop_layers {ι : Type*} {l : Filter ι} {n T : ι → ℕ} {L : ℕ}
    {A : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} {g : ι → ℝ} (hg : ∀ᶠ k in l, 0 ≤ g k)
    (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L) :
    (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) * g k) =O[l] (fun k ↦ (T k : ℝ) * g k) := by
  refine IsBigO.of_bound (L : ℝ) ((hg.and hL).mono fun k ⟨hgk, hLk⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), show
    (T k : ℝ) * (bomLayerCount (A k) : ℝ) * g k = (bomLayerCount (A k) : ℝ) * ((T k : ℝ) * g k)
    by ring]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLk) (by positivity)
private lemma isBigO_sparse_pow {ι : Type*} {l : Filter ι} {n : ι → ℕ} (T : ι → ℕ)
    {A : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} {L : ℕ} {c : ℝ} (p : ℕ)
    (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L) (hc : 0 < c)
    (hDen : ∀ᶠ k in l, c ≤ (n k : ℝ) * bomDensity (A k)) :
    (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) *
        ((n k : ℝ) ^ p + bomDensity (A k) * (n k : ℝ) ^ (p + 1))) =O[l]
      (fun k ↦ (T k : ℝ) * bomDensity (A k) * (n k : ℝ) ^ (p + 1)) := by
  refine IsBigO.of_bound ((L : ℝ) * (c⁻¹ + 1)) ((hL.and hDen).mono fun k ⟨hLk, hDk⟩ ↦ ?_)
  have hρ := bomDensity_nonneg (A k)
  have hnp : (n k : ℝ) ^ p ≤ c⁻¹ * (bomDensity (A k) * (n k : ℝ) ^ (p + 1)) :=
    (le_inv_mul_iff₀ hc).mpr <| (mul_le_mul_of_nonneg_right hDk
      (pow_nonneg (Nat.cast_nonneg _) p)).trans_eq (by rw [pow_succ']; ring)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLk) (Nat.cast_nonneg _))
    (by linarith : _ ≤ (c⁻¹ + 1) * (bomDensity (A k) * (n k : ℝ) ^ (p + 1)))
    (by positivity) (by positivity)).trans_eq (by ring)
private lemma isBigO_const_deg_pow {ι : Type*} {l : Filter ι} {n : ι → ℕ} (T : ι → ℕ)
    {A : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ} {L : ℕ} {C : ℝ} (p : ℕ)
    (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hDeg : ∀ᶠ k in l, (n k : ℝ) * bomDensity (A k) ≤ C) :
    (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) *
        ((n k : ℝ) ^ p + bomDensity (A k) * (n k : ℝ) ^ (p + 1))) =O[l]
      (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ p) := by
  refine IsBigO.of_bound ((L : ℝ) * (1 + max C 0)) ((hL.and hDeg).mono fun k ⟨hLk, hCk⟩ ↦ ?_)
  have hρ := bomDensity_nonneg (A k)
  have hmul : bomDensity (A k) * (n k : ℝ) ^ (p + 1) ≤ max C 0 * (n k : ℝ) ^ p := by
    rw [pow_succ', show bomDensity (A k) * ((n k : ℝ) * (n k : ℝ) ^ p) =
      ((n k : ℝ) * bomDensity (A k)) * (n k : ℝ) ^ p by ring]
    exact mul_le_mul_of_nonneg_right (hCk.trans (le_max_left C 0))
      (pow_nonneg (Nat.cast_nonneg _) p)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLk) (Nat.cast_nonneg _))
    (by linarith : _ ≤ (1 + max C 0) * (n k : ℝ) ^ p)
    (by positivity) (by positivity)).trans_eq (by ring)

section AsymptoticBounds

variable {ι : Type*} (l : Filter ι) (n T : ι → ℕ) (A : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ)

/-- General-depth dense complexity bound for Algorithm 1: `O(T * n_l * n^2)`. -/
theorem theorem1_general_dense (hn : ∀ᶠ k in l, 1 ≤ n k) :
    (fun k ↦ (alg1DenseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) * (n k : ℝ) ^ 2) := by
  refine isBigO_of_nat_bound 37 (Eventually.of_forall fun _ ↦ by positivity)
    (hn.mono fun k hk ↦ ?_)
  have hIt := (alg1ItemLoop_le (A k)).trans
    (Nat.add_le_add_right (sum_card_upstreamItems_le_sq (A k)) _)
  have hn1 : 1 ≤ n k ^ 2 := by nlinarith
  have hn2 : n k ≤ n k ^ 2 := by nlinarith
  have hIn := Nat.mul_le_mul_left (bomLayerCount (A k) - 1)
    (by omega : 2 * n k + 2 * n k ^ 2 + 2 * n k ≤ 6 * n k ^ 2)
  have hNat : alg1DenseOpCount (A k) (T k) ≤ 37 * (T k * bomLayerCount (A k) * n k ^ 2) := by
    simp only [alg1DenseOpCount_def, denseVecMatOpCount_def, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    exact mul_layer_bound 6 31 37 (X := n k ^ 2) (one_le_layers (A k)) (by omega)
  exact_mod_cast hNat

/-- General-depth sparse complexity bound for Algorithm 1: `O(T * n_l * (n + ρ * n^2))`. -/
theorem theorem1_general_sparse (hn : ∀ᶠ k in l, 2 ≤ n k) (hA : ∀ k i j, 0 ≤ A k i j)
    (hDiag : ∀ k i, A k i i = 0) :
    (fun k ↦ (alg1SparseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) *
        ((n k : ℝ) + bomDensity (A k) * (n k : ℝ) ^ 2)) := by
  refine isBigO_of_nat_bound 28
    (Eventually.of_forall fun k ↦ by have := bomDensity_nonneg (A k); positivity)
    (hn.mono fun k hnk ↦ ?_)
  have hIt : alg1ItemLoopOpCount (A k) ≤ bomEdgeCount (A k) + 3 * n k := by
    simpa [sum_card_upstreamItems_eq_bomEdgeCount (hA k) (hDiag k)] using alg1ItemLoop_le (A k)
  have hIn := Nat.mul_le_mul_left (bomLayerCount (A k) - 1)
    (by omega : 2 * n k + 2 * bomEdgeCount (A k) + 2 * n k ≤ 4 * (n k + bomEdgeCount (A k)))
  have hNat : alg1SparseOpCount (A k) (T k) ≤
      28 * (T k * bomLayerCount (A k) * (n k + bomEdgeCount (A k))) := by
    simp only [alg1SparseOpCount_def, sparseVecMatOpCount_def, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    exact mul_layer_bound 4 24 28 (X := n k + bomEdgeCount (A k)) (one_le_layers (A k)) (by omega)
  exact cast_sparse_bound hNat (bomEdgeCount_le_bomDensity_mul_sq hnk (A k))

/-- General-depth dense complexity bound for Algorithm 2 (IPA): `O(T * n_l * n^3)`. -/
theorem theorem2_general_dense (hn : ∀ᶠ k in l, 1 ≤ n k) :
    (fun k ↦ (alg2DenseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) * (n k : ℝ) ^ 3) := by
  refine isBigO_of_nat_bound 39 (Eventually.of_forall fun _ ↦ by positivity)
    (hn.mono fun k hk ↦ ?_)
  have hIt := alg2ItemLoop_le (A k)
  have hn23 : n k ^ 2 ≤ n k ^ 3 := Nat.pow_le_pow_right hk (by omega)
  have hn13 : n k ≤ n k ^ 3 := (show n k ≤ n k ^ 2 by nlinarith).trans hn23
  have hIn := Nat.mul_le_mul_left (bomLayerCount (A k) - 1)
    (by omega : n k ^ 2 + 2 * n k ^ 3 + 2 * n k ^ 2 ≤ 5 * n k ^ 3)
  have hNat : alg2DenseOpCount (A k) (T k) ≤ 39 * (T k * bomLayerCount (A k) * n k ^ 3) := by
    simp only [alg2DenseOpCount_def, denseMatMulOpCount_def, denseVecMatOpCount_def,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact mul_layer_bound 5 34 39 (X := n k ^ 3) (one_le_layers (A k)) (by omega)
  exact_mod_cast hNat

/-- General-depth sparse complexity bound for Algorithm 2: `O(T * n_l * (n^2 + ρ * n^3))`. -/
theorem theorem2_general_sparse (hn : ∀ᶠ k in l, 2 ≤ n k) :
    (fun k ↦ (alg2SparseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) *
        ((n k : ℝ) ^ 2 + bomDensity (A k) * (n k : ℝ) ^ 3)) := by
  refine isBigO_of_nat_bound 31
    (Eventually.of_forall fun k ↦ by have := bomDensity_nonneg (A k); positivity)
    (hn.mono fun k hnk ↦ ?_)
  have hIt := alg2ItemLoop_le (A k)
  have hn12 : n k ≤ n k ^ 2 := by nlinarith
  have hSp : sparseMatMulOpCount (A k) = 2 * (bomEdgeCount (A k) * n k) := by
    rw [sparseMatMulOpCount_def, Nat.mul_assoc]
  have hIn := Nat.mul_le_mul_left (bomLayerCount (A k) - 1)
    (by omega : n k ^ 2 + 2 * (bomEdgeCount (A k) * n k) + 2 * n k ^ 2 ≤
      3 * (n k ^ 2 + bomEdgeCount (A k) * n k))
  have hNat : alg2SparseOpCount (A k) (T k) ≤
      31 * (T k * bomLayerCount (A k) * (n k ^ 2 + bomEdgeCount (A k) * n k)) := by
    simp only [alg2SparseOpCount_def, hSp, denseVecMatOpCount_def, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    exact mul_layer_bound 3 28 31 (X := n k ^ 2 + bomEdgeCount (A k) * n k)
      (one_le_layers (A k)) (by omega)
  have hedge : ((bomEdgeCount (A k) * n k : ℕ) : ℝ) ≤ bomDensity (A k) * (n k : ℝ) ^ 3 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (bomEdgeCount_le_bomDensity_mul_sq hnk (A k))
      (Nat.cast_nonneg (n k))).trans_eq (by ring)
  simpa using cast_sparse_bound hNat hedge

/-- General-depth dense complexity bound for Back-Propagation: `O(T * n_l * n^2)`. -/
theorem theorem3_general_dense (hn : ∀ᶠ k in l, 1 ≤ n k) :
    (fun k ↦ (bpDenseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) * (n k : ℝ) ^ 2) := by
  refine isBigO_of_nat_bound 49 (Eventually.of_forall fun _ ↦ by positivity)
    (hn.mono fun k hk ↦ ?_)
  have hn12 : n k ≤ n k ^ 2 := by nlinarith
  have h1 : bpPart1OpCount (A k) (T k) ≤ 14 * (T k * bomLayerCount (A k) * n k ^ 2) := by
    rw [show 14 * (T k * bomLayerCount (A k) * n k ^ 2) =
      14 * T k * bomLayerCount (A k) * n k ^ 2 by ring]
    exact (bpPart1OpCount_le (A k) (T k)).trans (Nat.mul_le_mul_left _ hn12)
  have hSum : (∑ i : Fin (n k), if (upstreamItems (A k) i).Nonempty then 2 * n k else 0) ≤
      2 * n k ^ 2 :=
    (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega : _ ≤ ∑ _i : Fin (n k), 2 * n k).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring)
  have hIn := Nat.mul_le_mul_left (bomLayerCount (A k) - 1)
    (by omega : 3 * n k + 2 * n k ^ 2 ≤ 5 * n k ^ 2)
  have h2 : bpPart2DenseOpCount (A k) (T k) ≤ 35 * (T k * bomLayerCount (A k) * n k ^ 2) := by
    simp only [bpPart2DenseOpCount_def, denseVecMatOpCount_def, Finset.sum_const,
      Finset.card_range, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact mul_layer_bound 5 30 35 (X := n k ^ 2) (one_le_layers (A k)) (by omega)
  have hNat : bpDenseOpCount (A k) (T k) ≤ 49 * (T k * bomLayerCount (A k) * n k ^ 2) := by
    rw [bpDenseOpCount_def]; omega
  exact_mod_cast hNat

/-- General-depth sparse complexity bound for Back-Propagation: `O(T * n_l * (n + ρ * n^2))`. -/
theorem theorem3_general_sparse (hn : ∀ᶠ k in l, 2 ≤ n k) (hA : ∀ k i j, 0 ≤ A k i j)
    (hDiag : ∀ k i, A k i i = 0) :
    (fun k ↦ (bpSparseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * (bomLayerCount (A k) : ℝ) *
        ((n k : ℝ) + bomDensity (A k) * (n k : ℝ) ^ 2)) := by
  refine isBigO_of_nat_bound 39
    (Eventually.of_forall fun k ↦ by have := bomDensity_nonneg (A k); positivity)
    (hn.mono fun k hnk ↦ ?_)
  have h1 : bpPart1OpCount (A k) (T k) ≤
      14 * (T k * bomLayerCount (A k) * (n k + bomEdgeCount (A k))) := by
    rw [show 14 * (T k * bomLayerCount (A k) * (n k + bomEdgeCount (A k))) =
      14 * T k * bomLayerCount (A k) * (n k + bomEdgeCount (A k)) by ring]
    exact (bpPart1OpCount_le (A k) (T k)).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hSum : (∑ i : Fin (n k), 2 * (upstreamItems (A k) i).card) = 2 * bomEdgeCount (A k) := by
    rw [← Finset.mul_sum, sum_card_upstreamItems_eq_bomEdgeCount (hA k) (hDiag k)]
  have hIn := Nat.mul_le_mul_left (bomLayerCount (A k) - 1)
    (by omega : 3 * n k + 2 * bomEdgeCount (A k) ≤ 3 * (n k + bomEdgeCount (A k)))
  have h2 : bpPart2SparseOpCount (A k) (T k) ≤
      25 * (T k * bomLayerCount (A k) * (n k + bomEdgeCount (A k))) := by
    simp only [bpPart2SparseOpCount_def, sparseVecMatOpCount_def, hSum, Finset.sum_const,
      Finset.card_range, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact mul_layer_bound 3 22 25 (X := n k + bomEdgeCount (A k)) (one_le_layers (A k)) (by omega)
  have hNat : bpSparseOpCount (A k) (T k) ≤
      39 * (T k * bomLayerCount (A k) * (n k + bomEdgeCount (A k))) := by
    rw [bpSparseOpCount_def]; omega
  exact cast_sparse_bound hNat (bomEdgeCount_le_bomDensity_mul_sq hnk (A k))

/-- Theorem 1 (`main.tex:432-435`), dense case: `O(T * n^2)` under bounded BOM layer depth. -/
theorem theorem1_dense {L : ℕ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 1 ≤ n k) :
    (fun k ↦ (alg1DenseOpCount (A k) (T k) : ℝ)) =O[l] (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ 2) :=
  (theorem1_general_dense l n T A hn).trans
    (isBigO_drop_layers (Eventually.of_forall fun _ ↦ sq_nonneg _) hL)

/-- Theorem 1 (`main.tex:432-435`), sparse case: `O(T * ρ * n^2)` under `bomLayerCount ≤ L` and
`c ≤ n * ρ` (`0 < c`). -/
theorem theorem1_sparse {L : ℕ} {c : ℝ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 2 ≤ n k) (hA : ∀ k i j, 0 ≤ A k i j) (hDiag : ∀ k i, A k i i = 0)
    (hc : 0 < c) (hDen : ∀ᶠ k in l, c ≤ (n k : ℝ) * bomDensity (A k)) :
    (fun k ↦ (alg1SparseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * bomDensity (A k) * (n k : ℝ) ^ 2) :=
  (theorem1_general_sparse l n T A hn hA hDiag).trans
    (by simpa only [pow_one] using isBigO_sparse_pow T 1 hL hc hDen)

/-- Theorem 1 (`main.tex:432-435`), constant average degree (`eqn:sparsity`, `n * ρ ≤ C`):
`O(T * n)` under bounded BOM layer depth. -/
theorem theorem1_sparse_const_degree {L : ℕ} {C : ℝ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 2 ≤ n k) (hA : ∀ k i j, 0 ≤ A k i j) (hDiag : ∀ k i, A k i i = 0)
    (hDeg : ∀ᶠ k in l, (n k : ℝ) * bomDensity (A k) ≤ C) :
    (fun k ↦ (alg1SparseOpCount (A k) (T k) : ℝ)) =O[l] (fun k ↦ (T k : ℝ) * (n k : ℝ)) :=
  (theorem1_general_sparse l n T A hn hA hDiag).trans
    (by simpa only [pow_one] using isBigO_const_deg_pow T 1 hL hDeg)

/-- Theorem 2 (`main.tex:504-507`), dense case: `O(T * n^3)` under bounded BOM layer depth. -/
theorem theorem2_dense {L : ℕ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 1 ≤ n k) :
    (fun k ↦ (alg2DenseOpCount (A k) (T k) : ℝ)) =O[l] (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ 3) :=
  (theorem2_general_dense l n T A hn).trans
    (isBigO_drop_layers (Eventually.of_forall fun k ↦ pow_nonneg (Nat.cast_nonneg (n k)) 3) hL)

/-- Theorem 2 (`main.tex:504-507`), sparse case: `O(T * ρ * n^3)` under `bomLayerCount ≤ L` and
`c ≤ n * ρ` (`0 < c`). -/
theorem theorem2_sparse {L : ℕ} {c : ℝ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 2 ≤ n k) (hc : 0 < c) (hDen : ∀ᶠ k in l, c ≤ (n k : ℝ) * bomDensity (A k)) :
    (fun k ↦ (alg2SparseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * bomDensity (A k) * (n k : ℝ) ^ 3) :=
  (theorem2_general_sparse l n T A hn).trans (isBigO_sparse_pow T 2 hL hc hDen)

/-- Theorem 2 (`main.tex:504-507`), constant average degree (`eqn:sparsity`, `n * ρ ≤ C`):
`O(T * n^2)` under bounded BOM layer depth. -/
theorem theorem2_sparse_const_degree {L : ℕ} {C : ℝ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 2 ≤ n k) (hDeg : ∀ᶠ k in l, (n k : ℝ) * bomDensity (A k) ≤ C) :
    (fun k ↦ (alg2SparseOpCount (A k) (T k) : ℝ)) =O[l] (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ 2) :=
  (theorem2_general_sparse l n T A hn).trans (isBigO_const_deg_pow T 2 hL hDeg)

/-- Remark 2 (`remark.finite`, `main.tex:509-512`): under bounded BOM layer depth and constant
average degree (`eqn:sparsity`), both `(n + 1)`-replication finite-difference estimation and
single-run sparse IPA have exact order `Θ(T * n^2)` and satisfy
`alg2SparseOpCount =Θ[l] finiteDiffSparseOpCount`. -/
theorem remark2_finiteDiff_and_ipa_same_order {L : ℕ} {C : ℝ}
    (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L) (hn : ∀ᶠ k in l, 2 ≤ n k)
    (hA : ∀ k i j, 0 ≤ A k i j) (hDiag : ∀ k i, A k i i = 0)
    (hDeg : ∀ᶠ k in l, (n k : ℝ) * bomDensity (A k) ≤ C) :
    ((fun k ↦ (finiteDiffSparseOpCount (A k) (T k) : ℝ)) =Θ[l]
        (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ 2)) ∧
      ((fun k ↦ (alg2SparseOpCount (A k) (T k) : ℝ)) =Θ[l]
        (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ 2)) ∧
      ((fun k ↦ (alg2SparseOpCount (A k) (T k) : ℝ)) =Θ[l]
        (fun k ↦ (finiteDiffSparseOpCount (A k) (T k) : ℝ))) := by
  have hFDO : (fun k ↦ (finiteDiffSparseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ 2) := by
    obtain ⟨M, hM⟩ := (theorem1_sparse_const_degree l n T A hL hn hA hDiag hDeg).bound
    refine isBigO_of_nat_bound (2 * max M 0) (Eventually.of_forall fun _ ↦ by positivity)
      ((hn.and hM).mono fun k ⟨hnk, hMk⟩ ↦ ?_)
    have hnn2 : 0 ≤ (T k : ℝ) * (n k : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn2] at hMk
    have hMk' := hMk.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hnn2)
    have hn1 : ((n k + 1 : ℕ) : ℝ) ≤ 2 * (n k : ℝ) := by
      push_cast; linarith [show (2 : ℝ) ≤ (n k : ℝ) by exact_mod_cast hnk]
    rw [finiteDiffSparseOpCount_def, Nat.cast_mul]
    exact (mul_le_mul hn1 hMk' (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hFD := isTheta_of_isBigO_ge hFDO (fun _ ↦ by positivity) fun k ↦ by
    exact_mod_cast finiteDiffSparseOpCount_ge (A k) (T k)
  have hIPA := isTheta_of_isBigO_ge (theorem2_sparse_const_degree l n T A hL hn hDeg)
    (fun _ ↦ by positivity) fun k ↦ by exact_mod_cast alg2SparseOpCount_ge (A k) (T k)
  exact ⟨hFD, hIPA, hIPA.trans ⟨hFD.2, hFD.1⟩⟩

/-- Theorem 3 (`main.tex:614-617`), dense case: `O(T * n^2)` under bounded BOM layer depth. -/
theorem theorem3_dense {L : ℕ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 1 ≤ n k) :
    (fun k ↦ (bpDenseOpCount (A k) (T k) : ℝ)) =O[l] (fun k ↦ (T k : ℝ) * (n k : ℝ) ^ 2) :=
  (theorem3_general_dense l n T A hn).trans
    (isBigO_drop_layers (Eventually.of_forall fun _ ↦ sq_nonneg _) hL)

/-- Theorem 3 (`main.tex:614-617`), sparse case: `O(T * ρ * n^2)` under `bomLayerCount ≤ L` and
`c ≤ n * ρ` (`0 < c`). -/
theorem theorem3_sparse {L : ℕ} {c : ℝ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 2 ≤ n k) (hA : ∀ k i j, 0 ≤ A k i j) (hDiag : ∀ k i, A k i i = 0)
    (hc : 0 < c) (hDen : ∀ᶠ k in l, c ≤ (n k : ℝ) * bomDensity (A k)) :
    (fun k ↦ (bpSparseOpCount (A k) (T k) : ℝ)) =O[l]
      (fun k ↦ (T k : ℝ) * bomDensity (A k) * (n k : ℝ) ^ 2) :=
  (theorem3_general_sparse l n T A hn hA hDiag).trans
    (by simpa only [pow_one] using isBigO_sparse_pow T 1 hL hc hDen)

/-- Theorem 3 (`main.tex:614-617`), constant average degree (`eqn:sparsity`, `n * ρ ≤ C`):
`O(T * n)` under bounded BOM layer depth. -/
theorem theorem3_sparse_const_degree {L : ℕ} {C : ℝ} (hL : ∀ᶠ k in l, bomLayerCount (A k) ≤ L)
    (hn : ∀ᶠ k in l, 2 ≤ n k) (hA : ∀ k i j, 0 ≤ A k i j) (hDiag : ∀ k i, A k i i = 0)
    (hDeg : ∀ᶠ k in l, (n k : ℝ) * bomDensity (A k) ≤ C) :
    (fun k ↦ (bpSparseOpCount (A k) (T k) : ℝ)) =O[l] (fun k ↦ (T k : ℝ) * (n k : ℝ)) :=
  (theorem3_general_sparse l n T A hn hA hDiag).trans
    (by simpa only [pow_one] using isBigO_const_deg_pow T 1 hL hDeg)

end AsymptoticBounds

/-! ### Joint Non-Vacuity Witness Along `Filter.atTop` -/

/-- Two-echelon star BOM on `n` items where raw material `0` feeds every assembly item `j > 0`. -/
def starAssemblyBom (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ 0 < j.1 then 1 else 0
@[simp] theorem starAssemblyBom_apply {n : ℕ} (i j : Fin n) :
    starAssemblyBom n i j = if i.1 = 0 ∧ 0 < j.1 then 1 else 0 := by rfl

private lemma starAssemblyBom_layers_le_two {n : ℕ} (hn : 1 ≤ n) :
    bomLayerCount (starAssemblyBom n) ≤ 2 := by
  have hsq : starAssemblyBom n ^ 2 = 0 := by
    ext i j; rw [sq, Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m.1 = 0 <;> simp [starAssemblyBom_apply, hm]
  rw [bomLayerCount_def]
  have hsup : sSup {r : ℕ | ∃ i j : Fin n, 0 < (starAssemblyBom n ^ r) i j} ≤ 1 := by
    refine csSup_le ⟨0, ⟨⟨0, hn⟩, ⟨0, hn⟩, by simp⟩⟩ fun r ⟨_, _, hpos⟩ ↦ ?_
    rcases r with _ | _ | r; · omega
    · omega
    · rw [Nat.add_comm r 2, pow_add, hsq, zero_mul, Matrix.zero_apply] at hpos; linarith
  omega

private lemma starAssemblyBom_mul_bomDensity {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * bomDensity (starAssemblyBom n) = 1 := by
  have hA : ∀ i j, 0 ≤ starAssemblyBom n i j := fun _ _ ↦ by
    simp only [starAssemblyBom_apply]; split_ifs <;> norm_num
  have hD : ∀ i, starAssemblyBom n i i = 0 := fun _ ↦ by simp [starAssemblyBom_apply]
  have hcard : bomEdgeCount (starAssemblyBom n) = n - 1 := by
    rw [← sum_card_upstreamItems_eq_bomEdgeCount hA hD]
    have hup : ∀ j : Fin n, (upstreamItems (starAssemblyBom n) j).card =
        if 0 < j.1 then 1 else 0 := fun j ↦ by
      by_cases hj : 0 < j.1
      · rw [show upstreamItems (starAssemblyBom n) j = {⟨0, by omega⟩} by
          ext x; simp [mem_upstreamItems_iff, hj, Fin.ext_iff]]; simp [hj]
      · rw [show upstreamItems (starAssemblyBom n) j = ∅ by
          ext x; simp [mem_upstreamItems_iff, hj]]; simp [hj]
    simp_rw [hup]; rw [Fin.sum_univ_eq_sum_range (fun m ↦ if 0 < m then 1 else 0) n]
    rcases n with _ | m; · omega
    rw [Finset.sum_range_succ']; simp
  rw [bomDensity_of_two_le hn, hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  field_simp

/-- Joint non-vacuity witness: `starAssemblyBom (k + 2)` with `T k = k + 1` along `Filter.atTop`
satisfies all hypotheses of Theorems 1, 2, 3 and Remark 2 (`L = 2`, `c = C = 1`). -/
theorem starAssemblyBom_complexity_nonvacuous :
    Filter.NeBot (Filter.atTop : Filter ℕ) ∧
      (∀ᶠ k : ℕ in Filter.atTop,
        1 ≤ ((k + 2 : ℕ) : ℝ) * bomDensity (starAssemblyBom (k + 2))) ∧
      ((fun k ↦ (alg1SparseOpCount (starAssemblyBom (k + 2)) (k + 1) : ℝ)) =Θ[Filter.atTop]
        (fun k ↦ ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) ∧
      ((fun k ↦ (bpSparseOpCount (starAssemblyBom (k + 2)) (k + 1) : ℝ)) =Θ[Filter.atTop]
        (fun k ↦ ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) ∧
      ((fun k ↦ (alg2SparseOpCount (starAssemblyBom (k + 2)) (k + 1) : ℝ)) =Θ[Filter.atTop]
        (fun k ↦ (finiteDiffSparseOpCount (starAssemblyBom (k + 2)) (k + 1) : ℝ))) := by
  have hL : ∀ᶠ k : ℕ in Filter.atTop, bomLayerCount (starAssemblyBom (k + 2)) ≤ 2 :=
    Eventually.of_forall fun _ ↦ starAssemblyBom_layers_le_two (by omega)
  have hn : ∀ᶠ k : ℕ in Filter.atTop, 2 ≤ k + 2 := Eventually.of_forall fun _ ↦ by omega
  have hA : ∀ k i j, 0 ≤ starAssemblyBom (k + 2) i j := fun _ _ _ ↦ by
    simp only [starAssemblyBom_apply]; split_ifs <;> norm_num
  have hD : ∀ k i, starAssemblyBom (k + 2) i i = 0 := fun _ _ ↦ by simp [starAssemblyBom_apply]
  have hDen : ∀ᶠ k : ℕ in Filter.atTop,
      1 ≤ ((k + 2 : ℕ) : ℝ) * bomDensity (starAssemblyBom (k + 2)) :=
    Eventually.of_forall fun _ ↦ (starAssemblyBom_mul_bomDensity (by omega)).ge
  have hDeg : ∀ᶠ k : ℕ in Filter.atTop,
      ((k + 2 : ℕ) : ℝ) * bomDensity (starAssemblyBom (k + 2)) ≤ 1 :=
    Eventually.of_forall fun _ ↦ (starAssemblyBom_mul_bomDensity (by omega)).le
  have h1 := isTheta_of_isBigO_ge
    (theorem1_sparse_const_degree Filter.atTop _ _ _ hL hn hA hD hDeg) (fun _ ↦ by positivity)
    fun k ↦ by exact_mod_cast alg1SparseOpCount_ge (starAssemblyBom (k + 2)) (k + 1)
  have h3 := isTheta_of_isBigO_ge
    (theorem3_sparse_const_degree Filter.atTop _ _ _ hL hn hA hD hDeg) (fun _ ↦ by positivity)
    fun k ↦ by exact_mod_cast bpSparseOpCount_ge (starAssemblyBom (k + 2)) (k + 1)
  have h2 := remark2_finiteDiff_and_ipa_same_order Filter.atTop (fun k ↦ k + 2) (fun k ↦ k + 1)
    (fun k ↦ starAssemblyBom (k + 2)) hL hn hA hD hDeg
  exact ⟨Filter.atTop_neBot, hDen, h1, h3, h2.2.2⟩

end Papers.arxiv_2201_05868
