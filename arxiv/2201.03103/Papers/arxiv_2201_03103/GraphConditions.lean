module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusSeminorm
public import Papers.arxiv_2201_03103.AffineSemicontraction
public import Papers.arxiv_2201_03103.LogSeminorms
public import Papers.arxiv_2201_03103.MainEquivalence

/-!
# Graph Theoretical Conditions for Consensus Semicontractivity

Formalization of Section VI (, `main.tex:2029-2125`) of `arXiv:2201.03103v3`
(*Dual Seminorms, Ergodic Coefficients and Semicontraction Theory*) under standard Lean axioms.

## Main declarations

* `dt_averaging_dist_one_of_primitive`, `dt_averaging_dist_two_of_weaklyConnected`,
  `dt_averaging_dist_top_of_globallyReachable` (`Lemma \ref{lem:averaging}`): discrete-time
  averaging $x(k + 1) = A x(k)$ is strongly semicontracting in $\seminorm{\cdot}{\dist, p}$ for
  $p \in \{1, 2, \infty\}$ under primitivity (with double stochasticity), weak connectivity with
  positive diagonal (with double stochasticity), and global reachability with positive diagonal
  (for row-stochastic $A$).
* `ct_averaging_dist_one_of_inDeg`, `ct_averaging_dist_two_of_weaklyConnected`,
  `ct_averaging_dist_top_of_commonOutNeighbor` (`Lemma \ref{lem:averaging_ct}`): continuous-time
  averaging $\dot{x}(t) = -L x(t)$ is strongly infinitesimally semicontracting in
  $\seminorm{\cdot}{\dist, p}$ for $p \in \{1, 2, \infty\}$ under the $\lfloor n / 2 \rfloor$
  in-neighbor condition (doubly stochastic), weak connectivity (doubly stochastic), and weak
  adjacency or common out-neighbor (nonnegative loopless $A$).
* `exists_dt_averaging_witness`, `exists_ct_averaging_witness`: nontrivial $3 \times 3$
  non-symmetric joint standing-hypothesis non-vacuity witnesses.
-/

public section

open ENNReal Filter Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace MatrixOrder

namespace Papers.arxiv_2201_03103

/-! ### 1. Private helpers for consensus kernels, powers, and quadratic identities -/

section Helpers

private lemma distSeminorm_span_onesVec_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (x : Fin n → ℝ) :
    distSeminorm p (Submodule.span ℝ {onesVec n}) x = 0 := by
  rw [← mem_seminormKernel_iff, seminormKernel_distSeminorm, Submodule.mem_span_singleton]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact ⟨0, Subsingleton.elim _ _⟩
  · exact ⟨x 0, funext fun i ↦ by fin_cases i; simp⟩

private lemma inducedSeminorm_dist_span_onesVec_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix (Fin n) (Fin n) ℝ) :
    inducedSeminorm (distSeminorm p (Submodule.span ℝ {onesVec n})) M = 0 := by
  obtain ⟨x, _, _, hmax⟩ :=
    exists_isMaxOn_inducedSeminorm (distSeminorm p (Submodule.span ℝ {onesVec n})) M
  rw [hmax, distSeminorm_span_onesVec_eq_zero_of_le_one hn p (M *ᵥ x)]

private lemma isSubspaceInvariantOn_mulVec_span_onesVec_of_rowStochastic {n : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    IsSubspaceInvariantOn (fun x ↦ A *ᵥ x)
      (seminormKernel (distSeminorm p (Submodule.span ℝ {onesVec n}))) Set.univ := by
  rw [isSubspaceInvariantOn_iff]
  intro z _ v hv
  rw [seminormKernel_distSeminorm] at hv ⊢
  rw [← mulVec_sub, add_sub_cancel_left]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hA1 : A *ᵥ onesVec n = onesVec n := Matrix.one_vecMul_of_mem_rowStochastic hA
  rw [mulVec_smul, hA1]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))

private lemma dtFlow_const_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k m : ℕ)
    (x : Fin n → ℝ) :
    dtFlow (fun _ z ↦ A *ᵥ z) k m x = (A ^ m) *ᵥ x := by
  induction m with
  | zero => simp
  | succ m ih => rw [dtFlow_succ, ih, mulVec_mulVec, ← pow_succ']

private lemma dt_linear_semicontracting_of_inducedSeminorm_lt_one {n : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n))
    {m : ℕ} (hm : 1 ≤ m)
    (hρ : inducedSeminorm (distSeminorm p (Submodule.span ℝ {onesVec n})) (A ^ m) < 1) :
    let K := Submodule.span ℝ {onesVec n}
    let ρ := inducedSeminorm (distSeminorm p K) (A ^ m)
    IsStronglySemicontractingDT (distSeminorm p K) (fun _ x ↦ A *ᵥ x) Set.univ m ρ ∧
      ∀ x y : ℕ → Fin n → ℝ,
        IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) x →
        IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) y →
        ∀ k : ℕ, distSeminorm p K (x (m * k) - y (m * k)) ≤
          ρ ^ k * distSeminorm p K (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  let s := distSeminorm p K
  let ρ := inducedSeminorm s (A ^ m)
  have hflow_eq : ∀ k : ℕ, dtFlow (fun _ z ↦ A *ᵥ z) k m = fun z ↦ (A ^ m) *ᵥ z :=
    fun k ↦ funext (dtFlow_const_mulVec A k m)
  have hsemi : IsStronglySemicontractingDT s (fun _ x ↦ A *ᵥ x) Set.univ m ρ :=
    isStronglySemicontractingDT_of_hasFDerivAt hm (inducedSeminorm_nonneg s (A ^ m)) hρ
      (fun k x _ ↦ by
        rw [hflow_eq k]
        exact (Matrix.toLin' (A ^ m)).toContinuousLinearMap.hasFDerivAt)
      (fun _ _ _ ↦ le_rfl)
  have hinv := isSubspaceInvariantOn_mulVec_span_onesVec_of_rowStochastic p hA
  exact ⟨hsemi, fun x y hx hy k ↦ dt_invariance_trajectory_bound (fun _ ↦ hinv) hsemi hx hy k⟩

private lemma ct_linear_averaging_of_logSeminorm_neg {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hmu : logSeminorm (distSeminorm p (Submodule.span ℝ {onesVec n}))
      (-adjacencyLaplacian A) < 0) :
    let K := Submodule.span ℝ {onesVec n}
    let L := adjacencyLaplacian A
    let c := -logSeminorm (distSeminorm p K) (-L)
    IsStronglySemicontractingCT (distSeminorm p K) (fun _ x ↦ (-L) *ᵥ x) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) x →
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) y →
        ∀ t : ℝ, 0 ≤ t →
          distSeminorm p K (x t - y t) ≤ Real.exp (-c * t) * distSeminorm p K (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A
  let s := distSeminorm p K
  let c := -logSeminorm s (-L)
  have hc : 0 < c := neg_pos.mpr hmu
  have hsemi : IsStronglySemicontractingCT s (fun _ x ↦ (-L) *ᵥ x) Set.univ c :=
    isStronglySemicontractingCT_of_hasFDerivAt hc
      (fun _ _ x _ ↦ (Matrix.toLin' (-L)).toContinuousLinearMap.hasFDerivAt)
      (fun _ _ ↦ continuousOn_const)
      (fun _ _ _ _ ↦ le_of_eq (neg_neg _).symm)
  have hL1 : L *ᵥ onesVec n = 0 := by
    ext i
    simp [L, adjacencyLaplacian_def, mulVec, dotProduct, Matrix.diagonal_apply]
  have hinv : IsSubspaceInvariantOn (fun x ↦ (-L) *ᵥ x) (seminormKernel s) Set.univ := by
    rw [isSubspaceInvariantOn_iff]
    intro z _ v hv
    rw [seminormKernel_distSeminorm] at hv ⊢
    rw [← mulVec_sub, add_sub_cancel_left]
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [mulVec_smul, neg_mulVec, hL1, neg_zero, smul_zero]
    exact K.zero_mem
  exact ⟨hsemi, fun x y hx hy t ht ↦ ct_invariance_trajectory_bound (fun _ _ ↦ hinv) hsemi hx hy ht⟩

private lemma pow_nonneg_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) : ∀ (m : ℕ) (i j : Fin n), 0 ≤ (A ^ m) i j
  | 0, i, j => by
    rw [pow_zero]
    simp only [Matrix.one_apply]
    split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg_of_nonneg hnn m i t) (hnn t j)

private lemma exists_pow_pos_of_reflTransGen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) {i r : Fin n}
    (hreach : Relation.ReflTransGen (fun u v ↦ 0 < A u v) i r) :
    ∃ k : ℕ, 0 < (A ^ k) i r := by
  induction hreach with
  | refl => exact ⟨0, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos' (fun t _ ↦ mul_nonneg (pow_nonneg_of_nonneg hnn k i t) (hnn t c))
      ⟨b, Finset.mem_univ b, mul_pos hk hbc⟩

private lemma pow_pos_of_ge_of_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) {r : Fin n} (hdiag : 0 < A r r) {i : Fin n} {k : ℕ}
    (hk : 0 < (A ^ k) i r) : ∀ d : ℕ, 0 < (A ^ (k + d)) i r
  | 0 => by simpa using hk
  | d + 1 => by
    rw [← add_assoc, pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos'
      (fun t _ ↦ mul_nonneg (pow_nonneg_of_nonneg hnn (k + d) i t) (hnn t r))
      ⟨r, Finset.mem_univ r, mul_pos (pow_pos_of_ge_of_diag_pos hnn hdiag hk d) hdiag⟩

private lemma dotProduct_sub_mulVec_doublyStochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → ℝ) :
    dotProduct x x - dotProduct (A *ᵥ x) (A *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, A i j * A i k * (x j - x k) ^ 2 := by
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, ∑ k : Fin n, A i j * A i k * (x j - x k) ^ 2 =
        2 * ((∑ j : Fin n, A i j * x j ^ 2) - (A *ᵥ x) i ^ 2) := by
    intro i
    have h1 : ∑ j : Fin n, ∑ k : Fin n, A i j * A i k * x j ^ 2 =
        ∑ j : Fin n, A i j * x j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∀ k : Fin n, A i j * A i k * x j ^ 2 = (A i j * x j ^ 2) * A i k :=
        fun k ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum, sum_row_of_mem_doublyStochastic hA i, mul_one]
    have h2 : ∑ j : Fin n, ∑ k : Fin n, A i j * A i k * x k ^ 2 =
        ∑ k : Fin n, A i k * x k ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : ∀ j : Fin n, A i j * A i k * x k ^ 2 = A i j * (A i k * x k ^ 2) :=
        fun j ↦ by ring
      simp_rw [hterm, ← Finset.sum_mul, sum_row_of_mem_doublyStochastic hA i, one_mul]
    have h3 : ∑ j : Fin n, ∑ k : Fin n, 2 * (A i j * x j) * (A i k * x k) =
        2 * (A *ᵥ x) i ^ 2 := by
      rw [mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsplit : ∑ j : Fin n, ∑ k : Fin n, A i j * A i k * (x j - x k) ^ 2 =
        (∑ j : Fin n, ∑ k : Fin n, A i j * A i k * x j ^ 2) -
          (∑ j : Fin n, ∑ k : Fin n, 2 * (A i j * x j) * (A i k * x k)) +
          (∑ j : Fin n, ∑ k : Fin n, A i j * A i k * x k ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, h1, h2, h3]
    ring
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hcol : ∑ i : Fin n, ∑ j : Fin n, A i j * x j ^ 2 = dotProduct x x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hA, one_mul, dotProduct, sq]
  have hAx : ∑ i : Fin n, (A *ᵥ x) i ^ 2 = dotProduct (A *ᵥ x) (A *ᵥ x) := by
    simp [dotProduct, sq]
  rw [hcol, hAx]
  ring

private lemma dotProduct_adjacencyLaplacian_of_mem_doublyStochastic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → ℝ) :
    dotProduct x (adjacencyLaplacian A *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (x i - x j) ^ 2 := by
  have hL : dotProduct x (adjacencyLaplacian A *ᵥ x) =
      (∑ i : Fin n, x i ^ 2) - ∑ i : Fin n, ∑ j : Fin n, A i j * (x i * x j) := by
    rw [adjacencyLaplacian_def, sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : (A *ᵥ onesVec n) i = 1 := by
        simpa [mulVec, dotProduct] using sum_row_of_mem_doublyStochastic hA i
      rw [hrow, one_mul, sq]
    · simp only [dotProduct, mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : ∑ i : Fin n, ∑ j : Fin n, A i j * (x i - x j) ^ 2 =
      2 * (∑ i : Fin n, x i ^ 2) - 2 * ∑ i : Fin n, ∑ j : Fin n, A i j * (x i * x j) := by
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, A i j * (x i - x j) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, A i j * x i ^ 2) -
          (∑ i : Fin n, ∑ j : Fin n, 2 * (A i j * (x i * x j))) +
          (∑ i : Fin n, ∑ j : Fin n, A i j * x j ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hrow : ∑ i : Fin n, ∑ j : Fin n, A i j * x i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hA i, one_mul]
    have hcol : ∑ i : Fin n, ∑ j : Fin n, A i j * x j ^ 2 = ∑ j : Fin n, x j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hA j, one_mul]
    have hmid : ∑ i : Fin n, ∑ j : Fin n, 2 * (A i j * (x i * x j)) =
        2 * ∑ i : Fin n, ∑ j : Fin n, A i j * (x i * x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit, hrow, hcol, hmid]
    ring
  rw [hL, hR]
  ring

private lemma quad_centeringProj_lmi_of_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : ∀ x ∈ orthComplement (Submodule.span ℝ {onesVec n}),
      c * dotProduct x x ≤ dotProduct x (adjacencyLaplacian A *ᵥ x)) :
    -(2 * (-c)) • centeringProj n ≤
      centeringProj n * adjacencyLaplacian A + (adjacencyLaplacian A)ᵀ * centeringProj n := by
  let K := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A
  let P := centeringProj n
  have hP_symm : Pᵀ = P := by dsimp only [P]; rw [centeringProj_def, orthProjVec_transpose]
  have hPP : P * P = P := by dsimp only [P]; rw [centeringProj_def, orthProjVec_mul_self]
  have hL1 : L *ᵥ onesVec n = 0 := by
    ext i
    simp [L, adjacencyLaplacian_def, mulVec, dotProduct, Matrix.diagonal_apply]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_sub,
      transpose_add, transpose_mul, transpose_mul, transpose_smul, transpose_transpose, hP_symm,
      add_comm (Lᵀ * P)]
  · rw [star_trivial]
    let x := P *ᵥ u
    have hxO : x ∈ orthComplement K := by
      dsimp only [x, P]
      rw [← orthProjMatrix_span_onesVec]
      exact orthProjMatrix_mulVec_mem_orthComplement K u
    have hx_diff : u - x ∈ K := by
      dsimp only [x, P]
      rw [← orthProjMatrix_span_onesVec]
      exact sub_orthProjMatrix_mulVec_mem K u
    have hLu : L *ᵥ u = L *ᵥ x := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx_diff
      have hu : u = x + a • onesVec n := by rw [ha]; abel
      rw [hu, mulVec_add, mulVec_smul, hL1, smul_zero, add_zero]
    have h1 : dotProduct u ((P * L) *ᵥ u) = dotProduct x (L *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_symm, hLu]
    have h2 : dotProduct u ((Lᵀ * P) *ᵥ u) = dotProduct x (L *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose,
        hLu, dotProduct_comm]
    have h3 : dotProduct u ((-(2 * (-c)) • P) *ᵥ u) = 2 * (c * dotProduct x x) := by
      have hux : dotProduct u x = dotProduct x x := by
        calc dotProduct u x = dotProduct u ((P * P) *ᵥ u) := by rw [hPP]
          _ = dotProduct u (P *ᵥ x) := by rw [← mulVec_mulVec]
          _ = dotProduct (Pᵀ *ᵥ u) x := by
              rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = dotProduct x x := by rw [hP_symm]
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hux]
      ring
    rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, h1, h2, h3]
    linarith [hc x hxO]

end Helpers

/-! ### 2. Discrete-time graph conditions (`Lemma \ref{lem:averaging}`) -/

section DiscreteTimeGraphConditions

/-- Lemma  part 1 (`main.tex:2042-2044`): if $A$ is doubly stochastic and
primitive (strongly connected and aperiodic), then $x(k + 1) = A x(k)$ is strongly semicontracting
in $\seminorm{\cdot}{\dist, 1}$. -/
theorem dt_averaging_dist_one_of_primitive {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (hprim : A.IsPrimitive) :
    ∃ m : ℕ, 1 ≤ m ∧
      inducedSeminorm (distSeminorm 1 (Submodule.span ℝ {onesVec n})) (A ^ m) < 1 ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        IsStronglySemicontractingDT (distSeminorm 1 (Submodule.span ℝ {onesVec n}))
          (fun _ x ↦ A *ᵥ x) Set.univ m ρ ∧
        ∀ x y : ℕ → Fin n → ℝ,
          IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) x →
          IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) y →
          ∀ k : ℕ,
            distSeminorm 1 (Submodule.span ℝ {onesVec n}) (x (m * k) - y (m * k)) ≤
              ρ ^ k * distSeminorm 1 (Submodule.span ℝ {onesVec n}) (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  obtain ⟨m, hm_pos, hm_pos_entries⟩ := hprim.exists_pos_pow
  have hm : 1 ≤ m := hm_pos
  have hAm_ds : A ^ m ∈ doublyStochastic ℝ (Fin n) :=
    Submonoid.pow_mem (doublyStochastic ℝ (Fin n)) hA m
  have hAm_row : A ^ m ∈ Matrix.rowStochastic ℝ (Fin n) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hAm_ds).1
  have hind_lt : inducedSeminorm (distSeminorm 1 K) (A ^ m) < 1 := by
    by_cases hn : n ≤ 1
    · rw [inducedSeminorm_dist_span_onesVec_eq_zero_of_le_one hn 1 (A ^ m)]
      exact zero_lt_one
    · have hn2 : 2 ≤ n := by omega
      have : NeZero n := ⟨by omega⟩
      have hex_perm : ∀ j : Fin n, ∃ p : Equiv.Perm (Fin n),
          Antitone (fun i : Fin n ↦ (A ^ m) (p i) j) :=
        fun j ↦ exists_antitone_perm (fun i ↦ (A ^ m) i j)
      choose σ hσ using hex_perm
      rw [(inducedSeminorm_dist_one_rowStochastic hAm_row hσ).2, Finset.sup'_lt_iff]
      intro j _
      let Aset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < n / 2)
      let Bset : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.1)
      have hA_le : ∑ i ∈ Aset, (A ^ m) (σ j i) j ≤ 1 := by
        calc ∑ i ∈ Aset, (A ^ m) (σ j i) j
            ≤ ∑ i : Fin n, (A ^ m) (σ j i) j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Aset)
                fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hAm_ds
          _ = ∑ i : Fin n, (A ^ m) i j := Equiv.sum_comp (σ j) (fun i ↦ (A ^ m) i j)
          _ = 1 := sum_col_of_mem_doublyStochastic hAm_ds j
      let last : Fin n := ⟨n - 1, by omega⟩
      have hlast_mem : last ∈ Bset := by
        simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, last]
        omega
      have hB_pos : 0 < ∑ i ∈ Bset, (A ^ m) (σ j i) j :=
        Finset.sum_pos' (fun _ _ ↦ nonneg_of_mem_doublyStochastic hAm_ds)
          ⟨last, hlast_mem, hm_pos_entries (σ j last) j⟩
      linarith
  have hA_row : A ∈ Matrix.rowStochastic ℝ (Fin n) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  obtain ⟨hsemi, htraj⟩ := dt_linear_semicontracting_of_inducedSeminorm_lt_one 1 hA_row hm hind_lt
  exact ⟨m, hm, hind_lt, inducedSeminorm (distSeminorm 1 K) (A ^ m),
    inducedSeminorm_nonneg _ _, hind_lt, hsemi, htraj⟩

/-- Lemma  part 2 (`main.tex:2045-2047`): if $A$ is doubly stochastic with
positive diagonal entries and weakly connected graph $\mathcal{G}(A)$, then $x(k + 1) = A x(k)$
is strongly one-step semicontracting in $\seminorm{\cdot}{\dist, 2}$. -/
theorem dt_averaging_dist_two_of_weaklyConnected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (hdiag : ∀ i : Fin n, 0 < A i i)
    (hconn : ∀ i j : Fin n, Relation.ReflTransGen (fun u v ↦ 0 < A u v ∨ 0 < A v u) i j) :
    let K := Submodule.span ℝ {onesVec n}
    let ρ := inducedSeminorm (distSeminorm 2 K) A
    ρ < 1 ∧
      IsStronglyOneStepSemicontractingDT (distSeminorm 2 K) (fun _ x ↦ A *ᵥ x) Set.univ ρ ∧
      IsStronglySemicontractingDT (distSeminorm 2 K) (fun _ x ↦ A *ᵥ x) Set.univ 1 ρ ∧
      ∀ x y : ℕ → Fin n → ℝ,
        IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) x →
        IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) y →
        ∀ k : ℕ, distSeminorm 2 K (x k - y k) ≤ ρ ^ k * distSeminorm 2 K (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  let s := distSeminorm 2 K
  let ρ := inducedSeminorm s A
  have hρ_lt : ρ < 1 := by
    by_cases hn : n ≤ 1
    · rw [show ρ = 0 from inducedSeminorm_dist_span_onesVec_eq_zero_of_le_one hn 2 A]
      exact zero_lt_one
    · have hn0 : 0 < n := by omega
      obtain ⟨x, hxO', hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm s A
      have hxO : x ∈ orthComplement K := by rwa [seminormKernel_distSeminorm] at hxO'
      have hx_norm : ‖WithLp.toLp 2 x‖ = s x := by
        rw [show s x = projSeminorm 2 K x from (distSeminorm_two_consensus_eq hn0 x).1,
          projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hxO]
      have hAx_le_norm : s (A *ᵥ x) ≤ ‖WithLp.toLp 2 (A *ᵥ x)‖ :=
        (distSeminorm_le_min_norm_projSeminorm 2 K (A *ᵥ x)).trans (min_le_left _ _)
      have hAx_norm_le : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_toLp_two_sq, norm_toLp_two_sq]
        have hdiff := dotProduct_sub_mulVec_doublyStochastic hA x
        have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            A i j * A i k * (x j - x k) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hA)
              (nonneg_of_mem_doublyStochastic hA)) (sq_nonneg _))
        linarith
      have hρ_le_one : ρ ≤ 1 := by
        calc ρ = s (A *ᵥ x) := hmax
          _ ≤ ‖WithLp.toLp 2 (A *ᵥ x)‖ := hAx_le_norm
          _ ≤ ‖WithLp.toLp 2 x‖ := hAx_norm_le
          _ = s x := hx_norm
          _ ≤ 1 := hxs
      by_contra! hge
      have hρ1 : ρ = 1 := le_antisymm hρ_le_one hge
      have hnorm_x1 : ‖WithLp.toLp 2 x‖ = 1 := by linarith
      have hnorm_Ax1 : ‖WithLp.toLp 2 (A *ᵥ x)‖ = 1 := by linarith
      have hsum_zero : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          A i j * A i k * (x j - x k) ^ 2 = 0 := by
        have hdiff := dotProduct_sub_mulVec_doublyStochastic hA x
        rw [← norm_toLp_two_sq, ← norm_toLp_two_sq, hnorm_x1, hnorm_Ax1, one_pow, sub_self] at hdiff
        linarith
      have hterm_zero : ∀ i j k : Fin n, A i j * A i k * (x j - x k) ^ 2 = 0 := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            ∑ j : Fin n, ∑ k : Fin n, A i j * A i k * (x j - x k) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hA)
              (nonneg_of_mem_doublyStochastic hA)) (sq_nonneg _)).mp hsum_zero
        intro i j k
        have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            ∑ k : Fin n, A i j * A i k * (x j - x k) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
            mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hA)
              (nonneg_of_mem_doublyStochastic hA)) (sq_nonneg _)).mp (h1 i (Finset.mem_univ i))
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic hA)
            (nonneg_of_mem_doublyStochastic hA)) (sq_nonneg _)).mp
            (h2 j (Finset.mem_univ j)) k (Finset.mem_univ k)
      have hconst : ∀ u v : Fin n, x u = x v := by
        intro u v
        induction hconn u v with
        | refl => rfl
        | @tail b c _ hbc ih =>
          rw [ih]
          rcases hbc with hpos | hpos
          · have h0 := hterm_zero b b c
            have hprod : 0 < A b b * A b c := mul_pos (hdiag b) hpos
            have hsq : (x b - x c) ^ 2 = 0 :=
              (mul_eq_zero.mp h0).resolve_left hprod.ne'
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
          · have h0 := hterm_zero c c b
            have hprod : 0 < A c c * A c b := mul_pos (hdiag c) hpos
            have hsq : (x c - x b) ^ 2 = 0 :=
              (mul_eq_zero.mp h0).resolve_left hprod.ne'
            exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
      have hxK : x ∈ K := by
        rw [Submodule.mem_span_singleton]
        exact ⟨x ⟨0, hn0⟩, funext fun i ↦ by simpa using (hconst i ⟨0, hn0⟩).symm⟩
      have hx0 : x = 0 := eq_zero_of_mem_inter_orthComplement hxK hxO
      rw [hx0, WithLp.toLp_zero, norm_zero] at hnorm_x1
      norm_num at hnorm_x1
  have hA_row : A ∈ Matrix.rowStochastic ℝ (Fin n) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA).1
  obtain ⟨hsemi, htraj⟩ := dt_linear_semicontracting_of_inducedSeminorm_lt_one 2 hA_row le_rfl
    (by simpa [pow_one] using hρ_lt)
  have hsemi1 : IsStronglySemicontractingDT s (fun _ x ↦ A *ᵥ x) Set.univ 1 ρ := by
    simpa [pow_one, ρ, s, K] using hsemi
  have hsemi_one : IsStronglyOneStepSemicontractingDT s (fun _ x ↦ A *ᵥ x) Set.univ ρ := by
    rw [isStronglyOneStepSemicontractingDT_iff]
    have h1 := (isStronglySemicontractingDT_iff s (fun _ x ↦ A *ᵥ x) Set.univ 1 ρ).mp hsemi1
    refine ⟨h1.2.1, h1.2.2.1, fun k x hx ↦ ?_, fun k x hx ↦ ?_⟩
    · simpa [dtFlow_one] using h1.2.2.2.1 k x hx
    · have hf : dtFlow (fun _ x ↦ A *ᵥ x) k 1 = fun x ↦ A *ᵥ x := funext (dtFlow_one _ k)
      simpa [hf] using h1.2.2.2.2 k x hx
  exact ⟨hρ_lt, hsemi_one, hsemi1, fun x y hx hy k ↦ by
    simpa [one_mul, pow_one, ρ, s, K] using htraj x y hx hy k⟩

/-- Lemma  part 3 (`main.tex:2048-2050`): if $A$ is row stochastic with
positive diagonal entries and a globally reachable node, then $x(k + 1) = A x(k)$ is strongly
semicontracting in $\seminorm{\cdot}{\dist, \infty}$. -/
theorem dt_averaging_dist_top_of_globallyReachable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) (hdiag : ∀ i : Fin n, 0 < A i i)
    (hreach : ∃ r : Fin n, ∀ i : Fin n, Relation.ReflTransGen (fun u v ↦ 0 < A u v) i r) :
    ∃ m : ℕ, 1 ≤ m ∧
      inducedSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec n})) (A ^ m) < 1 ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
        IsStronglySemicontractingDT (distSeminorm ∞ (Submodule.span ℝ {onesVec n}))
          (fun _ x ↦ A *ᵥ x) Set.univ m ρ ∧
        ∀ x y : ℕ → Fin n → ℝ,
          IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) x →
          IsDTSystemTrajectory (fun _ z ↦ A *ᵥ z) y →
          ∀ k : ℕ,
            distSeminorm ∞ (Submodule.span ℝ {onesVec n}) (x (m * k) - y (m * k)) ≤
              ρ ^ k * distSeminorm ∞ (Submodule.span ℝ {onesVec n}) (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  obtain ⟨r, hr⟩ := hreach
  have hnn : ∀ i j : Fin n, 0 ≤ A i j := fun i j ↦ Matrix.nonneg_of_mem_rowStochastic hA
  have hk_ex : ∀ i : Fin n, ∃ k : ℕ, 0 < (A ^ k) i r :=
    fun i ↦ exists_pow_pos_of_reflTransGen hnn (hr i)
  choose k_fun hk_pos using hk_ex
  let m : ℕ := max 1 (Finset.univ.sup' ⟨r, Finset.mem_univ r⟩ k_fun)
  have hm : 1 ≤ m := le_max_left 1 _
  have hcol_pos : ∀ i : Fin n, 0 < (A ^ m) i r := fun i ↦ by
    have hle : k_fun i ≤ m := (Finset.le_sup' k_fun (Finset.mem_univ i)).trans (le_max_right 1 _)
    rw [← Nat.add_sub_of_le hle]
    exact pow_pos_of_ge_of_diag_pos hnn (hdiag r) (hk_pos i) (m - k_fun i)
  have hAm : A ^ m ∈ Matrix.rowStochastic ℝ (Fin n) :=
    Submonoid.pow_mem (Matrix.rowStochastic ℝ (Fin n)) hA m
  have hind_lt : inducedSeminorm (distSeminorm ∞ K) (A ^ m) < 1 := by
    by_cases hn : n ≤ 1
    · rw [inducedSeminorm_dist_span_onesVec_eq_zero_of_le_one hn ∞ (A ^ m)]
      exact zero_lt_one
    · have hn2 : 2 ≤ n := by omega
      have hscram : ∀ i j : Fin n, ∃ k : Fin n, 0 < (A ^ m) i k ∧ 0 < (A ^ m) j k :=
        fun i j ↦ ⟨r, hcol_pos i, hcol_pos j⟩
      have hinf := (Matrix.consensusInfSeminorm_lt_one_iff_isScrambling hAm).mpr hscram
      have : Nonempty (Fin n) := ⟨r⟩
      rw [Matrix.consensusInfSeminorm_eq_dobrushinCoeff hAm] at hinf
      rwa [(inducedSeminorm_dist_top_rowStochastic hn2 hAm).2.2]
  obtain ⟨hsemi, htraj⟩ := dt_linear_semicontracting_of_inducedSeminorm_lt_one ∞ hA hm hind_lt
  exact ⟨m, hm, hind_lt, inducedSeminorm (distSeminorm ∞ K) (A ^ m),
    inducedSeminorm_nonneg _ _, hind_lt, hsemi, htraj⟩

end DiscreteTimeGraphConditions

/-! ### 3. Continuous-time graph conditions (`Lemma \ref{lem:averaging_ct}`) -/

section ContinuousTimeGraphConditions

/-- Lemma  part 1 (`main.tex:2088-2090`): if $A$ is doubly stochastic,
loopless, and every node has at least $\lfloor n / 2 \rfloor$ in-neighbors, then
$\dot{x} = -L x$ is strongly infinitesimally semicontracting in $\seminorm{\cdot}{\dist, 1}$. -/
theorem ct_averaging_dist_one_of_inDeg {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (hA_diag : ∀ i : Fin n, A i i = 0)
    (hin : ∀ j : Fin n, n / 2 ≤ (Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ 0 < A i j)).card) :
    let K := Submodule.span ℝ {onesVec n}
    let L := adjacencyLaplacian A
    let c := -logSeminorm (distSeminorm 1 K) (-L)
    logSeminorm (distSeminorm 1 K) (-L) < 0 ∧
      IsStronglySemicontractingCT (distSeminorm 1 K) (fun _ x ↦ (-L) *ᵥ x) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) x →
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) y →
        ∀ t : ℝ, 0 ≤ t →
          distSeminorm 1 K (x t - y t) ≤ Real.exp (-c * t) * distSeminorm 1 K (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A
  have hnn : ∀ i j : Fin n, 0 ≤ A i j := fun i j ↦ nonneg_of_mem_doublyStochastic hA
  obtain ⟨σ, hσ⟩ := exists_antitone_col_offdiag (by omega : 1 ≤ n) A
  have hlog : logSeminorm (distSeminorm 1 K) (-L) < 0 := by
    rw [logSeminorm_dist_one_neg_laplacian hn A hnn hA_diag σ hσ, neg_lt_zero]
    refine (Finset.lt_inf'_iff _).mpr ?_
    intro j _
    let P : Finset (Fin (n - 1)) := Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 < n / 2 - 1)
    let Q : Finset (Fin (n - 1)) :=
      Finset.univ.filter (fun i : Fin (n - 1) ↦ (n + 1) / 2 - 1 ≤ i.1)
    let S_pos : Finset (Fin (n - 1)) := Finset.univ.filter (fun k : Fin (n - 1) ↦ 0 < A (σ j k).1 j)
    have hP_card : P.card ≤ n / 2 - 1 := by
      have him : P.image Fin.val ⊆ Finset.range (n / 2 - 1) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      calc P.card = (P.image Fin.val).card :=
            (Finset.card_image_of_injective P Fin.val_injective).symm
        _ ≤ (Finset.range (n / 2 - 1)).card := Finset.card_le_card him
        _ = n / 2 - 1 := Finset.card_range _
    have hS_card :
        S_pos.card = (Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ 0 < A i j)).card :=
      Finset.card_bij (fun k _ ↦ (σ j k).1)
        (fun k hk ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (σ j k).2, (Finset.mem_filter.mp hk).2⟩)
        (fun k₁ _ k₂ _ h12 ↦ (σ j).injective (Subtype.ext h12))
        (fun i hi ↦ ⟨(σ j).symm ⟨i, (Finset.mem_filter.mp hi).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.mp hi).2.2⟩,
          by simp⟩)
    have hcard_lt : P.card < S_pos.card := by
      have hdiv : n / 2 - 1 < n / 2 := by omega
      exact lt_of_le_of_lt hP_card (lt_of_lt_of_le hdiv (hS_card ▸ hin j))
    obtain ⟨k₀, hk₀S, hk₀P⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hk₀_pos : 0 < A (σ j k₀).1 j := (Finset.mem_filter.mp hk₀S).2
    have hsum_all : ∑ k : Fin (n - 1), A (σ j k).1 j = 1 := by
      have hbij : ∑ k : Fin (n - 1), A (σ j k).1 j =
          ∑ i ∈ Finset.univ.erase j, A i j :=
        Finset.sum_bij (fun k _ ↦ (σ j k).1)
          (fun k _ ↦ Finset.mem_erase.mpr ⟨(σ j k).2, Finset.mem_univ _⟩)
          (fun k₁ _ k₂ _ h12 ↦ (σ j).injective (Subtype.ext h12))
          (fun i hi ↦ ⟨(σ j).symm ⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ ↦ rfl)
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ A i j) (Finset.mem_univ j)
      rw [hA_diag j, zero_add, sum_col_of_mem_doublyStochastic hA j] at hsplit
      exact hbij.trans hsplit
    have hP_lt : ∑ i ∈ P, A (σ j i).1 j < 1 := by
      have hsub : P ⊆ Finset.univ.erase k₀ :=
        fun i hi ↦ Finset.mem_erase.mpr ⟨fun hik ↦ hk₀P (hik ▸ hi), Finset.mem_univ _⟩
      have hle : ∑ i ∈ P, A (σ j i).1 j ≤ ∑ i ∈ Finset.univ.erase k₀, A (σ j i).1 j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hnn _ _
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin (n - 1) ↦ A (σ j i).1 j)
        (Finset.mem_univ k₀)
      rw [hsum_all] at hsplit
      linarith
    have hrow : (A *ᵥ onesVec n) j = 1 := by
      simpa [mulVec, dotProduct] using sum_row_of_mem_doublyStochastic hA j
    have hQ_nn : 0 ≤ ∑ i ∈ Q, A (σ j i).1 j := Finset.sum_nonneg fun _ _ ↦ hnn _ _
    rw [hrow]
    linarith
  obtain ⟨hsemi, htraj⟩ := ct_linear_averaging_of_logSeminorm_neg 1 A hlog
  exact ⟨hlog, hsemi, htraj⟩

/-- Lemma  part 2 (`main.tex:2091-2092`): if $A$ is doubly stochastic and
$\mathcal{G}(A)$ is weakly connected, then $\dot{x} = -L x$ is strongly infinitesimally
semicontracting in $\seminorm{\cdot}{\dist, 2}$. -/
theorem ct_averaging_dist_two_of_weaklyConnected {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n))
    (hconn : ∀ i j : Fin n, Relation.ReflTransGen (fun u v ↦ 0 < A u v ∨ 0 < A v u) i j) :
    let K := Submodule.span ℝ {onesVec n}
    let L := adjacencyLaplacian A
    let c := -logSeminorm (distSeminorm 2 K) (-L)
    logSeminorm (distSeminorm 2 K) (-L) < 0 ∧
      IsStronglySemicontractingCT (distSeminorm 2 K) (fun _ x ↦ (-L) *ᵥ x) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) x →
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) y →
        ∀ t : ℝ, 0 ≤ t →
          distSeminorm 2 K (x t - y t) ≤ Real.exp (-c * t) * distSeminorm 2 K (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A
  have hn0 : 0 < n := by omega
  let Sph : Set (Fin n → ℝ) := {x : Fin n → ℝ | x ∈ orthComplement K ∧ dotProduct x x = 1}
  have hSph_compact : IsCompact Sph := by
    have hclosed_orth : IsClosed (orthComplement K : Set (Fin n → ℝ)) := by
      have heq : (orthComplement K : Set (Fin n → ℝ)) =
          {x : Fin n → ℝ | ∑ i : Fin n, x i = 0} := by
        ext x
        simp only [SetLike.mem_coe, mem_orthComplement_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
        · simpa [dotProduct] using
            h (onesVec n) (Submodule.subset_span (Set.mem_singleton _))
        · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
          simp [dotProduct, ← Finset.mul_sum, h]
      rw [heq]
      refine isClosed_eq ?_ continuous_const
      fun_prop
    have hclosed_sph : IsClosed {x : Fin n → ℝ | dotProduct x x = 1} := by
      refine isClosed_eq ?_ continuous_const
      change Continuous fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * x i
      fun_prop
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed_orth.inter hclosed_sph, ?_⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq_le : x i * x i ≤ 1 := by
      have h1 : x i * x i ≤ ∑ j : Fin n, x j * x j :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      exact h1.trans_eq hx.2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [sq_nonneg (x i)], by nlinarith [sq_nonneg (x i)]⟩
  have hSph_ne : Sph.Nonempty := by
    let v : Fin n → ℝ := Pi.single ⟨0, hn0⟩ (1 : ℝ) - Pi.single ⟨1, hn⟩ (1 : ℝ)
    have hvO : v ∈ orthComplement K := by
      rw [mem_orthComplement_iff]
      intro w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      simp [v, dotProduct, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hv0 : v ≠ 0 := by
      intro h0
      have h := congrFun h0 ⟨0, hn0⟩
      simp [v, Fin.ext_iff] at h
    have hv_pos : 0 < dotProduct v v := by
      rw [← norm_toLp_two_sq]
      exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hv0 (congrArg WithLp.ofLp h0)) 2
    let r : ℝ := √(dotProduct v v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    refine ⟨r⁻¹ • v, (orthComplement K).smul_mem _ hvO, ?_⟩
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      show dotProduct v v = r ^ 2 from (Real.sq_sqrt hv_pos.le).symm]
    field_simp [hr_pos.ne']
  let Q : (Fin n → ℝ) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (x i - x j) ^ 2
  have hQ_cont : Continuous Q := by
    dsimp only [Q]
    fun_prop
  obtain ⟨x₀, hx₀_sph, hx₀_min⟩ := hSph_compact.exists_isMinOn hSph_ne hQ_cont.continuousOn
  have hQ_pos : 0 < Q x₀ := by
    have hnn : 0 ≤ Q x₀ :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sq_nonneg _))
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n, A i j * (x₀ i - x₀ j) ^ 2 = 0 := by
      dsimp only [Q] at h0; linarith
    have hterm0 : ∀ i j : Fin n, A i j * (x₀ i - x₀ j) ^ 2 = 0 := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ∑ j : Fin n, A i j * (x₀ i - x₀ j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sq_nonneg _)).mp hsum0
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (nonneg_of_mem_doublyStochastic hA) (sq_nonneg _)).mp
          (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hconst : ∀ u v : Fin n, x₀ u = x₀ v := by
      intro u v
      induction hconn u v with
      | refl => rfl
      | @tail b c _ hbc ih =>
        rw [ih]
        rcases hbc with hpos | hpos
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp
            ((mul_eq_zero.mp (hterm0 b c)).resolve_left hpos.ne'))
        · exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
            ((mul_eq_zero.mp (hterm0 c b)).resolve_left hpos.ne'))).symm
    have hx₀K : x₀ ∈ K := by
      rw [Submodule.mem_span_singleton]
      exact ⟨x₀ ⟨0, hn0⟩, funext fun i ↦ by simpa using (hconst i ⟨0, hn0⟩).symm⟩
    have hx₀0 : x₀ = 0 := eq_zero_of_mem_inter_orthComplement hx₀K hx₀_sph.1
    have hd := hx₀_sph.2
    rw [hx₀0, dotProduct_zero] at hd
    norm_num at hd
  have hquad_ge : ∀ x ∈ orthComplement K,
      Q x₀ * dotProduct x x ≤ dotProduct x (L *ᵥ x) := by
    intro x hxO
    rw [dotProduct_adjacencyLaplacian_of_mem_doublyStochastic hA x]
    change Q x₀ * dotProduct x x ≤ Q x
    by_cases hx0 : x = 0
    · subst hx0; simp [Q]
    · have hdx_pos : 0 < dotProduct x x := by
        rw [← norm_toLp_two_sq]
        exact pow_pos (norm_pos_iff.mpr fun h0 ↦ hx0 (congrArg WithLp.ofLp h0)) 2
      let r : ℝ := √(dotProduct x x)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hdx_pos
      let y : Fin n → ℝ := r⁻¹ • x
      have hy_sph : y ∈ Sph := by
        refine ⟨(orthComplement K).smul_mem _ hxO, ?_⟩
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          show dotProduct x x = r ^ 2 from (Real.sq_sqrt hdx_pos.le).symm]
        field_simp [hr_pos.ne']
      have hmin : Q x₀ ≤ Q y := hx₀_min hy_sph
      have hQy : Q y = r⁻¹ ^ 2 * Q x := by
        dsimp only [Q, y]
        simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow,
          show ∀ i j : Fin n, A i j * ((r⁻¹) ^ 2 * (x i - x j) ^ 2) =
            (r⁻¹) ^ 2 * (A i j * (x i - x j) ^ 2) from fun _ _ ↦ by ring,
          ← Finset.mul_sum]
        ring
      rw [hQy] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg r)
      have hr2 : r ^ 2 = dotProduct x x := Real.sq_sqrt hdx_pos.le
      calc Q x₀ * dotProduct x x = r ^ 2 * Q x₀ := by rw [hr2, mul_comm]
        _ ≤ r ^ 2 * (r⁻¹ ^ 2 * Q x) := hmul
        _ = Q x := by field_simp [hr_pos.ne']
  have hlmi := quad_centeringProj_lmi_of_bound A (Q x₀) hquad_ge
  have hlog_le : logSeminorm (distSeminorm 2 K) (-L) ≤ -Q x₀ :=
    (logSeminorm_dist_two_neg_laplacian_eq_isLeast hn A).2 hlmi
  have hlog : logSeminorm (distSeminorm 2 K) (-L) < 0 := hlog_le.trans_lt (neg_lt_zero.mpr hQ_pos)
  obtain ⟨hsemi, htraj⟩ := ct_linear_averaging_of_logSeminorm_neg 2 A hlog
  exact ⟨hlog, hsemi, htraj⟩

/-- Lemma  part 3 (`main.tex:2093-2095`): if $A$ is nonnegative and
loopless and every pair of distinct nodes is weakly adjacent or has a common out-neighbor, then
$\dot{x} = -L x$ is strongly infinitesimally semicontracting in $\seminorm{\cdot}{\dist,
  \infty}$. -/
theorem ct_averaging_dist_top_of_commonOutNeighbor {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    (hA_diag : ∀ i : Fin n, A i i = 0)
    (hcommon : ∀ i j : Fin n, i ≠ j →
      0 < A i j ∨ 0 < A j i ∨ ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ 0 < A i k ∧ 0 < A j k) :
    let K := Submodule.span ℝ {onesVec n}
    let L := adjacencyLaplacian A
    let c := -logSeminorm (distSeminorm ∞ K) (-L)
    logSeminorm (distSeminorm ∞ K) (-L) < 0 ∧
      IsStronglySemicontractingCT (distSeminorm ∞ K) (fun _ x ↦ (-L) *ᵥ x) Set.univ c ∧
      ∀ x y : ℝ → Fin n → ℝ,
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) x →
        IsCTSystemTrajectory (fun _ z ↦ (-L) *ᵥ z) y →
        ∀ t : ℝ, 0 ≤ t →
          distSeminorm ∞ K (x t - y t) ≤ Real.exp (-c * t) * distSeminorm ∞ K (x 0 - y 0) := by
  let K := Submodule.span ℝ {onesVec n}
  let L := adjacencyLaplacian A
  have hlog : logSeminorm (distSeminorm ∞ K) (-L) < 0 := by
    rw [logSeminorm_dist_top_neg_laplacian hn A hA_nonneg hA_diag, neg_lt_zero]
    refine (Finset.lt_inf'_iff _).mpr ?_
    rintro ⟨⟨i, j⟩, hij⟩ _
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), min (A i k) (A j k) :=
      Finset.sum_nonneg fun k _ ↦ le_min (hA_nonneg i k) (hA_nonneg j k)
    rcases hcommon i j hij with h1 | h2 | ⟨k, hki, hkj, hik, hjk⟩
    · linarith [hA_nonneg j i]
    · linarith [hA_nonneg i j]
    · have hk_mem : k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkj⟩
      have hk_pos : 0 < ∑ k' ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
          min (A i k') (A j k') :=
        Finset.sum_pos' (fun k' _ ↦ le_min (hA_nonneg i k') (hA_nonneg j k'))
          ⟨k, hk_mem, lt_min hik hjk⟩
      linarith [hA_nonneg i j, hA_nonneg j i]
  obtain ⟨hsemi, htraj⟩ := ct_linear_averaging_of_logSeminorm_neg ∞ A hlog
  exact ⟨hlog, hsemi, htraj⟩

end ContinuousTimeGraphConditions

/-! ### 4. Joint standing-hypothesis non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete $3 \times 3$ non-symmetric doubly stochastic primitive matrix with positive diagonal
satisfying all three hypotheses of `Lemma \ref{lem:averaging}` simultaneously. -/
theorem exists_dt_averaging_witness :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      2 ≤ n ∧ A ∈ doublyStochastic ℝ (Fin n) ∧ A ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      A ≠ Aᵀ ∧ A.IsPrimitive ∧ (∀ i : Fin n, 0 < A i i) ∧
      (∀ i j : Fin n, Relation.ReflTransGen (fun u v ↦ 0 < A u v ∨ 0 < A v u) i j) ∧
      (∃ r : Fin n, ∀ i : Fin n, Relation.ReflTransGen (fun u v ↦ 0 < A u v) i r) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![(1 / 2 : ℝ), 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2]]
  have hA_ds : A ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A]
    · fin_cases i <;> simp [Fin.sum_univ_three, A] <;> norm_num
    · fin_cases j <;> simp [Fin.sum_univ_three, A] <;> norm_num
  have hA_row : A ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hA_ds).1
  have hne : A ≠ Aᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    dsimp [Matrix.transpose] at h01
    simp [A] at h01
  have hprim : A.IsPrimitive := by
    refine ⟨fun i j ↦ nonneg_of_mem_doublyStochastic hA_ds, 2, by norm_num, fun i j ↦ ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : ∀ i : Fin 3, 0 < A i i := fun i ↦ by fin_cases i <;> simp [A]
  have h01 : 0 < A 0 1 := by simp [A]
  have h12 : 0 < A 1 2 := by simp [A]
  have h20 : 0 < A 2 0 := by simp [A]
  have hreach : ∃ r : Fin 3, ∀ i : Fin 3, Relation.ReflTransGen (fun u v ↦ 0 < A u v) i r := by
    refine ⟨0, fun i ↦ ?_⟩
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single h12) h20
    · exact Relation.ReflTransGen.single h20
  have hconn : ∀ i j : Fin 3,
      Relation.ReflTransGen (fun u v ↦ 0 < A u v ∨ 0 < A v u) i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl h01)
    · exact Relation.ReflTransGen.single (Or.inr h20)
    · exact Relation.ReflTransGen.single (Or.inr h01)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl h12)
    · exact Relation.ReflTransGen.single (Or.inl h20)
    · exact Relation.ReflTransGen.single (Or.inr h12)
    · exact Relation.ReflTransGen.refl
  exact ⟨3, A, by decide, hA_ds, hA_row, hne, hprim, hdiag, hconn, hreach⟩

/-- Concrete $3 \times 3$ zero-diagonal non-symmetric doubly stochastic matrix (the directed
$3$-cycle) satisfying all three hypotheses of `Lemma \ref{lem:averaging_ct}` simultaneously. -/
theorem exists_ct_averaging_witness :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      2 ≤ n ∧ (∀ i j : Fin n, 0 ≤ A i j) ∧ (∀ i : Fin n, A i i = 0) ∧
      A ∈ doublyStochastic ℝ (Fin n) ∧ A ≠ Aᵀ ∧
      (∀ j : Fin n, n / 2 ≤ (Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ 0 < A i j)).card) ∧
      (∀ i j : Fin n, Relation.ReflTransGen (fun u v ↦ 0 < A u v ∨ 0 < A v u) i j) ∧
      (∀ i j : Fin n, i ≠ j →
        0 < A i j ∨ 0 < A j i ∨ ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ 0 < A i k ∧ 0 < A j k) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  have hA_ds : A ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A]
    · fin_cases i <;> simp [Fin.sum_univ_three, A]
    · fin_cases j <;> simp [Fin.sum_univ_three, A]
  have hA_diag : ∀ i : Fin 3, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hne : A ≠ Aᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    dsimp [Matrix.transpose] at h01
    simp [A] at h01
  have h01 : 0 < A 0 1 := by simp [A]
  have h12 : 0 < A 1 2 := by simp [A]
  have h20 : 0 < A 2 0 := by simp [A]
  have hin : ∀ j : Fin 3,
      3 / 2 ≤ (Finset.univ.filter (fun i : Fin 3 ↦ i ≠ j ∧ 0 < A i j)).card := by
    intro j
    fin_cases j
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h20⟩⟩
    · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h01⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h12⟩⟩
  have hconn : ∀ i j : Fin 3,
      Relation.ReflTransGen (fun u v ↦ 0 < A u v ∨ 0 < A v u) i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl h01)
    · exact Relation.ReflTransGen.single (Or.inr h20)
    · exact Relation.ReflTransGen.single (Or.inr h01)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl h12)
    · exact Relation.ReflTransGen.single (Or.inl h20)
    · exact Relation.ReflTransGen.single (Or.inr h12)
    · exact Relation.ReflTransGen.refl
  have hcommon : ∀ i j : Fin 3, i ≠ j →
      0 < A i j ∨ 0 < A j i ∨ ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ 0 < A i k ∧ 0 < A j k := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact Or.inl h01
    · exact Or.inr (Or.inl h20)
    · exact Or.inr (Or.inl h01)
    · exact False.elim (hij rfl)
    · exact Or.inl h12
    · exact Or.inl h20
    · exact Or.inr (Or.inl h12)
    · exact False.elim (hij rfl)
  exact ⟨3, A, by decide, fun i j ↦ nonneg_of_mem_doublyStochastic hA_ds, hA_diag, hA_ds, hne,
    hin, hconn, hcommon⟩

end NonVacuityWitnesses

end Papers.arxiv_2201_03103
