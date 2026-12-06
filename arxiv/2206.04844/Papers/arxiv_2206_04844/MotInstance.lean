module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Vec
/-!
# Multi-Marginal Optimal Transport MPGCC Instance and Reference Solution

Formalization under standard Lean axioms of the multi-marginal optimal transport mathematical
program with generalized complementarity constraints (MPGCC), its Kronecker vectorized `(P)`
reformulation, the $2K^2 \times 2K^2$ block-matrix dimension mismatch (`writtenMotPairMatrix`),
non-LPCC and strict-complementarity properties, and the explicit feasible solution
$Z^* = (X_1^*, X_2^*, X_3^*)$ from Section 2 of Yukuan Hu and Xin Liu, *The Exactness of the
$\ell_1$ Penalty
Function for a Class of Mathematical Programs with Generalized Complementarity Constraints*
(`arXiv:2206.04844`, `L1EP-submit.tex`).
-/

public section

open Set Filter Topology
open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2206_04844

/-! ### Cyclic shift matrices and matrix trace helpers -/

/-- Expand a universal quantification over `Fin 3` into three conjuncts. -/
theorem forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma sumElim_eq_iff {α β γ : Type*} {f g : α → γ} {f' g' : β → γ} :
    Sum.elim f f' = Sum.elim g g' ↔ f = g ∧ f' = g' :=
  ⟨fun h ↦ ⟨funext fun a ↦ congrFun h (Sum.inl a), funext fun b ↦ congrFun h (Sum.inr b)⟩,
    fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

/-- Distinct cyclic shifts `s₁ ≠ s₂` below `K` yield distinct residue classes `(i + s) % K`. -/
theorem motShift_mod_ne {K s₁ s₂ : ℕ} (hs₁ : s₁ < K) (hs₂ : s₂ < K) (hne : s₁ ≠ s₂)
    (i : Fin K) : (i.1 + s₁) % K ≠ (i.1 + s₂) % K := by
  intro h; have hi := i.isLt
  have hm : ∀ s < K, (i.1 + s) % K = if i.1 + s < K then i.1 + s else i.1 + s - K := fun s hs ↦ by
    split_ifs with ha
    · exact Nat.mod_eq_of_lt ha
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm s₁ hs₁, hm s₂ hs₂] at h; split_ifs at h <;> omega

/-- Signed-difference characterization of cyclic shift indices `j = (i + s) % K`. -/
theorem motShiftIndex_iff {K s : ℕ} (hs_lt : s < K) (i j : Fin K) :
    ((i.1 : ℤ) - (j.1 : ℤ) = ((K - s : ℕ) : ℤ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (s : ℕ)) ↔
      j.1 = (i.1 + s) % K := by
  have hi := i.isLt; have hj := j.isLt
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (h | h)
    · rw [show i.1 + s = j.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hij : j.1 = i.1 + s := by omega
      rw [← hij, Nat.mod_eq_of_lt hj]
  · by_cases hsum : i.1 + s < K
    · right; rw [Nat.mod_eq_of_lt hsum] at h; omega
    · left; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Cyclic shift permutation matrix $S_{K, s} \in \mathbb{R}^{K \times K}$ with $(S_{K, s})_{ij} =
1$ iff $j \equiv i + s \pmod K$. -/
@[expose, nolint defsWithUnderscore]
def motShiftMat (K s : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if j.1 = (i.1 + s) % K then 1 else 0
lemma motShiftMat_def (K s : ℕ) :
    motShiftMat K s = Matrix.of fun i j ↦ if j.1 = (i.1 + s) % K then 1 else 0 := rfl
@[simp, grind =] lemma motShiftMat_apply (K s : ℕ) (i j : Fin K) :
    motShiftMat K s i j = if j.1 = (i.1 + s) % K then 1 else 0 := rfl
lemma motShiftMat_nonneg (K s : ℕ) (i j : Fin K) : 0 ≤ motShiftMat K s i j := by
  rw [motShiftMat_apply]; split_ifs <;> norm_num

/-- Decompose a two-shift matrix into `(1 - ε) • motShiftMat K s₁ + ε • motShiftMat K s₂`. -/
theorem of_ite_shift_eq_shiftComb {K s₁ s₂ : ℕ} (h1 : s₁ < K) (h2 : s₂ < K)
    (hne : s₁ ≠ s₂) (ε : ℝ) (P Q : Fin K → Fin K → Prop) [DecidableRel P] [DecidableRel Q]
    (hP : ∀ i j, P i j ↔ j.1 = (i.1 + s₁) % K) (hQ : ∀ i j, Q i j ↔ j.1 = (i.1 + s₂) % K) :
    Matrix.of (fun i j ↦ if P i j then 1 - ε else if Q i j then ε else 0) =
      (1 - ε) • motShiftMat K s₁ + ε • motShiftMat K s₂ := by
  ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, motShiftMat_apply,
    smul_eq_mul, hP i j, hQ i j]; have hne' := motShift_mod_ne h1 h2 hne i
  by_cases ha : j.1 = (i.1 + s₁) % K
  · simp [ha, hne']
  · by_cases hb : j.1 = (i.1 + s₂) % K
    · simp [hb, hne'.symm]
    · simp [ha, hb]

private lemma sum_ite_shift_mul {K : ℕ} (hK : 0 < K) (s : ℕ) (i : Fin K) (f : Fin K → ℝ) :
    (∑ j : Fin K, (if j.1 = (i.1 + s) % K then (1 : ℝ) else 0) * f j) =
      f ⟨(i.1 + s) % K, Nat.mod_lt _ hK⟩ := by
  let j₀ : Fin K := ⟨(i.1 + s) % K, Nat.mod_lt _ hK⟩
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj; simp [show j.1 ≠ (i.1 + s) % K from fun h ↦ hj (Fin.ext h)]
  · intro hm; exact absurd (Finset.mem_univ j₀) hm
lemma motShiftMat_mulVec_one {K : ℕ} (hK : 0 < K) (s : ℕ) :
    motShiftMat K s *ᵥ (1 : Fin K → ℝ) = 1 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, motShiftMat_apply]
  simpa using sum_ite_shift_mul hK s i (fun _ ↦ 1)
lemma motShiftMat_transpose_mulVec_one {K : ℕ} (hK : 0 < K) (s : ℕ) :
    (motShiftMat K s)ᵀ *ᵥ (1 : Fin K → ℝ) = 1 := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
    motShiftMat_apply]
  let i₀ : Fin K := ⟨(j.1 + (K - s % K)) % K, Nat.mod_lt _ hK⟩
  have hmod : ∀ a < K, ((a + s) % K + (K - s % K)) % K = a := fun a ha ↦ by
    rw [Nat.add_mod a s K, Nat.mod_add_mod, Nat.mod_eq_of_lt ha,
      show a + s % K + (K - s % K) = a + K by have := Nat.mod_lt s hK; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  rw [Finset.sum_eq_single i₀]
  · have : (i₀.1 + s) % K = j.1 := by
      rw [Nat.add_mod _ s K, Nat.mod_add_mod, Nat.mod_add_mod,
        show j.1 + (K - s % K) + s % K = j.1 + K by have := Nat.mod_lt s hK; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    simp [this]
  · intro i _ hi; simp [show j.1 ≠ (i.1 + s) % K from fun h ↦ hi (Fin.ext (by
      change i.1 = (j.1 + (K - s % K)) % K; rw [h, hmod i.1 i.isLt]))]
  · intro hm; exact absurd (Finset.mem_univ i₀) hm
lemma motShiftMat_trace_eq_zero {K s : ℕ} (hs_pos : 0 < s) (hs_lt : s < K) :
    (motShiftMat K s).trace = 0 := by
  rw [Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := i.isLt
  have hne : i.1 ≠ (i.1 + s) % K := by
    by_cases hsum : i.1 + s < K
    · rw [Nat.mod_eq_of_lt hsum]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  simp [motShiftMat_apply, hne]
/-- Frobenius inner product `(Aᵀ * B).trace` expanded as a double entrywise sum. -/
lemma trace_transpose_mul_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (Aᵀ * B).trace = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm
/-- Frobenius inner product of entrywise nonnegative matrices is nonnegative. -/
lemma trace_transpose_mul_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    0 ≤ (Aᵀ * B).trace := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB i j)
/-- Distinct cyclic shift matrices are Frobenius-orthogonal. -/
lemma trace_shiftMat_transpose_mul_eq_zero {K s₁ s₂ : ℕ}
    (hs₁_lt : s₁ < K) (hs₂_lt : s₂ < K) (hne : s₁ ≠ s₂) :
    ((motShiftMat K s₁)ᵀ * motShiftMat K s₂).trace = 0 := by
  rw [trace_transpose_mul_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [motShiftMat_apply]; split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) (motShift_mod_ne hs₁_lt hs₂_lt hne i)
  all_goals simp
/-- Squared Frobenius norm of `motShiftMat K s` equals `K`. -/
lemma trace_shiftMat_transpose_mul_self (K s : ℕ) :
    ((motShiftMat K s)ᵀ * motShiftMat K s).trace = (K : ℝ) := by
  by_cases hK : K = 0
  · subst hK; simp [Matrix.trace]
  · rw [trace_transpose_mul_eq_sum]
    simp only [motShiftMat_apply, sum_ite_shift_mul (Nat.pos_of_ne_zero hK) s,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ite_true]
private lemma trace_shiftMat_transpose_mul {K : ℕ} (hK : 0 < K) (s : ℕ)
    (A : Matrix (Fin K) (Fin K) ℝ) :
    ((motShiftMat K s)ᵀ * A).trace = ∑ i : Fin K, A i ⟨(i.1 + s) % K, Nat.mod_lt _ hK⟩ := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ sum_ite_shift_mul hK s i (A i)
private lemma shiftMat_mul_apply {K : ℕ} (hK : 0 < K) (s : ℕ)
    (A : Matrix (Fin K) (Fin K) ℝ) (i k : Fin K) :
    (motShiftMat K s * A) i k = A ⟨(i.1 + s) % K, Nat.mod_lt _ hK⟩ k := by
  rw [Matrix.mul_apply]; exact sum_ite_shift_mul hK s i (fun j ↦ A j k)

/-! ### 1. Matrix formulation of the multi-marginal optimal transport MPGCC -/

/-- Discretized Coulomb cost matrix $C \in \mathbb{R}^{K \times K}$ with
$C_{ij} = \frac{1}{|i-j|h}$ for $i \ne j$ ($h = 1/K$) and $C_{ii} = 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def motCostMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else ((|(i.1 : ℤ) - (j.1 : ℤ)| : ℝ) * (1 / (K : ℝ)))⁻¹
lemma motCostMatrix_def (K : ℕ) : motCostMatrix K =
    Matrix.of fun i j ↦ if i = j then 0 else ((|(i.1 : ℤ) - (j.1 : ℤ)| : ℝ) * (1 / (K : ℝ)))⁻¹ :=
      rfl
@[simp, grind =] lemma motCostMatrix_apply (K : ℕ) (i j : Fin K) : motCostMatrix K i j =
    if i = j then 0 else ((|(i.1 : ℤ) - (j.1 : ℤ)| : ℝ) * (1 / (K : ℝ)))⁻¹ := rfl
lemma motCostMatrix_apply_self (K : ℕ) (i : Fin K) : motCostMatrix K i i = 0 := by simp
lemma motCostMatrix_apply_ne {K : ℕ} {i j : Fin K} (hij : i ≠ j) :
    motCostMatrix K i j = (K : ℝ) / |(i.1 : ℤ) - (j.1 : ℤ)| := by
  rw [motCostMatrix_apply]; split_ifs with h
  · exact absurd h hij
  · rw [mul_inv, one_div, inv_inv, div_eq_mul_inv, mul_comm, Int.cast_abs, Int.cast_sub,
      Int.cast_natCast, Int.cast_natCast]
/-- The discretized Coulomb cost matrix is symmetric. -/
theorem motCostMatrix_symm (K : ℕ) : (motCostMatrix K).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, motCostMatrix_apply, motCostMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [abs_sub_comm]
lemma motCostMatrix_nonneg (K : ℕ) (i j : Fin K) : 0 ≤ motCostMatrix K i j := by
  rw [motCostMatrix_apply]; split_ifs <;> positivity
lemma motCostMatrix_pos_of_ne {K : ℕ} {i j : Fin K} (hij : i ≠ j) :
    0 < motCostMatrix K i j := by
  rw [motCostMatrix_apply_ne hij]
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
  have hdiff : (0 : ℝ) < |(i.1 : ℤ) - (j.1 : ℤ)| := by
    have : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun h ↦ hij (Fin.ext (by omega))
    exact_mod_cast abs_pos.mpr (sub_ne_zero.mpr this)
  exact div_pos hK hdiff

/-- Matrix-level nonnegative polyhedral block $\Omega_i^+ \subseteq \mathbb{R}^{K \times K}$
consisting of entrywise nonnegative doubly stochastic matrices with zero trace. -/
@[expose, nolint defsWithUnderscore]
def motMatrixBlockSet (K : ℕ) : Set (Matrix (Fin K) (Fin K) ℝ) :=
  {X | X *ᵥ 1 = 1 ∧ Xᵀ *ᵥ 1 = 1 ∧ X.trace = 0 ∧ ∀ i j, 0 ≤ X i j}
lemma motMatrixBlockSet_def (K : ℕ) : motMatrixBlockSet K =
    {X | X *ᵥ 1 = 1 ∧ Xᵀ *ᵥ 1 = 1 ∧ X.trace = 0 ∧ ∀ i j, 0 ≤ X i j} := rfl
@[simp, grind =] lemma mem_motMatrixBlockSet_iff {K : ℕ} {X : Matrix (Fin K) (Fin K) ℝ} :
    X ∈ motMatrixBlockSet K ↔
      X *ᵥ 1 = 1 ∧ Xᵀ *ᵥ 1 = 1 ∧ X.trace = 0 ∧ ∀ i j, 0 ≤ X i j := Iff.rfl
lemma motShiftMat_mem_blockSet {K s : ℕ} (hs_pos : 0 < s) (hs_lt : s < K) :
    motShiftMat K s ∈ motMatrixBlockSet K :=
  ⟨motShiftMat_mulVec_one (by omega) s, motShiftMat_transpose_mulVec_one (by omega) s,
    motShiftMat_trace_eq_zero hs_pos hs_lt, motShiftMat_nonneg K s⟩

/-- Matrix-level penalty feasible region $\Omega = \prod_{i=1}^3 \Omega_i^+$. -/
@[expose, nolint defsWithUnderscore]
def motMatrixOmega (K : ℕ) : Set (Fin 3 → Matrix (Fin K) (Fin K) ℝ) :=
  {Z | ∀ i : Fin 3, Z i ∈ motMatrixBlockSet K}
lemma motMatrixOmega_def (K : ℕ) :
    motMatrixOmega K = {Z | ∀ i : Fin 3, Z i ∈ motMatrixBlockSet K} := rfl
@[simp, grind =] lemma mem_motMatrixOmega_iff {K : ℕ} {Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ} :
    Z ∈ motMatrixOmega K ↔ ∀ i : Fin 3, Z i ∈ motMatrixBlockSet K := Iff.rfl

/-- The $\ell_1$ complementarity penalty $p(Z) = \sum_{1 \le i < j \le 3} \langle X_i, X_j
\rangle$ on matrix triples $Z = (X_1, X_2, X_3)$. -/
@[expose, nolint defsWithUnderscore]
def motMatrixPenalty {K : ℕ} (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ((Z 0)ᵀ * Z 1).trace + ((Z 0)ᵀ * Z 2).trace + ((Z 1)ᵀ * Z 2).trace
lemma motMatrixPenalty_def {K : ℕ} (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    motMatrixPenalty Z = ((Z 0)ᵀ * Z 1).trace + ((Z 0)ᵀ * Z 2).trace + ((Z 1)ᵀ * Z 2).trace := rfl
@[simp, grind =] lemma motMatrixPenalty_apply {K : ℕ} (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    motMatrixPenalty Z = ((Z 0)ᵀ * Z 1).trace + ((Z 0)ᵀ * Z 2).trace + ((Z 1)ᵀ * Z 2).trace := rfl
lemma motMatrixPenalty_eq_sum_lt {K : ℕ} (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    motMatrixPenalty Z = ∑ i : Fin 3, ∑ j : Fin 3 with i < j, ((Z i)ᵀ * Z j).trace := by
  simp [motMatrixPenalty, Fin.sum_univ_three, Finset.sum_filter, add_assoc]
lemma motMatrixPenalty_nonneg_of_mem_omega {K : ℕ} {Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ}
    (hZ : Z ∈ motMatrixOmega K) : 0 ≤ motMatrixPenalty Z :=
  add_nonneg (add_nonneg (trace_transpose_mul_nonneg (hZ 0).2.2.2 (hZ 1).2.2.2)
    (trace_transpose_mul_nonneg (hZ 0).2.2.2 (hZ 2).2.2.2))
    (trace_transpose_mul_nonneg (hZ 1).2.2.2 (hZ 2).2.2.2)

/-- Matrix-level feasible region $\mathcal{F}$ with pairwise complementarity constraints. -/
@[expose, nolint defsWithUnderscore]
def motMatrixFeasibleSet (K : ℕ) : Set (Fin 3 → Matrix (Fin K) (Fin K) ℝ) :=
  {Z ∈ motMatrixOmega K |
    ((Z 0)ᵀ * Z 1).trace = 0 ∧ ((Z 0)ᵀ * Z 2).trace = 0 ∧ ((Z 1)ᵀ * Z 2).trace = 0}
lemma motMatrixFeasibleSet_def (K : ℕ) : motMatrixFeasibleSet K = {Z ∈ motMatrixOmega K |
    ((Z 0)ᵀ * Z 1).trace = 0 ∧ ((Z 0)ᵀ * Z 2).trace = 0 ∧ ((Z 1)ᵀ * Z 2).trace = 0} := rfl
@[simp, grind =] lemma mem_motMatrixFeasibleSet_iff {K : ℕ}
    {Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ} : Z ∈ motMatrixFeasibleSet K ↔ Z ∈ motMatrixOmega K ∧
    ((Z 0)ᵀ * Z 1).trace = 0 ∧ ((Z 0)ᵀ * Z 2).trace = 0 ∧ ((Z 1)ᵀ * Z 2).trace = 0 := Iff.rfl
/-- Characterization of $\mathcal{F}$ as the zero-penalty subset of $\Omega$. -/
theorem motMatrixFeasibleSet_eq_penalty_zero (K : ℕ) :
    motMatrixFeasibleSet K = {Z ∈ motMatrixOmega K | motMatrixPenalty Z = 0} := by
  ext Z; simp only [mem_ofPred_eq, mem_motMatrixFeasibleSet_iff, motMatrixPenalty_apply]
  refine ⟨fun ⟨hZ, h01, h02, h12⟩ ↦ ⟨hZ, by rw [h01, h02, h12]; ring⟩, fun ⟨hZ, hp⟩ ↦ ?_⟩
  have h01 := trace_transpose_mul_nonneg (hZ 0).2.2.2 (hZ 1).2.2.2
  have h02 := trace_transpose_mul_nonneg (hZ 0).2.2.2 (hZ 2).2.2.2
  have h12 := trace_transpose_mul_nonneg (hZ 1).2.2.2 (hZ 2).2.2.2
  exact ⟨hZ, by linarith, by linarith, by linarith⟩

/-- Multi-affine matrix objective
$f(Z) = \sum_{i=1}^3 \langle X_i, C \rangle + \sum_{1 \le i < j \le 3} \langle X_i, X_j C
\rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def motMatrixObjective (K : ℕ) (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (∑ i : Fin 3, ((Z i)ᵀ * motCostMatrix K).trace) +
    (((Z 0)ᵀ * (Z 1 * motCostMatrix K)).trace + ((Z 0)ᵀ * (Z 2 * motCostMatrix K)).trace +
      ((Z 1)ᵀ * (Z 2 * motCostMatrix K)).trace)
lemma motMatrixObjective_def (K : ℕ) (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    motMatrixObjective K Z = (∑ i : Fin 3, ((Z i)ᵀ * motCostMatrix K).trace) +
      (((Z 0)ᵀ * (Z 1 * motCostMatrix K)).trace + ((Z 0)ᵀ * (Z 2 * motCostMatrix K)).trace +
        ((Z 1)ᵀ * (Z 2 * motCostMatrix K)).trace) := rfl
@[simp, grind =] lemma motMatrixObjective_apply (K : ℕ) (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    motMatrixObjective K Z = (∑ i : Fin 3, ((Z i)ᵀ * motCostMatrix K).trace) +
      (((Z 0)ᵀ * (Z 1 * motCostMatrix K)).trace + ((Z 0)ᵀ * (Z 2 * motCostMatrix K)).trace +
        ((Z 1)ᵀ * (Z 2 * motCostMatrix K)).trace) := rfl

/-! ### 2. Vectorized `(P)` formulation, Kronecker constraints, and compactness -/

/-- Column-stacking linear equivalence between $K \times K$ real matrices and
`EuclideanSpace ℝ (Fin K × Fin K)`. -/
@[expose, nolint defsWithUnderscore]
def motVecEquiv (K : ℕ) : Matrix (Fin K) (Fin K) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin K × Fin K) where
  toFun X := WithLp.toLp 2 X.vec
  invFun w := Matrix.of fun i j ↦ w.ofLp (j, i)
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨j, i⟩; rfl
  map_add' _ _ := by ext ⟨j, i⟩; rfl
  map_smul' _ _ := by ext ⟨j, i⟩; rfl
lemma motVecEquiv_def (K : ℕ) :
    (motVecEquiv K : Matrix (Fin K) (Fin K) ℝ → EuclideanSpace ℝ (Fin K × Fin K)) =
      fun X ↦ WithLp.toLp 2 X.vec := rfl
@[simp, grind =] lemma motVecEquiv_apply (K : ℕ) (X : Matrix (Fin K) (Fin K) ℝ) :
    motVecEquiv K X = WithLp.toLp 2 X.vec := rfl
@[simp, grind =] lemma motVecEquiv_symm_apply (K : ℕ) (w : EuclideanSpace ℝ (Fin K × Fin K))
    (i j : Fin K) : (motVecEquiv K).symm w i j = w.ofLp (j, i) := rfl
lemma inner_motVecEquiv (K : ℕ) (X Y : Matrix (Fin K) (Fin K) ℝ) :
    ⟪motVecEquiv K X, motVecEquiv K Y⟫_ℝ = (Xᵀ * Y).trace := by
  rw [PiLp.inner_apply]; change Y.vec ⬝ᵥ X.vec = (Xᵀ * Y).trace
  rw [dotProduct_comm, Matrix.vec_dotProduct_vec]
lemma norm_sq_motVecEquiv (K : ℕ) (X : Matrix (Fin K) (Fin K) ℝ) :
    ‖motVecEquiv K X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_motVecEquiv]

/-- Column-stacking linear equivalence between matrix triples and
`PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))`. -/
@[expose, nolint defsWithUnderscore]
def motVecTripleEquiv (K : ℕ) :
    (Fin 3 → Matrix (Fin K) (Fin K) ℝ) ≃ₗ[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K)) where
  toFun Z := WithLp.toLp 2 fun i ↦ motVecEquiv K (Z i)
  invFun z i := (motVecEquiv K).symm (z i)
  left_inv _ := by ext i a b; rfl
  right_inv _ := by ext i ⟨b, a⟩; rfl
  map_add' _ _ := by ext i ⟨b, a⟩; rfl
  map_smul' _ _ := by ext i ⟨b, a⟩; rfl
lemma motVecTripleEquiv_def (K : ℕ) :
    (motVecTripleEquiv K : (Fin 3 → Matrix (Fin K) (Fin K) ℝ) →
        PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) =
      fun Z ↦ WithLp.toLp 2 fun i ↦ motVecEquiv K (Z i) := rfl
@[simp, grind =] lemma motVecTripleEquiv_apply (K : ℕ)
    (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) (i : Fin 3) :
    motVecTripleEquiv K Z i = motVecEquiv K (Z i) := rfl
@[simp, grind =] lemma motVecTripleEquiv_symm_apply (K : ℕ)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) (i : Fin 3) :
    (motVecTripleEquiv K).symm z i = (motVecEquiv K).symm (z i) := rfl
lemma inner_motVecTripleEquiv (K : ℕ) (Z W : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    ⟪motVecTripleEquiv K Z, motVecTripleEquiv K W⟫_ℝ = ∑ i : Fin 3, ((Z i)ᵀ * W i).trace := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ inner_motVecEquiv K (Z i) (W i)
lemma norm_sq_motVecTripleEquiv (K : ℕ) (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    ‖motVecTripleEquiv K Z‖ ^ 2 = ∑ i : Fin 3, ((Z i)ᵀ * Z i).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_motVecTripleEquiv]
lemma dist_sq_motVecTripleEquiv (K : ℕ) (Z W : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    dist (motVecTripleEquiv K Z) (motVecTripleEquiv K W) ^ 2 =
      ∑ i : Fin 3, ((Z i - W i)ᵀ * (Z i - W i)).trace := by
  rw [dist_eq_norm, ← map_sub, norm_sq_motVecTripleEquiv]; simp only [Pi.sub_apply]

/-- Linear isometric reindexing from `EuclideanSpace ℝ (Fin K × Fin K)` to
`EuclideanSpace ℝ (Fin (K * K))` via `finProdFinEquiv`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def motVecToFinSqEquiv (K : ℕ) :
    EuclideanSpace ℝ (Fin K × Fin K) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K * K)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
lemma motVecToFinSqEquiv_def (K : ℕ) :
    motVecToFinSqEquiv K = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv := rfl

/-- Linear isometric reindexing from `PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))`
to `PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K)))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def motVecTripleToFinSqEquiv (K : ℕ) :
    PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K)) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin (K * K))) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ motVecToFinSqEquiv K
lemma motVecTripleToFinSqEquiv_def (K : ℕ) : motVecTripleToFinSqEquiv K =
    LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ motVecToFinSqEquiv K := rfl

/-- Kronecker block equality matrix $\begin{bmatrix} \mathbf{1}^\top \otimes I \\ I \otimes
\mathbf{1}^\top \\ \mathrm{vec}(I)^\top \end{bmatrix}$ defining $\Omega_i$. -/
@[expose, nolint defsWithUnderscore]
def motConstraintMatrix (K : ℕ) :
    Matrix ((Fin 1 × Fin K) ⊕ ((Fin K × Fin 1) ⊕ Fin 1)) (Fin K × Fin K) ℝ :=
  Matrix.fromRows (Matrix.replicateRow (Fin 1) (1 : Fin K → ℝ) ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ))
    (Matrix.fromRows ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (1 : Fin K → ℝ))
      (Matrix.replicateRow (Fin 1) (1 : Matrix (Fin K) (Fin K) ℝ).vec))
lemma motConstraintMatrix_def (K : ℕ) : motConstraintMatrix K =
    Matrix.fromRows (Matrix.replicateRow (Fin 1) (1 : Fin K → ℝ) ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ))
      (Matrix.fromRows
        ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (1 : Fin K → ℝ))
        (Matrix.replicateRow (Fin 1) (1 : Matrix (Fin K) (Fin K) ℝ).vec)) := rfl

/-- Right-hand side vector $\begin{bmatrix} \mathbf{1} \\ \mathbf{1} \\ 0 \end{bmatrix}$ for
the linear constraints of $\Omega_i$. -/
@[expose, nolint defsWithUnderscore]
def motConstraintRhs (K : ℕ) : (Fin 1 × Fin K) ⊕ ((Fin K × Fin 1) ⊕ Fin 1) → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
lemma motConstraintRhs_def (K : ℕ) :
    motConstraintRhs K = Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) := rfl

/-- Equivalence between the Kronecker linear system on `X.vec` and the matrix equations
$X \mathbf{1} = \mathbf{1}$, $X^\top \mathbf{1} = \mathbf{1}$, and $\mathrm{Tr}(X) = 0$. -/
theorem motConstraintMatrix_mulVec_vec_iff (K : ℕ) (X : Matrix (Fin K) (Fin K) ℝ) :
    motConstraintMatrix K *ᵥ X.vec = motConstraintRhs K ↔
      X *ᵥ 1 = 1 ∧ Xᵀ *ᵥ 1 = 1 ∧ X.trace = 0 := by
  rw [motConstraintMatrix_def, motConstraintRhs_def, Matrix.fromRows_mulVec,
    Matrix.fromRows_mulVec, sumElim_eq_iff, sumElim_eq_iff]
  have h1 : (Matrix.replicateRow (Fin 1) (1 : Fin K → ℝ) ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ)) *ᵥ
      X.vec = (fun _ ↦ 1) ↔ X *ᵥ 1 = 1 := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_replicateRow]
    exact ⟨fun h ↦ funext fun i ↦ by
        simpa [Matrix.vec, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun h (0, i),
      fun h ↦ funext fun ⟨_, i⟩ ↦ by
        simpa [Matrix.vec, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun h i⟩
  have h2 : ((1 : Matrix (Fin K) (Fin K) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (1 : Fin K → ℝ)) *ᵥ
      X.vec = (fun _ ↦ 1) ↔ Xᵀ *ᵥ 1 = 1 := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
    exact ⟨fun h ↦ funext fun j ↦ by
        simpa [Matrix.vec, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun h (j, 0),
      fun h ↦ funext fun ⟨j, _⟩ ↦ by
        simpa [Matrix.vec, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun h j⟩
  have h3 : Matrix.replicateRow (Fin 1) (1 : Matrix (Fin K) (Fin K) ℝ).vec *ᵥ X.vec =
      (fun _ ↦ 0) ↔ X.trace = 0 := by
    rw [Matrix.replicateRow_mulVec_eq_const, Matrix.vec_dotProduct_vec, Matrix.transpose_one,
      Matrix.one_mul]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  exact and_congr h1 (and_congr h2 h3)

/-- Vectorized affine-polyhedral block $\Omega_i = \{\mathbf{w} \in \mathbb{R}^{K^2} :
\text{motConstraintMatrix } K \cdot \mathbf{w} = \text{motConstraintRhs } K\}$. -/
@[expose, nolint defsWithUnderscore]
def motVecPolyhedron (K : ℕ) : Set (EuclideanSpace ℝ (Fin K × Fin K)) :=
  {w | motConstraintMatrix K *ᵥ w.ofLp = motConstraintRhs K}
lemma motVecPolyhedron_def (K : ℕ) :
    motVecPolyhedron K = {w | motConstraintMatrix K *ᵥ w.ofLp = motConstraintRhs K} := rfl
@[simp, grind =] lemma mem_motVecPolyhedron_iff {K : ℕ} {w : EuclideanSpace ℝ (Fin K × Fin K)} :
    w ∈ motVecPolyhedron K ↔ motConstraintMatrix K *ᵥ w.ofLp = motConstraintRhs K := Iff.rfl

/-- `motVecPolyhedron K` is a convex polyhedron in the sense of `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_motVecPolyhedron (K : ℕ) :
    TauCeti.IsConvexPolyhedron (motVecPolyhedron K) := by
  let rowProj (r : (Fin 1 × Fin K) ⊕ ((Fin K × Fin 1) ⊕ Fin 1)) :
      EuclideanSpace ℝ (Fin K × Fin K) →L[ℝ] ℝ :=
    { toFun := fun w ↦ (motConstraintMatrix K *ᵥ w.ofLp) r
      map_add' := fun u v ↦ by simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum]
      cont := continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 _ j) }
  let g : ((Fin 1 × Fin K) ⊕ ((Fin K × Fin 1) ⊕ Fin 1)) × Bool →
      (EuclideanSpace ℝ (Fin K × Fin K) →ᴬ[ℝ] ℝ) := fun ⟨r, b⟩ ↦
    let s : ℝ := if b then 1 else -1
    { toFun := fun w ↦ s * (rowProj r w - motConstraintRhs K r)
      linear := s • (rowProj r).toLinearMap
      map_vadd' := fun w v ↦ by
        simp only [vadd_eq_add, map_add, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          smul_eq_mul]; ring
      cont := continuous_const.mul ((rowProj r).continuous.sub continuous_const) }
  have hEq : motVecPolyhedron K = {w | ∀ p, g p w ≤ 0} := by
    ext w; simp only [mem_motVecPolyhedron_iff, mem_ofPred_eq, funext_iff, Prod.forall,
      Bool.forall_bool]
    refine forall_congr' fun r ↦ ?_
    change (motConstraintMatrix K *ᵥ w.ofLp) r = motConstraintRhs K r ↔
      (-1 : ℝ) * ((motConstraintMatrix K *ᵥ w.ofLp) r - motConstraintRhs K r) ≤ 0 ∧
        (1 : ℝ) * ((motConstraintMatrix K *ᵥ w.ofLp) r - motConstraintRhs K r) ≤ 0
    exact ⟨fun h ↦ by simp [h], fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Vectorized nonnegative polyhedral block $\Omega_i^+ = \Omega_i \cap \mathbb{R}^{K^2}_+$. -/
@[expose, nolint defsWithUnderscore]
def motVecBlockSet (K : ℕ) : Set (EuclideanSpace ℝ (Fin K × Fin K)) :=
  motVecPolyhedron K ∩ (ProperCone.nonnegOrthant (Fin K × Fin K) : Set _)
lemma motVecBlockSet_def (K : ℕ) : motVecBlockSet K =
    motVecPolyhedron K ∩ (ProperCone.nonnegOrthant (Fin K × Fin K) : Set _) := rfl
@[simp, grind =] lemma mem_motVecBlockSet_iff {K : ℕ} {w : EuclideanSpace ℝ (Fin K × Fin K)} :
    w ∈ motVecBlockSet K ↔
      motConstraintMatrix K *ᵥ w.ofLp = motConstraintRhs K ∧ ∀ ij, 0 ≤ w.ofLp ij := Iff.rfl
lemma mem_motVecBlockSet_motVecEquiv_iff {K : ℕ} {X : Matrix (Fin K) (Fin K) ℝ} :
    motVecEquiv K X ∈ motVecBlockSet K ↔ X ∈ motMatrixBlockSet K := by
  rw [mem_motVecBlockSet_iff, mem_motMatrixBlockSet_iff, motVecEquiv_apply, WithLp.ofLp_toLp,
    motConstraintMatrix_mulVec_vec_iff]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, fun i j ↦ h4 (j, i)⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, fun ⟨j, i⟩ ↦ h4 i j⟩⟩

/-- `motVecBlockSet K` is a convex polyhedron. -/
theorem isConvexPolyhedron_motVecBlockSet (K : ℕ) :
    TauCeti.IsConvexPolyhedron (motVecBlockSet K) := by
  refine (isConvexPolyhedron_motVecPolyhedron K).inter ?_
  let h : Fin K × Fin K → (EuclideanSpace ℝ (Fin K × Fin K) →ᴬ[ℝ] ℝ) := fun ij ↦
    (-(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin K × Fin K ↦ ℝ) ij)).toContinuousAffineMap
  rw [show (ProperCone.nonnegOrthant (Fin K × Fin K) : Set _) = {w | ∀ ij, h ij w ≤ 0} by
    ext w; simp [h]]
  exact TauCeti.isConvexPolyhedron_setOf_forall h

/-- `motVecBlockSet K` is compact in `EuclideanSpace ℝ (Fin K × Fin K)`. -/
theorem isCompact_motVecBlockSet (K : ℕ) : IsCompact (motVecBlockSet K) := by
  refine Metric.isCompact_of_isClosed_isBounded (isConvexPolyhedron_motVecBlockSet K).isClosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin K × Fin K))]
  refine ⟨(K : ℝ), fun w hw ↦ ?_⟩; rw [Metric.mem_closedBall, dist_zero_right]
  let X := (motVecEquiv K).symm w
  have hmat := mem_motVecBlockSet_motVecEquiv_iff.mp ((motVecEquiv K).apply_symm_apply w ▸ hw)
  have hrow : ∀ i, ∑ j : Fin K, X i j = 1 := fun i ↦ by
    simpa [X, Matrix.mulVec, dotProduct] using congrFun hmat.1 i
  have hle_one : ∀ i j, X i j ≤ 1 := fun i j ↦
    (Finset.single_le_sum (fun j' _ ↦ hmat.2.2.2 i j') (Finset.mem_univ j)).trans_eq (hrow i)
  have hsq : ‖w‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
    rw [show w = motVecEquiv K X from ((motVecEquiv K).apply_symm_apply w).symm,
      norm_sq_motVecEquiv, trace_transpose_mul_eq_sum]
    calc ∑ i : Fin K, ∑ j : Fin K, X i j * X i j
        ≤ ∑ i : Fin K, ∑ j : Fin K, X i j * 1 := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_one i j) (hmat.2.2.2 i j)
      _ = (K : ℝ) := by simp [hrow]
      _ ≤ (K : ℝ) ^ 2 := by
        cases K with
        | zero => simp
        | succ n =>
          have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
  nlinarith [norm_nonneg w, Nat.cast_nonneg (α := ℝ) K]

/-- For `K = 1`, `motVecBlockSet 1` is empty because $X \mathbf{1} = \mathbf{1}$ and
$\mathrm{Tr}(X) = 0$ contradict each other. -/
theorem motVecBlockSet_one_eq_empty : motVecBlockSet 1 = ∅ := by
  ext w; simp only [mem_empty_iff_false, iff_false]; intro hw
  have hmat := mem_motVecBlockSet_motVecEquiv_iff.mp ((motVecEquiv 1).apply_symm_apply w ▸ hw)
  have hrow := congrFun hmat.1 0; have htr := hmat.2.2.1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.one_apply, mul_one] at hrow
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] at htr; linarith

/-- For every `K ≥ 2`, `motVecBlockSet K` is a nonempty compact convex polyhedron. -/
theorem isCompactPolyhedron_motVecBlockSet {K : ℕ} (hK : 2 ≤ K) :
    Convex.IsCompactPolyhedron (motVecBlockSet K) :=
  ⟨⟨motVecEquiv K (motShiftMat K 1),
    mem_motVecBlockSet_motVecEquiv_iff.mpr (motShiftMat_mem_blockSet Nat.zero_lt_one (by omega))⟩,
    isCompact_motVecBlockSet K, isConvexPolyhedron_motVecBlockSet K⟩

/-- Vectorized penalty feasible set $\Omega = \prod_{i=1}^3 \Omega_i^+$. -/
@[expose, nolint defsWithUnderscore] def motVecOmega (K : ℕ) :
    Set (PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) :=
  {z | ∀ i : Fin 3, z i ∈ motVecBlockSet K}
lemma motVecOmega_def (K : ℕ) : motVecOmega K = {z | ∀ i : Fin 3, z i ∈ motVecBlockSet K} := rfl
@[simp, grind =] lemma mem_motVecOmega_iff {K : ℕ}
    {z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))} :
    z ∈ motVecOmega K ↔ ∀ i : Fin 3, z i ∈ motVecBlockSet K := Iff.rfl
lemma motVecOmega_eq_image (K : ℕ) : motVecOmega K = motVecTripleEquiv K '' motMatrixOmega K := by
  ext z; exact ⟨fun hz ↦ ⟨(motVecTripleEquiv K).symm z,
    fun i ↦ mem_motVecBlockSet_motVecEquiv_iff.mp (hz i), (motVecTripleEquiv K).apply_symm_apply z⟩,
    fun ⟨_, hZ, h⟩ i ↦ h ▸ mem_motVecBlockSet_motVecEquiv_iff.mpr (hZ i)⟩

/-- Vectorized $\ell_1$ complementarity penalty $p(\mathbf{z}) = \sum_{1 \le i < j \le 3} \langle
\mathbf{x}_i, \mathbf{x}_j \rangle$. -/
@[expose, nolint defsWithUnderscore] noncomputable def motVecPenalty {K : ℕ}
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) : ℝ :=
  ⟪z 0, z 1⟫_ℝ + ⟪z 0, z 2⟫_ℝ + ⟪z 1, z 2⟫_ℝ
lemma motVecPenalty_def {K : ℕ} (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) :
    motVecPenalty z = ⟪z 0, z 1⟫_ℝ + ⟪z 0, z 2⟫_ℝ + ⟪z 1, z 2⟫_ℝ := rfl
@[simp, grind =] lemma motVecPenalty_apply {K : ℕ}
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) :
    motVecPenalty z = ⟪z 0, z 1⟫_ℝ + ⟪z 0, z 2⟫_ℝ + ⟪z 1, z 2⟫_ℝ := rfl
lemma motVecPenalty_vecTripleEquiv (K : ℕ) (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    motVecPenalty (motVecTripleEquiv K Z) = motMatrixPenalty Z := by
  rw [motVecPenalty_apply]; simp only [motVecTripleEquiv_apply, inner_motVecEquiv,
    motMatrixPenalty_apply]

/-- Vectorized feasible set $\mathcal{F} = \{\mathbf{z} \in \Omega : p(\mathbf{z}) = 0\}$. -/
@[expose, nolint defsWithUnderscore] def motVecFeasibleSet (K : ℕ) :
    Set (PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) :=
  {z ∈ motVecOmega K | motVecPenalty z = 0}
lemma motVecFeasibleSet_def (K : ℕ) :
    motVecFeasibleSet K = {z ∈ motVecOmega K | motVecPenalty z = 0} := rfl
@[simp, grind =] lemma mem_motVecFeasibleSet_iff {K : ℕ}
    {z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))} :
    z ∈ motVecFeasibleSet K ↔ z ∈ motVecOmega K ∧ motVecPenalty z = 0 := Iff.rfl
lemma motVecFeasibleSet_eq_image (K : ℕ) :
    motVecFeasibleSet K = motVecTripleEquiv K '' motMatrixFeasibleSet K := by
  ext z; rw [mem_motVecFeasibleSet_iff, motMatrixFeasibleSet_eq_penalty_zero]
  refine ⟨fun ⟨hz, hp⟩ ↦ ⟨(motVecTripleEquiv K).symm z,
    ⟨fun i ↦ mem_motVecBlockSet_motVecEquiv_iff.mp (hz i), ?_⟩,
    (motVecTripleEquiv K).apply_symm_apply z⟩, ?_⟩
  · rw [← motVecPenalty_vecTripleEquiv K ((motVecTripleEquiv K).symm z),
      (motVecTripleEquiv K).apply_symm_apply z]; exact hp
  · rintro ⟨Z, ⟨hZ, hp⟩, rfl⟩
    exact ⟨fun i ↦ mem_motVecBlockSet_motVecEquiv_iff.mpr (hZ i),
      (motVecPenalty_vecTripleEquiv K Z).trans hp⟩

/-- `motVecOmega K` is compact. -/
theorem isCompact_motVecOmega (K : ℕ) : IsCompact (motVecOmega K) := by
  have hpi := isCompact_univ_pi fun _ : Fin 3 ↦ isCompact_motVecBlockSet K
  rw [show motVecOmega K = (WithLp.toLp 2 : (Fin 3 → EuclideanSpace ℝ (Fin K × Fin K)) →
      PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) ''
      Set.pi Set.univ fun _ : Fin 3 ↦ motVecBlockSet K by
    ext z; exact ⟨fun hz ↦ ⟨z.ofLp, fun i _ ↦ hz i, rfl⟩,
      fun ⟨x, hx, hxz⟩ i ↦ hxz ▸ hx i (Set.mem_univ i)⟩]
  exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K)))
/-- `motVecFeasibleSet K` is closed. -/
theorem isClosed_motVecFeasibleSet (K : ℕ) : IsClosed (motVecFeasibleSet K) := by
  have ha : ∀ i : Fin 3, Continuous fun
      z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K)) ↦ z i :=
    fun i ↦ PiLp.continuous_apply 2 _ i
  have hcont : Continuous (motVecPenalty (K := K)) :=
    ((ha 0).inner (ha 1)).add ((ha 0).inner (ha 2)) |>.add ((ha 1).inner (ha 2))
  exact (isCompact_motVecOmega K).isClosed.inter (isClosed_eq hcont continuous_const)
/-- `motVecFeasibleSet K` is compact. -/
theorem isCompact_motVecFeasibleSet (K : ℕ) : IsCompact (motVecFeasibleSet K) :=
  (isCompact_motVecOmega K).of_isClosed_subset (isClosed_motVecFeasibleSet K) fun _ hz ↦ hz.1
/-- The $K^2 \times K^2$ Kronecker coupling matrix $R = C \otimes I$ representing the bilinear
objective terms $\langle \mathbf{x}_i, R \mathbf{x}_j \rangle = \langle X_i, X_j C \rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def motCouplingMatrix (K : ℕ) : Matrix (Fin K × Fin K) (Fin K × Fin K) ℝ :=
  motCostMatrix K ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ)
lemma motCouplingMatrix_def (K : ℕ) :
    motCouplingMatrix K = motCostMatrix K ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ) := rfl
lemma motCouplingMatrix_mulVec_vec (K : ℕ) (X : Matrix (Fin K) (Fin K) ℝ) :
    motCouplingMatrix K *ᵥ X.vec = (X * motCostMatrix K).vec := by
  rw [motCouplingMatrix_def, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
    (motCostMatrix_symm K).eq]
/-- Vectorized objective $f(\mathbf{z}) = \sum_{i=1}^3 \langle \mathrm{vec}(C), \mathbf{x}_i
\rangle + \sum_{1 \le i < j \le 3} \langle \mathbf{x}_i, (C \otimes I)\mathbf{x}_j \rangle$. -/
@[expose, nolint defsWithUnderscore] noncomputable def motVecObjective (K : ℕ)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) : ℝ :=
  (∑ i : Fin 3, ⟪motVecEquiv K (motCostMatrix K), z i⟫_ℝ) +
    (⟪z 0, WithLp.toLp 2 (motCouplingMatrix K *ᵥ (z 1).ofLp)⟫_ℝ +
     ⟪z 0, WithLp.toLp 2 (motCouplingMatrix K *ᵥ (z 2).ofLp)⟫_ℝ +
     ⟪z 1, WithLp.toLp 2 (motCouplingMatrix K *ᵥ (z 2).ofLp)⟫_ℝ)
lemma motVecObjective_def (K : ℕ)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) :
    motVecObjective K z = (∑ i : Fin 3, ⟪motVecEquiv K (motCostMatrix K), z i⟫_ℝ) +
      (⟪z 0, WithLp.toLp 2 (motCouplingMatrix K *ᵥ (z 1).ofLp)⟫_ℝ +
       ⟪z 0, WithLp.toLp 2 (motCouplingMatrix K *ᵥ (z 2).ofLp)⟫_ℝ +
       ⟪z 1, WithLp.toLp 2 (motCouplingMatrix K *ᵥ (z 2).ofLp)⟫_ℝ) := rfl
@[simp] theorem motVecObjective_vecTripleEquiv (K : ℕ) (Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ) :
    motVecObjective K (motVecTripleEquiv K Z) = motMatrixObjective K Z := by
  simp only [motVecObjective, motMatrixObjective, motVecTripleEquiv_apply, motVecEquiv_apply,
    WithLp.ofLp_toLp, motCouplingMatrix_mulVec_vec]
  simp only [← motVecEquiv_apply, inner_motVecEquiv]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The $2K^2 \times 2K^2$ symmetrized block matrix
$\frac{1}{2}\begin{bmatrix} 0 & C \otimes I \\ C \otimes I & 0 \end{bmatrix}$ written in the
`(P)` reformulation of the source. -/
@[expose, nolint defsWithUnderscore] noncomputable def writtenMotPairMatrix (K : ℕ) :
    Matrix ((Fin K × Fin K) ⊕ (Fin K × Fin K)) ((Fin K × Fin K) ⊕ (Fin K × Fin K)) ℝ :=
  (1 / 2 : ℝ) • Matrix.fromBlocks 0 (motCouplingMatrix K) (motCouplingMatrix K) 0
lemma writtenMotPairMatrix_def (K : ℕ) : writtenMotPairMatrix K =
    (1 / 2 : ℝ) • Matrix.fromBlocks 0 (motCouplingMatrix K) (motCouplingMatrix K) 0 := rfl
/-- Dimension mismatch for `writtenMotPairMatrix`: for $K \ge 1$, the $2K^2 \times 2K^2$ matrix
written in the source has strictly larger dimension than $\mathbf{x}_j \in \mathbb{R}^{K^2}$. -/
theorem writtenMotPairMatrix_card_ne {K : ℕ} (hK : 0 < K) :
    Fintype.card ((Fin K × Fin K) ⊕ (Fin K × Fin K)) ≠ Fintype.card (Fin K × Fin K) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hpos : 0 < K * K := Nat.mul_pos hK hK; omega
/-- On stacked pairs $(\mathbf{x}_i, \mathbf{x}_j) \in \mathbb{R}^{2K^2}$, the quadratic form of
`writtenMotPairMatrix K` recovers $\langle X_i, X_j C \rangle$. -/
theorem writtenMotPairMatrix_quadForm (K : ℕ) (X Y : Matrix (Fin K) (Fin K) ℝ) :
    Sum.elim X.vec Y.vec ⬝ᵥ (writtenMotPairMatrix K *ᵥ Sum.elim X.vec Y.vec) =
      (Xᵀ * (Y * motCostMatrix K)).trace := by
  rw [writtenMotPairMatrix_def, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, dotProduct_smul]
  simp only [Matrix.zero_mulVec, zero_add, add_zero, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, motCouplingMatrix_def, smul_eq_mul, sumElim_dotProduct_sumElim,
    (motCostMatrix_symm K).vec_dotProduct_kronecker_mulVec_vec, Matrix.mul_one, Matrix.mul_assoc]
  have hsymm : (Yᵀ * (X * motCostMatrix K)).trace = (Xᵀ * (Y * motCostMatrix K)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (motCostMatrix_symm K).eq, Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [hsymm]; ring

/-- Strict complementarity fails at every feasible point of the matrix MPGCC when $K \ge 1$,
because zero-trace and nonnegativity force all diagonal entries to vanish. -/
theorem not_strict_complementarity_of_mem_matrixFeasibleSet {K : ℕ} (hK : 0 < K)
    {Z : Fin 3 → Matrix (Fin K) (Fin K) ℝ} (hZ : Z ∈ motMatrixFeasibleSet K) :
    (∀ r : Fin 3, ∀ i : Fin K, Z r i i = 0) ∧
      ¬ (∀ a b : Fin K, 0 < Z 0 a b + Z 1 a b + Z 2 a b) := by
  have hdiag : ∀ r : Fin 3, ∀ i : Fin K, Z r i i = 0 := fun r i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hZ.1 r).2.2.2 j j).mp
      (hZ.1 r).2.2.1 i (Finset.mem_univ i)
  refine ⟨hdiag, fun hpos ↦ ?_⟩
  let i₀ : Fin K := ⟨0, hK⟩; have h0 := hpos i₀ i₀
  rw [hdiag 0 i₀, hdiag 1 i₀, hdiag 2 i₀] at h0; linarith

/-- For $K \ge 2$, the matrix objective `motMatrixObjective K` is not affine, so the instance is
not an LPCC. -/
theorem not_isAffine_motMatrixObjective {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ (L : (Fin 3 → Matrix (Fin K) (Fin K) ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ Z, motMatrixObjective K Z = L Z + c := by
  rintro ⟨L, c, hL⟩
  let i0 : Fin K := ⟨0, by omega⟩; let i1 : Fin K := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let S0 : Matrix (Fin K) (Fin K) ℝ := Matrix.single i0 i0 1
  let S1 : Matrix (Fin K) (Fin K) ℝ := Matrix.single i0 i1 1
  let Z1 : Fin 3 → Matrix (Fin K) (Fin K) ℝ := fun k ↦ if k = 0 then S0 else 0
  let Z2 : Fin 3 → Matrix (Fin K) (Fin K) ℝ := fun k ↦ if k = 1 then S1 else 0
  have hdiff : motMatrixObjective K (Z1 + Z2) + motMatrixObjective K 0 =
      motMatrixObjective K Z1 + motMatrixObjective K Z2 := by
    rw [hL (Z1 + Z2), hL 0, hL Z1, hL Z2, L.map_add, L.map_zero]; ring
  have htr_single (a b : Fin K) (A : Matrix (Fin K) (Fin K) ℝ) :
      ((Matrix.single a b (1 : ℝ))ᵀ * A).trace = A a b := by
    rw [trace_transpose_mul_eq_sum, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro j _ hj; simp [Matrix.single, hj.symm]
    · intro hm; exact absurd (Finset.mem_univ b) hm
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hi.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hs0 : (S0ᵀ * motCostMatrix K).trace = 0 :=
    (htr_single i0 i0 (motCostMatrix K)).trans (motCostMatrix_apply_self K i0)
  have hs1 : (S1ᵀ * motCostMatrix K).trace = motCostMatrix K i0 i1 :=
    htr_single i0 i1 (motCostMatrix K)
  have ht12 : (S0ᵀ * (S1 * motCostMatrix K)).trace = motCostMatrix K i1 i0 := by
    rw [htr_single i0 i0 (S1 * motCostMatrix K), Matrix.mul_apply, Finset.sum_eq_single i1]
    · simp [S1, Matrix.single]
    · intro k _ hk; simp [S1, Matrix.single, hk.symm]
    · intro hm; exact absurd (Finset.mem_univ i1) hm
  have h0_val : motMatrixObjective K 0 = 0 := by simp [motMatrixObjective]
  have h1_val : motMatrixObjective K Z1 = 0 := by
    rw [motMatrixObjective_apply, Fin.sum_univ_three]; simp [Z1, hs0]
  have h2_val : motMatrixObjective K Z2 = motCostMatrix K i0 i1 := by
    rw [motMatrixObjective_apply, Fin.sum_univ_three]; simp [Z2, hs1]
  have h12_val : motMatrixObjective K (Z1 + Z2) =
      motCostMatrix K i0 i1 + motCostMatrix K i1 i0 := by
    rw [motMatrixObjective_apply, Fin.sum_univ_three]
    simp [Pi.add_apply, Z1, Z2, hs0, hs1, ht12]
  have hpos : 0 < motCostMatrix K i1 i0 := motCostMatrix_pos_of_ne h01.symm
  linarith

/-! ### 3. Explicit feasible solution $Z^* = (X_1^*, X_2^*, X_3^*)$ -/

/-- First block $X_1^*$ of the explicit solution $Z^*$. -/
@[expose, nolint defsWithUnderscore]
def motOptX1 (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦
  if (i.1 : ℤ) - (j.1 : ℤ) = (3 * K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 : ℕ) then 1 else 0
lemma motOptX1_def (K : ℕ) : motOptX1 K = Matrix.of fun i j ↦
    if (i.1 : ℤ) - (j.1 : ℤ) = (3 * K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 : ℕ)
    then 1 else 0 := rfl
/-- Second block $X_2^*$ of the explicit solution $Z^*$. -/
@[expose, nolint defsWithUnderscore]
def motOptX2 (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦
  if (i.1 : ℤ) - (j.1 : ℤ) = (K / 2 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (K / 2 : ℕ) then 1 else 0
lemma motOptX2_def (K : ℕ) : motOptX2 K = Matrix.of fun i j ↦
    if (i.1 : ℤ) - (j.1 : ℤ) = (K / 2 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (K / 2 : ℕ)
    then 1 else 0 := rfl
/-- Third block $X_3^*$ of the explicit solution $Z^*$. -/
@[expose, nolint defsWithUnderscore]
def motOptX3 (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦
  if (i.1 : ℤ) - (j.1 : ℤ) = (K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (3 * K / 4 : ℕ) then 1 else 0
lemma motOptX3_def (K : ℕ) : motOptX3 K = Matrix.of fun i j ↦
    if (i.1 : ℤ) - (j.1 : ℤ) = (K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (3 * K / 4 : ℕ)
    then 1 else 0 := rfl
/-- Explicit solution triple $Z^* = (X_1^*, X_2^*, X_3^*)$. -/
@[expose, nolint defsWithUnderscore]
def motOptTriple (K : ℕ) : Fin 3 → Matrix (Fin K) (Fin K) ℝ :=
  ![motOptX1 K, motOptX2 K, motOptX3 K]
lemma motOptTriple_def (K : ℕ) : motOptTriple K = ![motOptX1 K, motOptX2 K, motOptX3 K] := rfl
@[simp, grind =] lemma motOptTriple_zero (K : ℕ) : motOptTriple K 0 = motOptX1 K := rfl
@[simp, grind =] lemma motOptTriple_one (K : ℕ) : motOptTriple K 1 = motOptX2 K := rfl
@[simp, grind =] lemma motOptTriple_two (K : ℕ) : motOptTriple K 2 = motOptX3 K := rfl
private lemma optX_eq_shiftMat {K s : ℕ} (hs : s < K)
    (P : Fin K → Fin K → Prop) [DecidableRel P]
    (hP : ∀ i j, P i j ↔ (i.1 : ℤ) - (j.1 : ℤ) = ((K - s : ℕ) : ℤ) ∨
      (j.1 : ℤ) - (i.1 : ℤ) = (s : ℕ)) :
    (Matrix.of fun i j ↦ if P i j then (1 : ℝ) else 0) = motShiftMat K s := by
  ext i j; simp only [Matrix.of_apply, motShiftMat_apply, hP i j, motShiftIndex_iff hs i j]
/-- Shift-matrix identification $X_1^* = S_{K, K/4}$ for $K > 0$ with $4 \mid K$. -/
theorem motOptX1_eq_shiftMat {K : ℕ} (hK : 0 < K) (hK4 : 4 ∣ K) :
    motOptX1 K = motShiftMat K (K / 4) :=
  optX_eq_shiftMat (by omega) _ fun i j ↦ by rw [show K - K / 4 = 3 * K / 4 by omega]
/-- Shift-matrix identification $X_2^* = S_{K, K/2}$ for $K > 0$ with $4 \mid K$. -/
theorem motOptX2_eq_shiftMat {K : ℕ} (hK : 0 < K) (hK4 : 4 ∣ K) :
    motOptX2 K = motShiftMat K (K / 2) :=
  optX_eq_shiftMat (by omega) _ fun i j ↦ by rw [show K - K / 2 = K / 2 by omega]
/-- Shift-matrix identification $X_3^* = S_{K, 3K/4}$ for $K > 0$ with $4 \mid K$. -/
theorem motOptX3_eq_shiftMat {K : ℕ} (hK : 0 < K) (hK4 : 4 ∣ K) :
    motOptX3 K = motShiftMat K (3 * K / 4) :=
  optX_eq_shiftMat (by omega) _ fun i j ↦ by rw [show K - 3 * K / 4 = K / 4 by omega]

/-- For $K > 0$ with $4 \mid K$, $Z^*$ belongs to the matrix feasible region $\mathcal{F}$. -/
theorem motOptTriple_mem_matrixFeasibleSet {K : ℕ} (hK : 0 < K) (hK4 : 4 ∣ K) :
    motOptTriple K ∈ motMatrixFeasibleSet K := by
  rw [mem_motMatrixFeasibleSet_iff, mem_motMatrixOmega_iff, forall_fin_three]
  simp only [motOptTriple_zero, motOptTriple_one, motOptTriple_two,
    motOptX1_eq_shiftMat hK hK4, motOptX2_eq_shiftMat hK hK4, motOptX3_eq_shiftMat hK hK4]
  exact ⟨⟨motShiftMat_mem_blockSet (by omega) (by omega),
      motShiftMat_mem_blockSet (by omega) (by omega),
      motShiftMat_mem_blockSet (by omega) (by omega)⟩,
    trace_shiftMat_transpose_mul_eq_zero (by omega) (by omega) (by omega),
    trace_shiftMat_transpose_mul_eq_zero (by omega) (by omega) (by omega),
    trace_shiftMat_transpose_mul_eq_zero (by omega) (by omega) (by omega)⟩
/-- For $K > 0$ with $4 \mid K$, the vectorized triple $\mathrm{vec}(Z^*)$ belongs to
$\mathcal{F}$. -/
theorem motVecOptTriple_mem_vecFeasibleSet {K : ℕ} (hK : 0 < K) (hK4 : 4 ∣ K) :
    motVecTripleEquiv K (motOptTriple K) ∈ motVecFeasibleSet K :=
  (motVecFeasibleSet_eq_image K).symm ▸
    ⟨motOptTriple K, motOptTriple_mem_matrixFeasibleSet hK hK4, rfl⟩
/-- Attainment of `Metric.infDist` on the compact nonempty feasible set $\mathcal{F}$ when
$K > 0$ and $4 \mid K$. -/
theorem exists_nearest_motVecFeasibleSet {K : ℕ} (hK : 0 < K) (hK4 : 4 ∣ K)
    (z : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin K × Fin K))) :
    ∃ w ∈ motVecFeasibleSet K, Metric.infDist z (motVecFeasibleSet K) = dist z w :=
  (isCompact_motVecFeasibleSet K).exists_infDist_eq_dist
    ⟨motVecTripleEquiv K (motOptTriple K), motVecOptTriple_mem_vecFeasibleSet hK hK4⟩ z
/-- Exact objective value of $Z^*$ at $K = 8$ (`416 / 3`). -/
theorem motOptTriple_eight_objective : motMatrixObjective 8 (motOptTriple 8) = 416 / 3 := by
  rw [motMatrixObjective_apply, Fin.sum_univ_three, motOptTriple_zero, motOptTriple_one,
    motOptTriple_two, motOptX1_eq_shiftMat (by decide) (by decide),
    motOptX2_eq_shiftMat (by decide) (by decide), motOptX3_eq_shiftMat (by decide) (by decide),
    trace_shiftMat_transpose_mul (by decide) 2, trace_shiftMat_transpose_mul (by decide) 4,
    trace_shiftMat_transpose_mul (by decide) 6, trace_shiftMat_transpose_mul (by decide) 2,
    trace_shiftMat_transpose_mul (by decide) 2, trace_shiftMat_transpose_mul (by decide) 4]
  simp only [shiftMat_mul_apply (by decide) 4 (motCostMatrix 8),
    shiftMat_mul_apply (by decide) 6 (motCostMatrix 8)]
  norm_num [Fin.sum_univ_eight, motCostMatrix_apply]

end Papers.arxiv_2206_04844
