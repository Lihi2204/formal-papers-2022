module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import Papers.arxiv_2212_07642.Defs

/-!
# Eigenvalues of Jacobi Matrices and the Lagrange Multiplier Rule (`arXiv:2212.07642v1`, Section 2)

This module formalizes Section 2 of Stefano Baranzini and Ivan Beschastnyi,
*Morse index and determinant of block Jacobi matrices via optimal control* (`arXiv:2212.07642v1`):

1. **Control filtration and projections** (`LQRSystem.controlFiltration`,
   `LQRSystem.projFiltration`, `LQRSystem.endpointMap_projFiltration`,
   `LQRSystem.endpointMap_succ_projFiltration`, equations `(8)`, `(9)`, `(15)`).
2. **Constraint resolution and constrained subspaces** (`LQRSystem.resolveControl`,
   `LQRSystem.mem_ker_endpointMap_iff_eq_resolveControl`, `LQRSystem.constrainedSubspace`,
   `LQRSystem.constrainedSubspaceEquiv`, `LQRSystem.finrank_constrainedSubspace`,
   `LQRSystem.endpointMap_surjective`, equations `(10)` and `(11)`).
3. **Discrete Jacobi equations, forward Hamiltonian flow, and symplecticity**
   (`LQRSystem.IsJacobiSolution`, `LQRSystem.isJacobiSolution_iff_stepMatrix`,
   `LQRSystem.stepMatrix_mem_symplecticGroup`, `LQRSystem.flow_mem_symplecticGroup`,
   `LQRSystem.isSymm_QPerpMatrix`, equations `(12)` and `(17)`).
4. **Lemma 1 and Remark 2** (`LQRSystem.kerFlow3EquivRadical`,
   `LQRSystem.finrank_radical_restrictedQuad_eq_finrank_ker_flow3`,
   `LQRSystem.restrictedQuad_degenerate_iff_det_flow3_eq_zero`,
   `LQRSystem.restrictedQuad_degenerate_iff_exists_jacobiSolution`,
   `LQRSystem.radical_ne_bot_iff_eigenvalue_repaired`,
   `lemma1_eigenvalue_sign_counterexample`).
-/

public section

namespace Papers.arxiv_2212_07642
open Matrix Finset
noncomputable section
namespace LQRSystem
variable {n : ℕ}
private theorem IsSymmetricQ.apply {sys : LQRSystem n} (hQ : sys.IsSymmetricQ) (k : ℕ) :
    (sys.Q k).IsSymm := (sys.isSymmetricQ_iff.mp hQ) k
/-! ### 1. Control filtration $U_k$, projection $pr_l$, and endpoint invariance -/

/-- The control filtration subspace $U_k = \{(u_0, \dots, u_k, 0, \dots, 0)\}$ (equation `(9)`). -/
def controlFiltration (N k : ℕ) : Submodule ℝ (ControlSpace n N) where
  carrier := {u : ControlSpace n N | ∀ j : Fin (N + 1), k < j.val → u j = 0}
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  smul_mem' c {u} hu j hj := by simp [hu j hj]
@[simp] theorem mem_controlFiltration_iff {N k : ℕ} {u : ControlSpace n N} :
    u ∈ controlFiltration N k ↔ ∀ j : Fin (N + 1), k < j.val → u j = 0 := by rfl
theorem controlAt_eq_zero_of_mem_controlFiltration {N k j : ℕ} {u : ControlSpace n N}
    (hu : u ∈ controlFiltration N k) (hj : k < j) : controlAt u j = 0 := by
  by_cases hjN : j < N + 1
  · rw [controlAt_of_lt u hjN]; exact hu ⟨j, hjN⟩ hj
  · exact controlAt_of_ge u (by omega)
theorem controlFiltration_mono (N : ℕ) : Monotone (controlFiltration (n := n) N) :=
  fun _ _ hkl _ hu j hj ↦ hu j (lt_of_le_of_lt hkl hj)
@[simp] theorem controlFiltration_top (N : ℕ) : controlFiltration (n := n) N N = ⊤ := by
  ext u; simp only [mem_controlFiltration_iff, Submodule.mem_top, iff_true]; intro j hj; omega
/-- Orthogonal projection $pr_l$ onto $U_l$ (Section 2, line 293). -/
def projFiltration (N l : ℕ) : ControlSpace n N →ₗ[ℝ] ControlSpace n N where
  toFun u j := if j.val ≤ l then u j else 0
  map_add' u v := by ext j i; by_cases h : j.val ≤ l <;> simp [h]
  map_smul' c u := by ext j i; by_cases h : j.val ≤ l <;> simp [h]
@[simp] theorem projFiltration_apply (N l : ℕ) (u : ControlSpace n N) (j : Fin (N + 1)) :
    projFiltration N l u j = if j.val ≤ l then u j else 0 := by rfl
theorem controlAt_projFiltration (N l j : ℕ) (u : ControlSpace n N) :
    controlAt (projFiltration N l u) j = if j ≤ l then controlAt u j else 0 := by
  by_cases hj : j < N + 1
  · simp [controlAt_of_lt _ hj]
  · simp [controlAt_of_ge _ (by omega : N + 1 ≤ j)]
theorem projFiltration_mem_controlFiltration (N l : ℕ) (u : ControlSpace n N) :
    projFiltration N l u ∈ controlFiltration N l := by
  intro j hj; have hnot : ¬ j.val ≤ l := by omega
  simp [hnot]
theorem projFiltration_eq_self_of_mem {N l : ℕ} {u : ControlSpace n N}
    (hu : u ∈ controlFiltration N l) : projFiltration N l u = u := by
  ext j i; by_cases h : j.val ≤ l
  · simp [h]
  · simp [h, hu j (by omega)]
@[simp] theorem projFiltration_idem (N l : ℕ) (u : ControlSpace n N) :
    projFiltration N l (projFiltration N l u) = projFiltration N l u :=
  projFiltration_eq_self_of_mem (projFiltration_mem_controlFiltration N l u)
/-- Endpoint map invariance $E^{k+1}(pr_l u) = E^{k+1}(u)$ for all $l \ge k$ (line 295). -/
theorem endpointMap_projFiltration (sys : LQRSystem n) (N k l : ℕ) (hkl : k ≤ l)
    (u : ControlSpace n N) :
    sys.endpointMap N (k + 1) (projFiltration N l u) = sys.endpointMap N (k + 1) u := by
  simp only [endpointMap_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ≤ l := by have := Finset.mem_range.mp hj; omega
  simp only [controlAt_projFiltration, hjl, ↓reduceIte]
/-- Endpoint map recurrence $E^{k+1}(u) = P_k^{k+1} E^k(pr_{k-1} u) + B_k u_k$ (equation `(15)`). -/
theorem endpointMap_succ_projFiltration (sys : LQRSystem n) (N k : ℕ) (u : ControlSpace n N)
    (hk : 1 ≤ k) :
    sys.endpointMap N (k + 1) u =
      sys.propagator k (k + 1) *ᵥ sys.endpointMap N k (projFiltration N (k - 1) u) +
        sys.B k *ᵥ controlAt u k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, sys.endpointMap_projFiltration N m m le_rfl u,
    sys.endpointMap_succ N (m + 1) u]
/-! ### 2. Constraint resolution $F_k$, constrained subspaces $V_k$, and surjectivity of $E^k$ -/

/-- The constraint resolution linear map $F_k(u) = -B_k^{-1} P_k^{k+1} E^k(u)$ (equation `(10)`). -/
def resolveControl (sys : LQRSystem n) (N k : ℕ) : ControlSpace n N →ₗ[ℝ] (Fin n → ℝ) where
  toFun u := -(sys.B k)⁻¹ *ᵥ (sys.propagator k (k + 1) *ᵥ sys.endpointMap N k u)
  map_add' u v := by simp only [map_add, mulVec_add, neg_mulVec]
  map_smul' c u := by simp only [map_smul, mulVec_smul, neg_mulVec, RingHom.id_apply, smul_neg]
@[simp] theorem resolveControl_apply (sys : LQRSystem n) (N k : ℕ) (u : ControlSpace n N) :
    sys.resolveControl N k u =
      -(sys.B k)⁻¹ *ᵥ (sys.propagator k (k + 1) *ᵥ sys.endpointMap N k u) := by rfl
/-- Explicit sum representation of $F_k(u)$ matching equation `(10)`. -/
theorem resolveControl_eq_sum (sys : LQRSystem n) (N k : ℕ) (u : ControlSpace n N) :
    sys.resolveControl N k u = -(sys.B k)⁻¹ *ᵥ
      ∑ j ∈ Finset.range k, (sys.propagator (j + 1) (k + 1) * sys.B j) *ᵥ controlAt u j := by
  rw [resolveControl_apply, endpointMap_apply, mulVec_sum]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mulVec_mulVec, ← Matrix.mul_assoc,
    sys.propagator_mul_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_succ k)]
theorem resolveControl_projFiltration (sys : LQRSystem n) (N k : ℕ) (hk : 1 ≤ k)
    (u : ControlSpace n N) :
    sys.resolveControl N k (projFiltration N (k - 1) u) = sys.resolveControl N k u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, resolveControl_apply,
    sys.endpointMap_projFiltration N m m le_rfl u]
/-- Constraint resolution `(11)`: $E^{k+1}(u) = 0 \iff u_k =
F_k(u)$. -/
theorem mem_ker_endpointMap_iff_eq_resolveControl {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N k : ℕ} (u : ControlSpace n N) :
    u ∈ LinearMap.ker (sys.endpointMap N (k + 1)) ↔ controlAt u k = sys.resolveControl N k u := by
  rw [LinearMap.mem_ker, sys.endpointMap_succ N k u, resolveControl_apply, neg_mulVec]
  have hB : IsUnit (sys.B k).det := h.isUnit_det_B k
  refine ⟨fun hsum ↦ ?_, fun huk ↦ ?_⟩
  · have h2 := congrArg ((sys.B k)⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_right hsum)
    simpa [mulVec_mulVec, nonsing_inv_mul _ hB, mulVec_neg] using h2
  · rw [huk, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec, add_neg_cancel]
/-- The constrained control subspace $V_k := U_k \cap \ker E^{k+1}$ (lines 298, 500). -/
def constrainedSubspace (sys : LQRSystem n) (N k : ℕ) : Submodule ℝ (ControlSpace n N) :=
  controlFiltration N k ⊓ LinearMap.ker (sys.endpointMap N (k + 1))
@[simp] theorem mem_constrainedSubspace_iff (sys : LQRSystem n) (N k : ℕ) (u : ControlSpace n N) :
    u ∈ sys.constrainedSubspace N k ↔
      u ∈ controlFiltration N k ∧ sys.endpointMap N (k + 1) u = 0 := by rfl
theorem endpointMap_eq_zero_of_mem_constrainedSubspace (sys : LQRSystem n) {N k l : ℕ}
    {u : ControlSpace n N} (hu : u ∈ sys.constrainedSubspace N k) (hkl : k + 1 ≤ l) :
    sys.endpointMap N l u = 0 := by
  obtain ⟨hu_filt, hu_ker⟩ := hu; induction l with
  | zero => simp
  | succ l ih =>
    by_cases h : k + 1 = l + 1
    · rw [← h]; exact hu_ker
    · rw [sys.endpointMap_succ N l u, ih (by omega), mulVec_zero,
        controlAt_eq_zero_of_mem_controlFiltration hu_filt (by omega), mulVec_zero, add_zero]
/-- The constrained subspaces form a filtration $V_k \le V_l$ for $k \le l$ (line 502). -/
theorem constrainedSubspace_mono (sys : LQRSystem n) (N : ℕ) :
    Monotone (sys.constrainedSubspace N) :=
  fun _ _ hkl _ hu ↦ ⟨controlFiltration_mono N hkl hu.1,
    sys.endpointMap_eq_zero_of_mem_constrainedSubspace hu (Nat.add_le_add_right hkl 1)⟩
theorem constrainedSubspace_zero {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) : sys.constrainedSubspace N 0 = ⊥ := by
  ext u; simp only [mem_constrainedSubspace_iff, Submodule.mem_bot]
  refine ⟨?_, by rintro rfl; exact ⟨Submodule.zero_mem _, map_zero _⟩⟩
  rintro ⟨hu_filt, hu_ker⟩
  have hker : u ∈ LinearMap.ker (sys.endpointMap N 1) := hu_ker
  rw [sys.mem_ker_endpointMap_iff_eq_resolveControl h u] at hker
  have hu0 : controlAt u 0 = 0 := by simpa [resolveControl_apply] using hker
  ext j i; by_cases hj : j.val = 0
  · have h0 : u j = controlAt u 0 := by rw [← hj, controlAt_fin]
    rw [h0, hu0]; rfl
  · exact congrFun (hu_filt j (by omega)) i
private def embedPrefix {N k : ℕ} (w : Fin k → Fin n → ℝ) : ControlSpace n N :=
  fun j ↦ if hj : j.val < k then w ⟨j.val, hj⟩ else 0
private def liftConstrained (sys : LQRSystem n) {N k : ℕ} (w : Fin k → Fin n → ℝ) :
    ControlSpace n N :=
  fun j ↦ if hj : j.val < k then w ⟨j.val, hj⟩
    else if j.val = k then sys.resolveControl N k (embedPrefix w) else 0
private theorem endpointMap_liftConstrained_eq (sys : LQRSystem n) {N k i : ℕ} (hik : i ≤ k)
    (hk : k ≤ N) (w : Fin k → Fin n → ℝ) :
    sys.endpointMap N i (sys.liftConstrained w) = sys.endpointMap N i (embedPrefix w) := by
  simp only [endpointMap_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) hik
  simp [controlAt_of_lt _ (by omega : j < N + 1), liftConstrained, embedPrefix, hjk]
private theorem liftConstrained_mem_constrainedSubspace {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N k : ℕ} (hk : k ≤ N) (w : Fin k → Fin n → ℝ) :
    sys.liftConstrained w ∈ sys.constrainedSubspace N k := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have h1 : ¬ j.val < k := by omega
    have h2 : j.val ≠ k := by omega
    simp [liftConstrained, h1, h2]
  · change sys.liftConstrained w ∈ LinearMap.ker (sys.endpointMap N (k + 1))
    rw [sys.mem_ker_endpointMap_iff_eq_resolveControl h,
      controlAt_of_lt _ (by omega : k < N + 1)]
    simp only [liftConstrained, lt_irrefl, ↓reduceDIte, ↓reduceIte, resolveControl_apply,
      sys.endpointMap_liftConstrained_eq le_rfl hk w]
/-- Linear isomorphism $V_k \simeq_{\mathbb{R}} (\mathbb{R}^n)^k$ via equation `(11)`. -/
def constrainedSubspaceEquiv {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    {N k : ℕ} (hk : k ≤ N) : sys.constrainedSubspace N k ≃ₗ[ℝ] (Fin k → Fin n → ℝ) where
  toFun u i := u.1 ⟨i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨sys.liftConstrained w, sys.liftConstrained_mem_constrainedSubspace h hk w⟩
  left_inv u := by
    ext j i; by_cases hlt : j.val < k
    · simp [liftConstrained, hlt]
    · by_cases heq : j.val = k
      · have hk_lt : k < N + 1 := by omega
        have hj : j = ⟨k, hk_lt⟩ := Fin.ext heq
        rw [hj]; simp only [liftConstrained, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        have hu_ker : u.1 ∈ LinearMap.ker (sys.endpointMap N (k + 1)) := u.2.2
        rw [sys.mem_ker_endpointMap_iff_eq_resolveControl h] at hu_ker
        have hEq : sys.endpointMap N k (embedPrefix fun i : Fin k ↦ u.1 ⟨i.val, by omega⟩) =
            sys.endpointMap N k u.1 := by
          simp only [endpointMap_apply]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r < k := Finset.mem_range.mp hr
          simp [controlAt_of_lt _ (by omega : r < N + 1), embedPrefix, hrk]
        have hres :
            sys.resolveControl N k (embedPrefix fun i : Fin k ↦ u.1 ⟨i.val, by omega⟩) =
              u.1 ⟨k, hk_lt⟩ := by
          rw [resolveControl_apply, hEq, ← resolveControl_apply, ← hu_ker,
            controlAt_of_lt u.1 hk_lt]
        exact congrFun hres i
      · simp [liftConstrained, hlt, heq, u.2.1 j (by omega)]
  right_inv w := by ext i r; simp [liftConstrained, i.isLt]
/-- Dimension formula $\dim V_k = k n$ for $k \le N$ under Assumption 1. -/
theorem finrank_constrainedSubspace {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    {N k : ℕ} (hk : k ≤ N) : Module.finrank ℝ (sys.constrainedSubspace N k) = k * n := by
  rw [(sys.constrainedSubspaceEquiv h hk).finrank_eq]; simp [Module.finrank_pi_fintype, mul_comm]
/-- Under Assumption 1, for $1 \le k \le N + 1$ and $y \in \mathbb{R}^n$, $\exists u \in U_{k-1}$
with $E^k(u) = y$. -/
theorem exists_mem_controlFiltration_endpointMap_eq {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N + 1)
    (y : Fin n → ℝ) : ∃ u ∈ controlFiltration N (k - 1), sys.endpointMap N k u = y := by
  let u : ControlSpace n N := fun j ↦ if j.val = k - 1 then (sys.B (k - 1))⁻¹ *ᵥ y else 0
  refine ⟨u, fun j hj ↦ ?_, ?_⟩
  · have hne : j.val ≠ k - 1 := by omega
    simp [u, hne]
  · have hk_eq : k = (k - 1) + 1 := by omega
    have h0 : sys.endpointMap N (k - 1) u = 0 := by
      rw [endpointMap_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : j < k - 1 := Finset.mem_range.mp hj
      have hne : j ≠ k - 1 := by omega
      rw [controlAt_of_lt u (by omega : j < N + 1)]; simp [u, hne]
    conv_lhs => rw [hk_eq]
    rw [sys.endpointMap_succ N (k - 1) u, h0, mulVec_zero, zero_add,
      controlAt_of_lt u (by omega : k - 1 < N + 1)]
    simp only [u, ↓reduceIte, mulVec_mulVec, mul_nonsing_inv _ (h.isUnit_det_B (k - 1)), one_mulVec]
/-- Surjectivity of $E^k$ for $1 \le k \le N + 1$ under Assumption 1 (line 395). -/
theorem endpointMap_surjective {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N + 1) : Function.Surjective (sys.endpointMap N k) :=
  fun y ↦ let ⟨u, _, hu⟩ := sys.exists_mem_controlFiltration_endpointMap_eq h hk1 hkN y; ⟨u, hu⟩
/-! ### 3. Forward Hamiltonian system `(17)` and Symplecticity of $M_k(s)$ and $\Phi_k(s)$ -/

/-- A pair $(x, \lambda)$ satisfies the discrete Jacobi Hamiltonian system `(12)` (line 333). -/
def IsJacobiSolution (sys : LQRSystem n) (s : ℝ) (x lam : ℕ → Fin n → ℝ) : Prop :=
  ∀ k : ℕ,
    x (k + 1) = sys.propagator k (k + 1) *ᵥ x k + sys.Gamma k *ᵥ lam (k + 1) ∧
      lam k = (sys.propagator k (k + 1))ᵀ *ᵥ lam (k + 1) + s • (sys.Q k *ᵥ x k)
@[simp] theorem isJacobiSolution_iff (sys : LQRSystem n) (s : ℝ) (x lam : ℕ → Fin n → ℝ) :
    sys.IsJacobiSolution s x lam ↔
      ∀ k : ℕ,
        x (k + 1) = sys.propagator k (k + 1) *ᵥ x k + sys.Gamma k *ᵥ lam (k + 1) ∧
          lam k = (sys.propagator k (k + 1))ᵀ *ᵥ lam (k + 1) + s • (sys.Q k *ᵥ x k) := by rfl
private theorem mulVec_fromBlocks_sum_elim {A B C D : Matrix (Fin n) (Fin n) ℝ} (v w : Fin n → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim v w = Sum.elim (A *ᵥ v + B *ᵥ w) (C *ᵥ v + D *ᵥ w) := by
  ext (i | i) <;> simp [fromBlocks, mulVec, dotProduct]
private theorem sum_elim_eq_iff {u₁ u₂ v₁ v₂ : Fin n → ℝ} :
    (Sum.elim u₁ v₁ : Fin n ⊕ Fin n → ℝ) = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩
theorem stepMatrix_mulVec_sum_elim (sys : LQRSystem n) (s : ℝ) (k : ℕ) (lam_k x_k : Fin n → ℝ) :
    sys.stepMatrix s k *ᵥ Sum.elim lam_k x_k =
      Sum.elim
        ((sys.propagator (k + 1) k)ᵀ *ᵥ lam_k -
          s • ((sys.propagator (k + 1) k)ᵀ *ᵥ (sys.Q k *ᵥ x_k)))
        (sys.Gamma k *ᵥ
          ((sys.propagator (k + 1) k)ᵀ *ᵥ lam_k -
            s • ((sys.propagator (k + 1) k)ᵀ *ᵥ (sys.Q k *ᵥ x_k))) +
          sys.propagator k (k + 1) *ᵥ x_k) := by
  rw [stepMatrix_eq_fromBlocks, mulVec_fromBlocks_sum_elim]
  simp only [neg_smul, neg_mulVec, smul_mulVec, sub_mulVec, mulVec_sub, mulVec_smul, mulVec_mulVec,
    Matrix.mul_assoc]
  congr 1; abel
/-- Equivalence between the implicit Jacobi system `(12)` and the forward system `(17)`. -/
theorem isJacobiSolution_iff_stepMatrix {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (s : ℝ) (x lam : ℕ → Fin n → ℝ) :
    sys.IsJacobiSolution s x lam ↔
      ∀ k : ℕ, Sum.elim (lam (k + 1)) (x (k + 1)) =
        sys.stepMatrix s k *ᵥ Sum.elim (lam k) (x k) := by
  refine forall_congr' fun k ↦ ?_
  rw [sys.stepMatrix_mulVec_sum_elim s k (lam k) (x k), sum_elim_eq_iff]
  have hcancel1 : (sys.propagator (k + 1) k)ᵀ * (sys.propagator k (k + 1))ᵀ = 1 := by
    rw [← transpose_mul, sys.propagator_mul_cancel h (k + 1) k, transpose_one]
  have hcancel2 : (sys.propagator k (k + 1))ᵀ * (sys.propagator (k + 1) k)ᵀ = 1 := by
    rw [← transpose_mul, sys.propagator_mul_cancel h k (k + 1), transpose_one]
  constructor
  · rintro ⟨hx, hlam⟩
    have h1 := congrArg ((sys.propagator (k + 1) k)ᵀ *ᵥ ·) hlam
    rw [mulVec_add, mulVec_smul,
      mulVec_mulVec (lam (k + 1)) (sys.propagator (k + 1) k)ᵀ (sys.propagator k (k + 1))ᵀ,
      hcancel1, one_mulVec] at h1
    have hlam' := eq_sub_of_add_eq h1.symm
    exact ⟨hlam', by rw [hx, hlam', add_comm]⟩
  · rintro ⟨hlam', hx'⟩
    refine ⟨by rw [hx', ← hlam', add_comm], ?_⟩
    have h1 := congrArg ((sys.propagator k (k + 1))ᵀ *ᵥ ·) hlam'
    rw [mulVec_sub, mulVec_smul,
      mulVec_mulVec (lam k) (sys.propagator k (k + 1))ᵀ (sys.propagator (k + 1) k)ᵀ,
      mulVec_mulVec (sys.Q k *ᵥ x k) (sys.propagator k (k + 1))ᵀ (sys.propagator (k + 1) k)ᵀ,
      hcancel2, one_mulVec, one_mulVec] at h1
    rw [eq_add_of_sub_eq h1.symm, add_comm]
/-- Every solution of `(12)` is propagated from $(\lambda_0, x_0)$ by $\Phi_k(s)$ (line 435). -/
theorem IsJacobiSolution.sum_elim_eq_flow_mulVec {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {s : ℝ} {x lam : ℕ → Fin n → ℝ}
    (hsol : sys.IsJacobiSolution s x lam) (k : ℕ) :
    Sum.elim (lam k) (x k) = sys.flow s k *ᵥ Sum.elim (lam 0) (x 0) := by
  have hstep := (sys.isJacobiSolution_iff_stepMatrix h s x lam).mp hsol
  induction k with
  | zero => simp
  | succ k ih => rw [hstep k, ih, flow_succ, mulVec_mulVec]
theorem IsJacobiSolution.lam_eq_flow1_mulVec {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {s : ℝ} {x lam : ℕ → Fin n → ℝ}
    (hsol : sys.IsJacobiSolution s x lam) (hx0 : x 0 = 0) (k : ℕ) :
    lam k = sys.flow1 s k *ᵥ lam 0 := by
  have hflow := hsol.sum_elim_eq_flow_mulVec h k
  rw [hx0, sys.flow_eq_fromBlocks s k, mulVec_fromBlocks_sum_elim] at hflow
  simp only [mulVec_zero, add_zero, sum_elim_eq_iff] at hflow; exact hflow.1
theorem IsJacobiSolution.x_eq_flow3_mulVec {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {s : ℝ} {x lam : ℕ → Fin n → ℝ}
    (hsol : sys.IsJacobiSolution s x lam) (hx0 : x 0 = 0) (k : ℕ) :
    x k = sys.flow3 s k *ᵥ lam 0 := by
  have hflow := hsol.sum_elim_eq_flow_mulVec h k
  rw [hx0, sys.flow_eq_fromBlocks s k, mulVec_fromBlocks_sum_elim] at hflow
  simp only [mulVec_zero, add_zero, sum_elim_eq_iff] at hflow; exact hflow.2
/-- For any $\lambda_0 \in \mathbb{R}^n$, $x_k = \Phi_k^3(s) \lambda_0$ and $\lambda_k = \Phi_k^1(s)
\lambda_0$ solve `(12)`. -/
theorem isJacobiSolution_flow1_flow3 {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (s : ℝ) (lam0 : Fin n → ℝ) :
    sys.IsJacobiSolution s (fun k ↦ sys.flow3 s k *ᵥ lam0) (fun k ↦ sys.flow1 s k *ᵥ lam0) := by
  rw [sys.isJacobiSolution_iff_stepMatrix h]; intro k
  have h0 : ∀ m : ℕ, Sum.elim (sys.flow1 s m *ᵥ lam0) (sys.flow3 s m *ᵥ lam0) =
      sys.flow s m *ᵥ Sum.elim lam0 0 := fun m ↦ by
    rw [sys.flow_eq_fromBlocks s m, mulVec_fromBlocks_sum_elim]; simp only [mulVec_zero, add_zero]
  rw [h0 (k + 1), h0 k, flow_succ, mulVec_mulVec]
/-- The first factor in the factorization of $M_k(s)$ is symplectic (Section 2, line 431). -/
theorem stepMatrix_leftFactor_mem_symplecticGroup {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (k : ℕ) :
    Matrix.fromBlocks (sys.propagator (k + 1) k)ᵀ 0
      (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ) (sys.propagator k (k + 1)) ∈
      Matrix.symplecticGroup (Fin n) ℝ := by
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by rw [transpose_mul, transpose_transpose, (sys.isSymm_Gamma k).eq, Matrix.mul_assoc],
    by simp,
    by rw [transpose_transpose, Matrix.mul_zero, sub_zero, sys.propagator_mul_cancel h k (k + 1)]⟩
/-- The second factor in the factorization of $M_k(s)$ is symplectic (Section 2, line 431). -/
theorem stepMatrix_rightFactor_mem_symplecticGroup {sys : LQRSystem n}
    (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-s • sys.Q k) 0 1 ∈
      Matrix.symplecticGroup (Fin n) ℝ := by
  rw [SymplecticGroup.fromBlocks_mem_iff]; refine ⟨by simp, ?_, by simp⟩
  rw [Matrix.mul_one, transpose_one, Matrix.one_mul, transpose_smul, (hQ.apply k).eq]
/-- The Hamiltonian step matrix $M_k(s)$ is symplectic (Section 2, line 431). -/
theorem stepMatrix_mem_symplecticGroup {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    sys.stepMatrix s k ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [stepMatrix_def]
  exact Submonoid.mul_mem _
    (sys.stepMatrix_leftFactor_mem_symplecticGroup h k)
    (sys.stepMatrix_rightFactor_mem_symplecticGroup hQ s k)
/-- The Hamiltonian flow matrix $\Phi_k(s)$ is symplectic for every $k \in \mathbb{N}$. -/
theorem flow_mem_symplecticGroup {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    sys.flow s k ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  induction k with
  | zero => rw [flow_zero]; exact Submonoid.one_mem _
  | succ k ih =>
    rw [flow_succ]; exact Submonoid.mul_mem _ (sys.stepMatrix_mem_symplecticGroup h hQ s k) ih
/-- Symplecticity of $\Phi_k(s)$ implies that $(\Phi_k^1(s))^T \Phi_k^3(s)$ is symmetric. -/
theorem flow1_transpose_mul_flow3 {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (s : ℝ) (k : ℕ) :
    (sys.flow1 s k)ᵀ * sys.flow3 s k = (sys.flow3 s k)ᵀ * sys.flow1 s k := by
  have hsymp := sys.flow_mem_symplecticGroup h hQ s k
  rw [sys.flow_eq_fromBlocks s k, SymplecticGroup.fromBlocks_mem_iff] at hsymp; exact hsymp.1
/-- Symmetry of the matrix $\mathcal{Q}_k^\perp$ defined in Section 1.2 (line 218). -/
theorem isSymm_QPerpMatrix {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (k : ℕ) :
    (sys.QPerpMatrix k).IsSymm := by
  rw [IsSymm, QPerpMatrix_def]
  simp only [transpose_add, transpose_mul, transpose_sub, transpose_transpose,
    sys.flow1_transpose_mul_flow3 h hQ 1 k, (hQ.apply k).eq, (sys.isSymm_GammaInv k).eq,
    Matrix.mul_assoc]
/-! ### 4. Lemma 1 and Remark 2 -/

/-- The quadratic form $\mathcal{J}_s^k$ restricted to $V_k = U_k \cap \ker E^{k+1}$. -/
def restrictedQuad (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ) :
    QuadraticForm ℝ (sys.constrainedSubspace N k) :=
  (sys.functionalQuad N s k).restrict (sys.constrainedSubspace N k)
@[simp] theorem restrictedQuad_apply (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (u : sys.constrainedSubspace N k) :
    sys.restrictedQuad N s k u = sys.functionalQuad N s k u.1 := by rfl
/-- When $Q$ is symmetric, $u \in V_k$ lies in the radical of `restrictedQuad N s k` iff it is
orthogonal to every $v \in V_k$ with respect to `functionalBilin N s k`. -/
theorem mem_radical_restrictedQuad_iff {sys : LQRSystem n} (hQ : sys.IsSymmetricQ)
    {N : ℕ} {s : ℝ} {k : ℕ} (u : sys.constrainedSubspace N k) :
    u ∈ (sys.restrictedQuad N s k).radical ↔
      ∀ v ∈ sys.constrainedSubspace N k, sys.functionalBilin N s k u.1 v = 0 := by
  rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff]
  have hpolar : ∀ v : sys.constrainedSubspace N k,
      (sys.restrictedQuad N s k).polarBilin u v = 2 * sys.functionalBilin N s k u.1 v.1 := by
    intro v
    have hquad : ∀ x : ControlSpace n N,
        sys.functionalQuad N s k x = sys.functionalBilin N s k x x := fun x ↦ by
      rw [functionalQuad_apply, functionalBilin_apply]
    change QuadraticMap.polar (sys.restrictedQuad N s k) u v = _
    rw [QuadraticMap.polar, restrictedQuad_apply, restrictedQuad_apply, restrictedQuad_apply,
      Submodule.coe_add, hquad, hquad, hquad]
    simp only [map_add, LinearMap.add_apply, (sys.isSymm_functionalBilin hQ N s k).eq v.1 u.1]; ring
  refine ⟨fun h v hv ↦ ?_, fun h ⟨v, hv⟩ ↦ by rw [hpolar, LinearMap.zero_apply, h v hv, mul_zero]⟩
  have hv0 := h ⟨v, hv⟩; rw [hpolar, LinearMap.zero_apply] at hv0
  exact (mul_eq_zero.mp hv0).resolve_left two_ne_zero
/-- The Hamiltonian control lift $\lambda_0 \mapsto u \in U_k$ defined by equation `(16)`: $u_i
= B_i^T \Phi_{i+1}^1(s) \lambda_0$ for $i \le k$. -/
def jacobiLiftControl (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] ControlSpace n N where
  toFun lam0 j := if j.val ≤ k then (sys.B j.val)ᵀ *ᵥ (sys.flow1 s (j.val + 1) *ᵥ lam0) else 0
  map_add' x y := by ext j i; by_cases h : j.val ≤ k <;> simp [h, mulVec_add]
  map_smul' c x := by ext j i; by_cases h : j.val ≤ k <;> simp [h, mulVec_smul]
@[simp] theorem jacobiLiftControl_apply (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (lam0 : Fin n → ℝ) (j : Fin (N + 1)) :
    sys.jacobiLiftControl N s k lam0 j =
      if j.val ≤ k then (sys.B j.val)ᵀ *ᵥ (sys.flow1 s (j.val + 1) *ᵥ lam0) else 0 := by rfl
theorem jacobiLiftControl_mem_controlFiltration (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (lam0 : Fin n → ℝ) : sys.jacobiLiftControl N s k lam0 ∈ controlFiltration N k := by
  intro j hj; have hnot : ¬ j.val ≤ k := by omega
  simp [hnot]
theorem controlAt_jacobiLiftControl_of_le (sys : LQRSystem n) {N : ℕ} (s : ℝ) {k i : ℕ}
    (hik : i ≤ k) (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    controlAt (sys.jacobiLiftControl N s k lam0) i =
      (sys.B i)ᵀ *ᵥ (sys.flow1 s (i + 1) *ᵥ lam0) := by
  simp [controlAt_of_lt _ (by omega : i < N + 1), hik]
/-- The endpoint trajectory of `jacobiLiftControl N s k lam0` is $x_i = \Phi_i^3(s) \lambda_0$. -/
theorem endpointMap_jacobiLiftControl {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    {N : ℕ} (s : ℝ) {k i : ℕ} (hik : i ≤ k + 1) (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    sys.endpointMap N i (sys.jacobiLiftControl N s k lam0) = sys.flow3 s i *ᵥ lam0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sys.endpointMap_succ N i, ih (by omega),
      sys.controlAt_jacobiLiftControl_of_le s (by omega) hkN lam0,
      mulVec_mulVec (sys.flow1 s (i + 1) *ᵥ lam0) (sys.B i) (sys.B i)ᵀ, ← Gamma_def,
      ← (sys.isJacobiSolution_flow1_flow3 h s lam0 i).1]
theorem jacobiLiftControl_mem_constrainedSubspace_iff {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} (s : ℝ) {k : ℕ} (hkN : k ≤ N) (lam0 : Fin n → ℝ) :
    sys.jacobiLiftControl N s k lam0 ∈ sys.constrainedSubspace N k ↔
      lam0 ∈ LinearMap.ker (sys.flow3 s (k + 1)).mulVecLin := by
  rw [mem_constrainedSubspace_iff,
    and_iff_right (sys.jacobiLiftControl_mem_controlFiltration N s k lam0),
    sys.endpointMap_jacobiLiftControl h s le_rfl hkN lam0, LinearMap.mem_ker, mulVecLin_apply]
/-- Restricted Lagrange multiplier identity `(14)` (`\label{eq:restricted_lag_rule}`, line 368):
$2 \mathcal{J}_s^k(u, v) = \langle \Phi_{k+1}^1(s) \lambda_0, E^{k+1}(v) \rangle$. -/
theorem two_mul_functionalBilin_jacobiLiftControl {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N : ℕ} (s : ℝ) {k : ℕ}
    (hkN : k ≤ N) (lam0 : Fin n → ℝ) (v : ControlSpace n N) :
    2 * sys.functionalBilin N s k (sys.jacobiLiftControl N s k lam0) v =
      dotProduct (sys.flow1 s (k + 1) *ᵥ lam0) (sys.endpointMap N (k + 1) v) := by
  let u := sys.jacobiLiftControl N s k lam0
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hstate : ∑ i ∈ Finset.Icc 1 k,
      dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) =
    ∑ i ∈ Finset.range (k + 1),
      dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) := by
    rw [hsplit, Finset.sum_insert (by simp), endpointMap_zero, zero_dotProduct, zero_add]
  have h2 : 2 * sys.functionalBilin N s k u v =
      (∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt v i)) -
        s * ∑ i ∈ Finset.range (k + 1),
          dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) := by
    rw [functionalBilin_apply, hstate]; ring
  rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hstep : ∀ i ∈ Finset.range (k + 1),
      dotProduct (controlAt u i) (controlAt v i) -
          s * dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) =
        dotProduct (sys.flow1 s (i + 1) *ᵥ lam0) (sys.endpointMap N (i + 1) v) -
          dotProduct (sys.flow1 s i *ᵥ lam0) (sys.endpointMap N i v) := by
    intro i hi
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hu_i := sys.controlAt_jacobiLiftControl_of_le s hik hkN lam0
    have hx_i := sys.endpointMap_jacobiLiftControl h s (by omega : i ≤ k + 1) hkN lam0
    have hlam_i : sys.flow1 s i *ᵥ lam0 =
        (sys.propagator i (i + 1))ᵀ *ᵥ (sys.flow1 s (i + 1) *ᵥ lam0) +
          s • (sys.Q i *ᵥ (sys.flow3 s i *ᵥ lam0)) :=
      (sys.isJacobiSolution_flow1_flow3 h s lam0 i).2
    have hQsymm : dotProduct (sys.flow3 s i *ᵥ lam0) (sys.Q i *ᵥ sys.endpointMap N i v) =
        dotProduct (sys.Q i *ᵥ (sys.flow3 s i *ᵥ lam0)) (sys.endpointMap N i v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (hQ.apply i).eq]
    rw [hu_i, hx_i, hQsymm, sys.endpointMap_succ N i v, hlam_i, dotProduct_add,
      add_dotProduct, smul_dotProduct, smul_eq_mul]
    simp only [dotProduct_mulVec, ← mulVec_transpose]; ring
  rw [Finset.sum_congr rfl hstep,
    Finset.sum_range_sub (fun i ↦ dotProduct (sys.flow1 s i *ᵥ lam0) (sys.endpointMap N i v)),
    endpointMap_zero, dotProduct_zero, sub_zero]
/-- Injectivity of `jacobiLiftControl`: $\lambda_0$ is uniquely recovered from $u_0$ (line 399). -/
theorem jacobiLiftControl_injective {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    {N : ℕ} (s : ℝ) {k : ℕ} (hkN : k ≤ N) : Function.Injective (sys.jacobiLiftControl N s k) := by
  intro lam1 lam2 hEq
  have hdiff : sys.jacobiLiftControl N s k (lam1 - lam2) = 0 := by rw [map_sub, hEq, sub_self]
  have h0 := congrArg (fun u ↦ controlAt u 0) hdiff
  rw [sys.controlAt_jacobiLiftControl_of_le s (Nat.zero_le k) hkN (lam1 - lam2),
    controlAt_zero_control, sys.flow1_succ s 0, flow1_zero, flow3_zero, Matrix.mul_one,
    Matrix.mul_zero, smul_zero, sub_zero] at h0
  have hB0 : (sys.B 0)⁻¹ᵀ * (sys.B 0)ᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv _ (h.isUnit_det_B 0), transpose_one]
  have hP0 : (sys.propagator 0 1)ᵀ * (sys.propagator 1 0)ᵀ = 1 := by
    rw [← transpose_mul, sys.propagator_mul_cancel h 0 1, transpose_one]
  have h1 := congrArg ((sys.B 0)⁻¹ᵀ *ᵥ ·) h0
  rw [mulVec_zero, mulVec_mulVec, hB0, one_mulVec] at h1
  have h2 := congrArg ((sys.propagator 0 1)ᵀ *ᵥ ·) h1
  rw [mulVec_zero, mulVec_mulVec, hP0, one_mulVec] at h2
  exact sub_eq_zero.mp h2
private def backwardLamAux (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (u : ControlSpace n N) : ℕ → Fin n → ℝ
  | 0 => ((sys.B k)⁻¹)ᵀ *ᵥ controlAt u k
  | d + 1 => (sys.propagator (k - d) (k - d + 1))ᵀ *ᵥ sys.backwardLamAux N s k u d +
      s • (sys.Q (k - d) *ᵥ sys.endpointMap N (k - d) u)
private theorem two_mul_functionalBilin_eq_backwardLamAux_zero {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} {s : ℝ} {k : ℕ} (hkN : k ≤ N) {u : ControlSpace n N}
    (hrad : ∀ w ∈ sys.constrainedSubspace N k, sys.functionalBilin N s k u w = 0)
    {v : ControlSpace n N} (hv : v ∈ controlFiltration N k) :
    2 * sys.functionalBilin N s k u v =
      dotProduct (sys.backwardLamAux N s k u 0) (sys.endpointMap N (k + 1) v) := by
  let w : ControlSpace n N := fun j ↦ if j.val = k then sys.resolveControl N k v else v j
  have hw_filt : w ∈ controlFiltration N k := by
    intro j hj; have hne : j.val ≠ k := by omega
    simp [w, hne, hv j hj]
  have hw_ep : ∀ i ≤ k, sys.endpointMap N i w = sys.endpointMap N i v := by
    intro i hik; simp only [endpointMap_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) hik
    have hne : j ≠ k := by omega
    simp [controlAt_of_lt _ (by omega : j < N + 1), w, hne]
  have hwk : controlAt w k = sys.resolveControl N k v := by
    rw [controlAt_of_lt w (by omega : k < N + 1)]; simp [w]
  have hw_mem : w ∈ sys.constrainedSubspace N k := by
    refine ⟨hw_filt, ?_⟩
    change w ∈ LinearMap.ker (sys.endpointMap N (k + 1))
    rw [sys.mem_ker_endpointMap_iff_eq_resolveControl h, hwk, resolveControl_apply,
      resolveControl_apply, hw_ep k le_rfl]
  have hrad_w : 2 * sys.functionalBilin N s k u w = 0 := by rw [hrad w hw_mem, mul_zero]
  have hstate_eq : ∑ i ∈ Finset.Icc 1 k,
      dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i w) =
    ∑ i ∈ Finset.Icc 1 k,
      dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hw_ep i (Finset.mem_Icc.mp hi).2]
  have hctrl_sub : (∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt v i)) -
      (∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt w i)) =
      dotProduct (controlAt u k) (controlAt v k - sys.resolveControl N k v) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hprefix : ∑ i ∈ Finset.range k, dotProduct (controlAt u i) (controlAt w i) =
        ∑ i ∈ Finset.range k, dotProduct (controlAt u i) (controlAt v i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hne : i ≠ k := by omega
      simp [controlAt_of_lt _ (by omega : i < N + 1), w, hne]
    rw [hprefix, hwk, dotProduct_sub]; ring
  have hdiff : 2 * sys.functionalBilin N s k u v - 2 * sys.functionalBilin N s k u w =
      dotProduct (controlAt u k) (controlAt v k - sys.resolveControl N k v) := by
    simp only [functionalBilin_apply, hstate_eq]; linarith [hctrl_sub]
  rw [hrad_w, sub_zero] at hdiff
  rw [hdiff, backwardLamAux, resolveControl_apply, neg_mulVec, sub_neg_eq_add]
  have hB : controlAt v k + (sys.B k)⁻¹ *ᵥ (sys.propagator k (k + 1) *ᵥ sys.endpointMap N k v) =
      (sys.B k)⁻¹ *ᵥ sys.endpointMap N (k + 1) v := by
    rw [sys.endpointMap_succ N k v, mulVec_add,
      mulVec_mulVec (controlAt v k) (sys.B k)⁻¹ (sys.B k),
      nonsing_inv_mul _ (h.isUnit_det_B k), one_mulVec, add_comm]
  rw [hB, dotProduct_mulVec, ← mulVec_transpose]
private theorem two_mul_functionalBilin_eq_backwardLamAux {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N : ℕ} {s : ℝ} {k : ℕ}
    (hkN : k ≤ N) {u : ControlSpace n N}
    (hrad : ∀ w ∈ sys.constrainedSubspace N k, sys.functionalBilin N s k u w = 0) :
    ∀ d ≤ k, ∀ v ∈ controlFiltration N (k - d),
      2 * sys.functionalBilin N s (k - d) u v =
        dotProduct (sys.backwardLamAux N s k u d) (sys.endpointMap N (k - d + 1) v) := by
  intro d; induction d with
  | zero => intro _ v hv; exact sys.two_mul_functionalBilin_eq_backwardLamAux_zero h hkN hrad hv
  | succ d ih =>
    intro hdk v hv
    have hsub : k - d = (k - (d + 1)) + 1 := by omega
    have hih := ih (by omega) v (controlFiltration_mono N (by omega) hv)
    have hvd : controlAt v (k - d) = 0 :=
      controlAt_eq_zero_of_mem_controlFiltration hv (by omega)
    have hep : sys.endpointMap N (k - d + 1) v =
        sys.propagator (k - d) (k - d + 1) *ᵥ sys.endpointMap N (k - d) v := by
      rw [sys.endpointMap_succ N (k - d) v, hvd, mulVec_zero, add_zero]
    have hbilin : 2 * sys.functionalBilin N s (k - d) u v =
        2 * sys.functionalBilin N s (k - (d + 1)) u v -
          s * dotProduct (sys.endpointMap N (k - d) u)
            (sys.Q (k - d) *ᵥ sys.endpointMap N (k - d) v) := by
      simp only [functionalBilin_apply]
      have hctrl : ∑ i ∈ Finset.range (k - d + 1), dotProduct (controlAt u i) (controlAt v i) =
          ∑ i ∈ Finset.range (k - (d + 1) + 1), dotProduct (controlAt u i) (controlAt v i) := by
        rw [Finset.sum_range_succ, hvd, dotProduct_zero, add_zero, hsub]
      have hIcc : Finset.Icc 1 (k - d) = insert (k - d) (Finset.Icc 1 (k - (d + 1))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k - d ∉ Finset.Icc 1 (k - (d + 1)) := by simp only [Finset.mem_Icc]; omega
      rw [hctrl, hIcc, Finset.sum_insert hnotmem]; ring
    have hQsymm : dotProduct (sys.endpointMap N (k - d) u)
          (sys.Q (k - d) *ᵥ sys.endpointMap N (k - d) v) =
        dotProduct (sys.Q (k - d) *ᵥ sys.endpointMap N (k - d) u)
          (sys.endpointMap N (k - d) v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (hQ.apply (k - d)).eq]
    rw [hbilin, hep, hQsymm, dotProduct_mulVec, ← mulVec_transpose] at hih
    rw [← hsub, backwardLamAux, add_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
private theorem controlAt_eq_mulVec_backwardLamAux {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N : ℕ} {s : ℝ} {k : ℕ}
    (hkN : k ≤ N) {u : ControlSpace n N}
    (hrad : ∀ w ∈ sys.constrainedSubspace N k, sys.functionalBilin N s k u w = 0)
    {j : ℕ} (hjk : j ≤ k) :
    controlAt u j = (sys.B j)ᵀ *ᵥ sys.backwardLamAux N s k u (k - j) := by
  have hlag := sys.two_mul_functionalBilin_eq_backwardLamAux h hQ hkN hrad (k - j) (by omega)
  rw [show k - (k - j) = j by omega] at hlag
  have hdot : ∀ z : Fin n → ℝ, dotProduct (controlAt u j) z =
      dotProduct ((sys.B j)ᵀ *ᵥ sys.backwardLamAux N s k u (k - j)) z := by
    intro z; let v : ControlSpace n N := fun r ↦ if r.val = j then z else 0
    have hv_filt : v ∈ controlFiltration N j := by
      intro r hr; have hne : r.val ≠ j := by omega
      simp [v, hne]
    have hv_ep : ∀ i ≤ j, sys.endpointMap N i v = 0 := by
      intro i hij; rw [endpointMap_apply]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r < j := lt_of_lt_of_le (Finset.mem_range.mp hr) hij
      have hne : r ≠ j := by omega
      simp [controlAt_of_lt v (by omega : r < N + 1), v, hne]
    have hv_j : controlAt v j = z := by
      rw [controlAt_of_lt v (by omega : j < N + 1)]; simp [v]
    have hv_ep_succ : sys.endpointMap N (j + 1) v = sys.B j *ᵥ z := by
      rw [sys.endpointMap_succ N j v, hv_ep j le_rfl, mulVec_zero, zero_add, hv_j]
    have hbilin : 2 * sys.functionalBilin N s j u v = dotProduct (controlAt u j) z := by
      rw [functionalBilin_apply]
      have hstate : ∑ i ∈ Finset.Icc 1 j,
          dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hv_ep i (Finset.mem_Icc.mp hi).2, mulVec_zero, dotProduct_zero]
      have hctrl : ∑ i ∈ Finset.range (j + 1), dotProduct (controlAt u i) (controlAt v i) =
          dotProduct (controlAt u j) z := by
        rw [Finset.sum_range_succ, hv_j]
        have h0 : ∑ i ∈ Finset.range j, dotProduct (controlAt u i) (controlAt v i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hij : i < j := Finset.mem_range.mp hi
          have hne : i ≠ j := by omega
          simp [controlAt_of_lt v (by omega : i < N + 1), v, hne]
        rw [h0, zero_add]
      rw [hstate, hctrl]; ring
    have h1 := hlag v hv_filt
    rw [hbilin, hv_ep_succ, dotProduct_mulVec, ← mulVec_transpose] at h1; exact h1
  have hself := hdot (controlAt u j - (sys.B j)ᵀ *ᵥ sys.backwardLamAux N s k u (k - j))
  have hzero : dotProduct (controlAt u j - (sys.B j)ᵀ *ᵥ sys.backwardLamAux N s k u (k - j))
      (controlAt u j - (sys.B j)ᵀ *ᵥ sys.backwardLamAux N s k u (k - j)) = 0 := by
    rw [sub_dotProduct, hself, sub_self]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)
/-- Every element in the radical of `restrictedQuad N s k` comes from an initial covector
$\lambda_0 \in \ker \Phi_{k+1}^3(s)$ via `jacobiLiftControl` (lines 378--399). -/
theorem exists_jacobiLiftControl_of_mem_radical {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N : ℕ} (s : ℝ) {k : ℕ}
    (hkN : k ≤ N) {u : sys.constrainedSubspace N k}
    (hu : u ∈ (sys.restrictedQuad N s k).radical) :
    ∃ lam0 ∈ LinearMap.ker (sys.flow3 s (k + 1)).mulVecLin,
      sys.jacobiLiftControl N s k lam0 = u.1 := by
  have hrad := (sys.mem_radical_restrictedQuad_iff hQ u).mp hu
  let lam : ℕ → Fin n → ℝ := fun j ↦ sys.backwardLamAux N s k u.1 (k + 1 - j)
  have hstep : ∀ j ≤ k, Sum.elim (lam (j + 1)) (sys.endpointMap N (j + 1) u.1) =
      sys.stepMatrix s j *ᵥ Sum.elim (lam j) (sys.endpointMap N j u.1) := by
    intro j hjk
    have hsub1 : k + 1 - (j + 1) = k - j := by omega
    have hsub0 : k + 1 - j = (k - j) + 1 := by omega
    have hsub2 : k - (k - j) = j := by omega
    have hctrl := sys.controlAt_eq_mulVec_backwardLamAux h hQ hkN hrad hjk
    have hx_j : sys.endpointMap N (j + 1) u.1 =
        sys.propagator j (j + 1) *ᵥ sys.endpointMap N j u.1 + sys.Gamma j *ᵥ lam (j + 1) := by
      rw [sys.endpointMap_succ N j u.1, hctrl, Gamma_def, mulVec_mulVec]; congr 2; simp [lam, hsub1]
    have hlam_j : lam j = (sys.propagator j (j + 1))ᵀ *ᵥ lam (j + 1) +
        s • (sys.Q j *ᵥ sys.endpointMap N j u.1) := by
      simp only [lam, hsub0, hsub1, backwardLamAux, hsub2]
    have hcancel : (sys.propagator (j + 1) j)ᵀ * (sys.propagator j (j + 1))ᵀ = 1 := by
      rw [← transpose_mul, sys.propagator_mul_cancel h (j + 1) j, transpose_one]
    have h1 := congrArg ((sys.propagator (j + 1) j)ᵀ *ᵥ ·) hlam_j
    rw [mulVec_add, mulVec_smul,
      mulVec_mulVec (lam (j + 1)) (sys.propagator (j + 1) j)ᵀ (sys.propagator j (j + 1))ᵀ,
      hcancel, one_mulVec] at h1
    have hlam' := eq_sub_of_add_eq h1.symm
    rw [sys.stepMatrix_mulVec_sum_elim s j (lam j) (sys.endpointMap N j u.1), sum_elim_eq_iff]
    exact ⟨hlam', by rw [hx_j, hlam', add_comm]⟩
  have hflow : ∀ j ≤ k + 1, Sum.elim (lam j) (sys.endpointMap N j u.1) =
      sys.flow s j *ᵥ Sum.elim (lam 0) 0 := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih => intro hj; rw [hstep j (by omega), ih (by omega), flow_succ, mulVec_mulVec]
  have hlam_eq : ∀ j ≤ k + 1, lam j = sys.flow1 s j *ᵥ lam 0 := by
    intro j hj; have hf := hflow j hj
    rw [sys.flow_eq_fromBlocks s j, mulVec_fromBlocks_sum_elim] at hf
    simp only [mulVec_zero, add_zero, sum_elim_eq_iff] at hf; exact hf.1
  have hx_eq : ∀ j ≤ k + 1, sys.endpointMap N j u.1 = sys.flow3 s j *ᵥ lam 0 := by
    intro j hj; have hf := hflow j hj
    rw [sys.flow_eq_fromBlocks s j, mulVec_fromBlocks_sum_elim] at hf
    simp only [mulVec_zero, add_zero, sum_elim_eq_iff] at hf; exact hf.2
  refine ⟨lam 0, ?_, ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply, ← hx_eq (k + 1) le_rfl]; exact u.2.2
  · ext j i; by_cases hjk : j.val ≤ k
    · have hctrl := sys.controlAt_eq_mulVec_backwardLamAux h hQ hkN hrad hjk
      rw [controlAt_fin] at hctrl
      have hlam_succ : sys.backwardLamAux N s k u.1 (k - j.val) =
          sys.flow1 s (j.val + 1) *ᵥ lam 0 := by
        rw [show k - j.val = k + 1 - (j.val + 1) by omega]; exact hlam_eq (j.val + 1) (by omega)
      simp [jacobiLiftControl_apply, hjk, hctrl, hlam_succ]
    · simp [jacobiLiftControl_apply, hjk, u.2.1 j (by omega)]
/-- **Lemma 1 (Linear Equivalence)** (`\label{lemma: jacobi equation}`, lines 329--340):
explicit linear isomorphism between $\ker \Phi_{k+1}^3(s)$ and $\ker(\mathcal{J}_s^k|_{V_k})$. -/
def kerFlow3EquivRadical {sys : LQRSystem n} (h : sys.InvertibilityAssumption)
    (hQ : sys.IsSymmetricQ) {N : ℕ} (s : ℝ) {k : ℕ} (hk : k ≤ N) :
    LinearMap.ker (sys.flow3 s (k + 1)).mulVecLin ≃ₗ[ℝ] (sys.restrictedQuad N s k).radical :=
  LinearEquiv.ofBijective
    { toFun := fun lam0 ↦
        ⟨⟨sys.jacobiLiftControl N s k lam0.1,
            (sys.jacobiLiftControl_mem_constrainedSubspace_iff h s hk lam0.1).mpr lam0.2⟩,
          by
            rw [sys.mem_radical_restrictedQuad_iff hQ]; intro v hv
            have h2 := sys.two_mul_functionalBilin_jacobiLiftControl h hQ s hk lam0.1 v
            rw [hv.2, dotProduct_zero] at h2
            exact (mul_eq_zero.mp h2).resolve_left two_ne_zero⟩
      map_add' := fun x y ↦
        Subtype.ext (Subtype.ext (map_add (sys.jacobiLiftControl N s k) x.1 y.1))
      map_smul' := fun c x ↦
        Subtype.ext (Subtype.ext (map_smul (sys.jacobiLiftControl N s k) c x.1)) }
    ⟨fun x y hxy ↦ Subtype.ext <|
        sys.jacobiLiftControl_injective h s hk (congrArg (fun z ↦ z.1.1) hxy),
      fun u ↦ by
        obtain ⟨lam0, hker, hEq⟩ := sys.exists_jacobiLiftControl_of_mem_radical h hQ s hk u.2
        exact ⟨⟨lam0, hker⟩, Subtype.ext (Subtype.ext hEq)⟩⟩
/-- **Lemma 1 (Dimension equality)** (`\label{lemma: jacobi equation}`, line 339):
$\dim \ker (\mathcal{J}_s^k|_{V_k}) = \dim \ker \Phi_{k+1}^3(s)$. -/
theorem finrank_radical_restrictedQuad_eq_finrank_ker_flow3 {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N : ℕ} (s : ℝ) {k : ℕ} (hk : k ≤ N) :
    Module.finrank ℝ (sys.restrictedQuad N s k).radical =
      Module.finrank ℝ (LinearMap.ker (sys.flow3 s (k + 1)).mulVecLin) :=
  (sys.kerFlow3EquivRadical h hQ s hk).symm.finrank_eq
/-- **Remark 2** (lines 448--453): $\mathcal{J}_s^k|_{V_k}$ is degenerate iff $\det \Phi_{k+1}^3(s)
= 0$. -/
theorem restrictedQuad_degenerate_iff_det_flow3_eq_zero {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) {N : ℕ} (s : ℝ) {k : ℕ} (hk : k ≤ N) :
    (sys.restrictedQuad N s k).radical ≠ ⊥ ↔ (sys.flow3 s (k + 1)).det = 0 := by
  have hequiv := sys.kerFlow3EquivRadical h hQ s hk
  have hbot : (sys.restrictedQuad N s k).radical ≠ ⊥ ↔
      LinearMap.ker (sys.flow3 s (k + 1)).mulVecLin ≠ ⊥ := by
    simp only [Submodule.ne_bot_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, hne⟩
      refine ⟨(hequiv.symm ⟨u, hu⟩).1, (hequiv.symm ⟨u, hu⟩).2, fun h0 ↦ hne ?_⟩
      have h1 : hequiv.symm ⟨u, hu⟩ = 0 := Subtype.ext h0
      have h2 := congrArg hequiv h1
      rw [hequiv.apply_symm_apply, map_zero] at h2; exact congrArg Subtype.val h2
    · rintro ⟨lam0, hker, hne⟩
      refine ⟨(hequiv ⟨lam0, hker⟩).1, (hequiv ⟨lam0, hker⟩).2, fun h0 ↦ hne ?_⟩
      have h1 : hequiv ⟨lam0, hker⟩ = 0 := Subtype.ext h0
      have h2 := congrArg hequiv.symm h1
      rw [hequiv.symm_apply_apply, map_zero] at h2; exact congrArg Subtype.val h2
  rw [hbot, Submodule.ne_bot_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [LinearMap.mem_ker, mulVecLin_apply, and_comm]
/-- **Lemma 1 (Boundary value problem equivalence)**:
$\mathcal{J}_s$ is degenerate on $\ker E^{N+1}$ iff `(12)` with $x_0 = x_{N+1} = 0$ has a
non-trivial solution. -/
theorem restrictedQuad_degenerate_iff_exists_jacobiSolution {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (N : ℕ) (s : ℝ) :
    (sys.restrictedQuad N s N).radical ≠ ⊥ ↔
      ∃ x lam : ℕ → Fin n → ℝ,
        sys.IsJacobiSolution s x lam ∧ x 0 = 0 ∧ x (N + 1) = 0 ∧ lam 0 ≠ 0 := by
  rw [sys.restrictedQuad_degenerate_iff_det_flow3_eq_zero h hQ s le_rfl,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨lam0, hne, hmul⟩
    exact ⟨fun k ↦ sys.flow3 s k *ᵥ lam0, fun k ↦ sys.flow1 s k *ᵥ lam0,
      sys.isJacobiSolution_flow1_flow3 h s lam0, by simp, hmul, by simpa using hne⟩
  · rintro ⟨x, lam, hsol, hx0, hxN, hlam0⟩
    exact ⟨lam 0, hlam0, by rw [← hsol.x_eq_flow3_mulVec h hx0 (N + 1), hxN]⟩
/-- Algebraic relation $2 \mathcal{J}_s^k(u, v) = s (2 \mathcal{J}_1^k(u, v)) -
(s - 1) \sum_{i=0}^k \langle u_i, v_i \rangle$ (Section 2, line 322). -/
theorem two_mul_functionalBilin_eq_sub (sys : LQRSystem n) (N : ℕ) (s : ℝ) (k : ℕ)
    (u v : ControlSpace n N) :
    2 * sys.functionalBilin N s k u v =
      s * (2 * sys.functionalBilin N 1 k u v) -
        (s - 1) * ∑ i ∈ Finset.range (k + 1), dotProduct (controlAt u i) (controlAt v i) := by
  simp only [functionalBilin_apply]; ring
/-- Repaired eigenvalue characterization in Lemma 1 (lines 322--323 and 341--344): for $s \ne 0$,
$u \in \ker(\mathcal{J}_s^N|_{V_N})$ iff $2 \mathcal{J}_1^N(u, v) = \frac{s - 1}{s} \sum_{i=0}^N
\langle u_i, v_i \rangle$ for all $v \in V_N$. -/
theorem mem_radical_restrictedQuad_iff_eigenvalue_repaired {sys : LQRSystem n}
    (hQ : sys.IsSymmetricQ) {N : ℕ} {s : ℝ} (hs : s ≠ 0) (u : sys.constrainedSubspace N N) :
    u ∈ (sys.restrictedQuad N s N).radical ↔
      ∀ v ∈ sys.constrainedSubspace N N,
        2 * sys.functionalBilin N 1 N u.1 v =
          ((s - 1) / s) *
            ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u.1 i) (controlAt v i) := by
  rw [sys.mem_radical_restrictedQuad_iff hQ]; refine forall₂_congr fun v _ ↦ ?_
  have hrel := sys.two_mul_functionalBilin_eq_sub N s N u.1 v
  constructor
  · intro h0
    have h0' : 2 * sys.functionalBilin N s N u.1 v = 0 := by rw [h0, mul_zero]
    rw [h0'] at hrel
    have h1 : s * (2 * sys.functionalBilin N 1 N u.1 v) =
        (s - 1) * ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u.1 i) (controlAt v i) :=
      sub_eq_zero.mp hrel.symm
    calc 2 * sys.functionalBilin N 1 N u.1 v
        = s⁻¹ * (s * (2 * sys.functionalBilin N 1 N u.1 v)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      _ = ((s - 1) / s) *
            ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u.1 i) (controlAt v i) := by
            rw [h1, div_eq_mul_inv]; ring
  · intro heig
    have h2 : 2 * sys.functionalBilin N s N u.1 v = 0 := by
      rw [hrel, heig]
      have hsc : s * ((s - 1) / s) = s - 1 := mul_div_cancel₀ (s - 1) hs
      calc s * (((s - 1) / s) *
              ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u.1 i) (controlAt v i)) -
            (s - 1) * ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u.1 i) (controlAt v i)
          = (s * ((s - 1) / s) - (s - 1)) *
              ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u.1 i) (controlAt v i) := by ring
        _ = 0 := by rw [hsc, sub_self, zero_mul]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
/-- Corollary of `mem_radical_restrictedQuad_iff_eigenvalue_repaired`: for $s \ne 0$,
$\mathcal{J}_s^N|_{V_N}$ is degenerate iff $\frac{s - 1}{s}$ is an eigenvalue of $2
\mathcal{J}_1^N|_{V_N}$. -/
theorem radical_ne_bot_iff_eigenvalue_repaired {sys : LQRSystem n}
    (hQ : sys.IsSymmetricQ) {N : ℕ} {s : ℝ} (hs : s ≠ 0) :
    (sys.restrictedQuad N s N).radical ≠ ⊥ ↔
      ∃ u ∈ sys.constrainedSubspace N N, u ≠ 0 ∧
        ∀ v ∈ sys.constrainedSubspace N N,
          2 * sys.functionalBilin N 1 N u v =
            ((s - 1) / s) *
              ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u i) (controlAt v i) := by
  rw [Submodule.ne_bot_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu⟩, hrad, hne⟩
    exact ⟨u, hu, fun h0 ↦ hne (Subtype.ext h0),
      (sys.mem_radical_restrictedQuad_iff_eigenvalue_repaired hQ hs ⟨u, hu⟩).mp hrad⟩
  · rintro ⟨u, hu, hne, heig⟩
    exact ⟨⟨u, hu⟩,
      (sys.mem_radical_restrictedQuad_iff_eigenvalue_repaired hQ hs ⟨u, hu⟩).mpr heig,
      fun h0 ↦ hne (congrArg Subtype.val h0)⟩
end LQRSystem
/-- Counterexample to the literal $\frac{1 - s}{s}$ eigenvalue sign in the second sentence of
Lemma 1 (`jacobi_matrices.tex`, line 341): on $n = 1, N = 1$ with $A_k = 0, B_k = I_1, Q_k = I_1$
at $s = 2$, the system satisfies Assumption 1 and symmetric $Q$, and $\mathcal{J}_2^1|_{V_1}$ is
degenerate, yet $\frac{1 - s}{s} = -\frac{1}{2}$ is not an eigenvalue of $2 \mathcal{J}_1^1|_{V_1}$
(whose unique eigenvalue on $V_1$ is $\frac{s - 1}{s} = \frac{1}{2} > 0$). -/
theorem lemma1_eigenvalue_sign_counterexample :
    ∃ (sys : LQRSystem 1) (s : ℝ),
      sys.InvertibilityAssumption ∧ sys.IsSymmetricQ ∧ s ≠ 0 ∧
      (sys.restrictedQuad 1 s 1).radical ≠ ⊥ ∧
      ¬ (∃ u ∈ sys.constrainedSubspace 1 1, u ≠ 0 ∧
          ∀ v ∈ sys.constrainedSubspace 1 1,
            2 * sys.functionalBilin 1 1 1 u v =
              ((1 - s) / s) *
                ∑ i ∈ Finset.range 2,
                  dotProduct (LQRSystem.controlAt u i) (LQRSystem.controlAt v i)) := by
  let sys : LQRSystem 1 := { A := fun _ ↦ 0, B := fun _ ↦ 1, Q := fun _ ↦ 1 }
  have hinv : sys.InvertibilityAssumption :=
    sys.invertibilityAssumption_iff.mpr fun _ ↦ by simp [sys]
  have hQ : sys.IsSymmetricQ := sys.isSymmetricQ_iff.mpr fun _ ↦ isSymm_one
  have hc0 : ∀ w : LQRSystem.ControlSpace 1 1, LQRSystem.controlAt w 0 = w 0 :=
    fun w ↦ LQRSystem.controlAt_of_lt w (by decide)
  have hc1 : ∀ w : LQRSystem.ControlSpace 1 1, LQRSystem.controlAt w 1 = w 1 :=
    fun w ↦ LQRSystem.controlAt_of_lt w (by decide)
  have hep1 : ∀ w : LQRSystem.ControlSpace 1 1, sys.endpointMap 1 1 w = w 0 := fun w ↦ by
    rw [sys.endpointMap_succ 1 0 w, LQRSystem.endpointMap_zero, mulVec_zero, zero_add, hc0]
    simp [sys]
  have hep2 : ∀ w : LQRSystem.ControlSpace 1 1, sys.endpointMap 1 2 w = w 0 + w 1 := fun w ↦ by
    rw [sys.endpointMap_succ 1 1 w, hep1, LQRSystem.propagator_succ_right, hc1]; simp [sys]
  have hbilin : ∀ w z : LQRSystem.ControlSpace 1 1,
      2 * sys.functionalBilin 1 1 1 w z = w 1 0 * z 1 0 := by
    intro w z
    have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
    rw [LQRSystem.functionalBilin_apply, hIcc, Finset.sum_singleton, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hc0, hc1, hep1, sys, one_mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]; ring
  have hsum : ∀ w z : LQRSystem.ControlSpace 1 1,
      ∑ i ∈ Finset.range 2,
        dotProduct (LQRSystem.controlAt w i) (LQRSystem.controlAt z i) =
        w 0 0 * z 0 0 + w 1 0 * z 1 0 := by
    intro w z; rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hc0, hc1, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  refine ⟨sys, 2, hinv, hQ, two_ne_zero, ?_, ?_⟩
  · rw [sys.radical_ne_bot_iff_eigenvalue_repaired hQ two_ne_zero]
    let u : LQRSystem.ControlSpace 1 1 := fun j _ ↦ if j.val = 0 then 1 else -1
    have hu_mem : u ∈ sys.constrainedSubspace 1 1 := by
      refine ⟨fun j hj ↦ by omega, ?_⟩
      change sys.endpointMap 1 2 u = 0
      rw [hep2]; ext i; fin_cases i; change (1 : ℝ) + (-1 : ℝ) = 0; ring
    have hu_ne : u ≠ 0 := by
      intro h0; have h1 : (1 : ℝ) = 0 := congrFun (congrFun h0 0) 0; norm_num at h1
    refine ⟨u, hu_mem, hu_ne, fun v hv ↦ ?_⟩
    have hv_ker : v 1 0 = -v 0 0 := by
      have h0 : sys.endpointMap 1 2 v 0 = 0 := congrFun hv.2 0
      rw [hep2] at h0; change v 0 0 + v 1 0 = 0 at h0; linarith
    change 2 * sys.functionalBilin 1 1 1 u v =
      ((2 - 1) / 2) * ∑ i ∈ Finset.range 2,
        dotProduct (LQRSystem.controlAt u i) (LQRSystem.controlAt v i)
    rw [hbilin, hsum, hv_ker]
    change (-1 : ℝ) * -v 0 0 = (2 - 1) / 2 * (1 * v 0 0 + -1 * -v 0 0); ring
  · rintro ⟨u, hu, hu_ne, heig⟩
    have hu_ker : u 1 0 = -u 0 0 := by
      have h0 : sys.endpointMap 1 2 u 0 = 0 := congrFun hu.2 0
      rw [hep2] at h0; change u 0 0 + u 1 0 = 0 at h0; linarith
    have hu0_ne : u 0 0 ≠ 0 := by
      intro h0; apply hu_ne; ext j i; fin_cases i; fin_cases j
      · exact h0
      · change u 1 0 = 0; linarith
    have hself := heig u hu
    rw [hbilin, hsum, hu_ker] at hself
    exact hu0_ne (by nlinarith)
end
end Papers.arxiv_2212_07642
