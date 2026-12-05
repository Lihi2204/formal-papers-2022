module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Hua Guo, "Computing the extremal
   nonnegative solutions of the M-tensor equation with a nonnegative right side vector",
   arXiv:2210.15171, https://arxiv.org/abs/2210.15171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15171.Defs

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Existence and Monotone Jacobi Computability of Extremal Nonnegative Solutions

Formalization of tensor complementarity equivalence and existence/monotone-iteration theorems for
minimal and maximal nonnegative solutions of `contract A x = b` (`arXiv:2210.15171v1`):

1. **Tensor complementarity equivalence**: `tcpSolSet`, equality with the nonnegative solution
   set for `Z`-tensors when `b ≥ 0`, and sparsity minimality of `IsMinNonnegSol`.
2. **Minimal nonnegative solution (`thmmin`)**: positive-diagonal fixed-point iteration from `0`,
   monotone convergence to the least element of `Sg A b`, existence for nonsingular `M`-tensors,
   unique positive solvability for `b > 0`, and monotone dependence on `(A, b)`.
3. **Maximal nonnegative solution (`MMax`)**: Jacobi iteration from an upper positive initial point
   (even for arbitrary real `b`), antitone convergence to the greatest element of `Sl A b`,
   existence for nonsingular `M`-tensors when `b ≥ 0`, comparison with lower-bound initializations,
   monotone dependence on `(A, b)`, and convergence of positive-RHS solutions as `b^{(k)} ↓ b`.
-/

public section

open Filter Hypermatrix
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2210_15171

/-! ### Common contraction and convergence helpers -/

section Helpers

private lemma contract_zero_vec {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    (A : Hypermatrix m V ℝ) : contract A 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  ext i
  simp [contract_apply_succ]

private lemma tendsto_contract {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    (B : Hypermatrix m V ℝ) {x : ℕ → V → ℝ} {xStar : V → ℝ}
    (hlim : Tendsto x atTop (𝓝 xStar)) (i : V) :
    Tendsto (fun k ↦ contract B (x k) i) atTop (𝓝 (contract B xStar i)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [contract_apply_succ]
  refine tendsto_finsetSum _ fun t _ ↦ tendsto_const_nhds.mul
    (tendsto_finsetProd _ fun l _ ↦
      (continuous_apply (t l)).continuousAt.tendsto.comp hlim)

private lemma tendsto_mulVec_powVec {m : ℕ} {V : Type*} [Fintype V]
    (P : Matrix V V ℝ) {x : ℕ → V → ℝ} {xStar : V → ℝ}
    (hlim : Tendsto x atTop (𝓝 xStar)) (i : V) :
    Tendsto (fun k ↦ (P *ᵥ powVec (m - 1) (x k)) i) atTop
      (𝓝 ((P *ᵥ powVec (m - 1) xStar) i)) := by
  simp only [Matrix.mulVec, dotProduct, powVec_apply]
  refine tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_
  exact ((continuous_apply j).continuousAt.tendsto.comp hlim).pow (m - 1)

end Helpers

/-! ### Section 1: Tensor complementarity problem (TCP) equivalence -/

section TCP

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Solution set of the tensor complementarity problem:
`x ≥ 0`, `𝒜 x^{m-1} ≥ b`, and `x ⬝ᵥ (𝒜 x^{m-1} - b) = 0`. -/
def tcpSolSet (A : Hypermatrix m V ℝ) (b : V → ℝ) : Set (V → ℝ) :=
  {x | x ∈ nonnegOrthant V ∧ (∀ i, b i ≤ contract A x i) ∧ x ⬝ᵥ (contract A x - b) = 0}

theorem tcpSolSet_def (A : Hypermatrix m V ℝ) (b : V → ℝ) :
    tcpSolSet A b =
      {x | x ∈ nonnegOrthant V ∧ (∀ i, b i ≤ contract A x i) ∧
        x ⬝ᵥ (contract A x - b) = 0} := by rfl

@[simp, grind =]
theorem mem_tcpSolSet_iff (A : Hypermatrix m V ℝ) (b x : V → ℝ) :
    x ∈ tcpSolSet A b ↔
      x ∈ nonnegOrthant V ∧ (∀ i, b i ≤ contract A x i) ∧
        x ⬝ᵥ (contract A x - b) = 0 := by rfl

/-- When `A` is a `Z`-tensor (`2 ≤ m`) and `b ≥ 0`, the TCP solution set coincides with the set of
all nonnegative solutions of `contract A x = b`. -/
theorem tcpSolSet_eq_solSet_of_isZTensor (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {b : V → ℝ} (hb : b ∈ nonnegOrthant V) :
    tcpSolSet A b = {x | x ∈ nonnegOrthant V ∧ contract A x = b} := by
  ext x
  rw [mem_tcpSolSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_nn, hge, hdot⟩
    refine ⟨hx_nn, funext fun i ↦ ?_⟩
    have hterms : ∀ j ∈ (Finset.univ : Finset V), 0 ≤ x j * (contract A x j - b j) :=
      fun j _ ↦ mul_nonneg (hx_nn j) (sub_nonneg.mpr (hge j))
    have hsum : ∑ j : V, x j * (contract A x j - b j) = 0 := by
      simpa [dotProduct, Pi.sub_apply] using hdot
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp heach with hxi0 | hdiff0
    · have hcon_nonpos : contract A x i ≤ 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [contract_apply_succ]
        refine Finset.sum_nonpos fun t _ ↦ ?_
        by_cases ht : t = fun _ ↦ i
        · have hprod0 : ∏ l : Fin (k + 1), x (t l) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) (by simp [ht, hxi0])
          rw [hprod0, mul_zero]
        · obtain ⟨l, hl⟩ := Function.ne_iff.mp ht
          have hoff : A (Fin.cons i t) ≤ 0 :=
            hA.offDiag_nonpos (j := 0) (k := l.succ) (by simpa using Ne.symm hl)
          exact mul_nonpos_of_nonpos_of_nonneg hoff (Finset.prod_nonneg fun s _ ↦ hx_nn (t s))
      linarith [hb i, hge i]
    · exact sub_eq_zero.mp hdiff0
  · rintro ⟨hx_nn, hcon⟩
    refine ⟨hx_nn, fun i ↦ (congrFun hcon i).ge, ?_⟩
    rw [hcon, sub_self, dotProduct_zero]

/-- Any minimal nonnegative solution of `contract A x = b` (`A` a `Z`-tensor, `2 ≤ m`, `b ≥ 0`) is
componentwise minimal and sparsest among all TCP solutions. -/
theorem IsMinNonnegSol.sparsest_tcp (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {b xMin : V → ℝ} (hb : b ∈ nonnegOrthant V) (hx : IsMinNonnegSol A b xMin)
    {y : V → ℝ} (hy : y ∈ tcpSolSet A b) :
    (∀ i, xMin i ≤ y i) ∧
      (Finset.univ.filter fun i ↦ xMin i ≠ 0).card ≤
        (Finset.univ.filter fun i ↦ y i ≠ 0).card := by
  classical
  rw [tcpSolSet_eq_solSet_of_isZTensor hm hA hb, Set.mem_ofPred_eq] at hy
  have hx' := (isMinNonnegSol_iff A b xMin).mp hx
  have hle : ∀ i, xMin i ≤ y i := hx'.2.2 y hy.1 hy.2
  refine ⟨hle, Finset.card_le_card fun i hi ↦ ?_⟩
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun hy0 ↦ hi.2 ?_⟩
  exact le_antisymm ((hle i).trans_eq hy0) (hx'.1 i)

end TCP

/-! ### Section 2: Minimal nonnegative solution via positive-diagonal iteration -/

section MinNonnegSol

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- For any diagonal vector `d`, `splitTensor m A (diagonal d - M(𝒜)) = diagonalTensor m d - 𝒜`. -/
theorem splitTensor_diagonal_eq_sub (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (d : V → ℝ) :
    splitTensor m A (Matrix.diagonal d - A.majorizationMatrix) = diagonalTensor m d - A := by
  classical
  rw [splitTensor_def, levelOneOff_def, levelOneDiag_def]
  ext idx
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  simp only [Pi.add_apply, Pi.sub_apply, diagonalTensor_apply_of_pos h0]
  have hmaj_pos (M : Matrix V V ℝ)
      (ht : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) :
      ofMajorizationMatrix m M idx = M (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) := by
    rw [ofMajorizationMatrix_apply]; split_ifs; rfl
  have hmaj_neg (M : Matrix V V ℝ)
      (ht : ¬ ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) :
      ofMajorizationMatrix m M idx = 0 := by
    rw [ofMajorizationMatrix_apply]; split_ifs; rfl
  by_cases htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k
  · rw [hmaj_pos _ htail, hmaj_pos _ htail, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases heq : ∀ j : Fin m, idx j = idx ⟨0, h0⟩
    · have h01 : idx ⟨0, h0⟩ = idx ⟨1, h1⟩ := (heq ⟨1, h1⟩).symm
      split_ifs
      ring
    · have h01 : idx ⟨0, h0⟩ ≠ idx ⟨1, h1⟩ := fun h ↦ heq fun j ↦ by
        by_cases hj0 : (j : ℕ) = 0
        · exact congrArg idx (Fin.ext hj0)
        · exact (htail j ⟨1, h1⟩ hj0 Nat.one_ne_zero).trans h.symm
      split_ifs with ha
      · exact absurd ha h01
      · ring
  · have hnot : ¬ ∀ j : Fin m, idx j = idx ⟨0, h0⟩ := fun heq ↦
      htail fun j k _ _ ↦ (heq j).trans (heq k).symm
    rw [hmaj_neg _ htail, hmaj_neg _ htail]
    split_ifs
    ring

/-- Monotone positive-diagonal fixed-point iteration from `x₀ = 0` converges to the least element
of `Sg A b`, which is the minimal nonnegative solution of `contract A x = b`. -/
theorem thmmin_iter (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {b : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hSg : (Sg A b).Nonempty) {d : V → ℝ}
    (hd_pos : ∀ i, 0 < d i) (hd_ge : ∀ i, A (fun _ ↦ i) ≤ d i) :
    let P := Matrix.diagonal d
    let Q := P - A.majorizationMatrix
    let x := splitIter m A P Q b 0
    (∀ k, x k ∈ nonnegOrthant V) ∧
      (∀ k i, x k i ≤ x (k + 1) i) ∧
      (∀ y ∈ Sg A b, ∀ k i, x k i ≤ y i) ∧
      ∃ xMin, Tendsto x atTop (𝓝 xMin) ∧ IsMinNonnegSol A b xMin ∧
        ∀ y ∈ Sg A b, ∀ i, xMin i ≤ y i := by
  intro P Q x
  have hPQ : IsLevelTwoSplitting A P Q := isLevelTwoSplitting_diagonal hm hA hd_pos hd_ge
  obtain ⟨hPQ_eq, hP_M, hQ_nn⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hL_nn : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ_nn
  have hx_nn : ∀ k, x k ∈ nonnegOrthant V := by
    intro k
    induction k with
    | zero =>
      rw [show x 0 = 0 from splitIter_zero m A P Q b 0]
      exact fun _ ↦ le_rfl
    | succ k ih =>
      rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b 0 k]
      exact splitStep_nonneg_of_nonneg hm hA hPQ hb ih
  have harg : ∀ k i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (x k) + b)) i := fun k i ↦
    hP_M.isEntrywiseNonneg_inv.mulVec_nonneg
      (fun j ↦ add_nonneg (contract_nonneg hL_nn (hx_nn k) j) (hb j)) i
  have hx_mono : ∀ k i, x k i ≤ x (k + 1) i := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [show x 0 = 0 from splitIter_zero m A P Q b 0]
      exact hx_nn 1 i
    | succ k ih =>
      rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b 0 k,
        show x (k + 2) = splitStep m A P Q b (x (k + 1)) from splitIter_succ m A P Q b 0 (k + 1)]
      exact splitStep_mono_vec hm hA hPQ (hx_nn k) ih (harg k)
  have hx_le_Sg : ∀ y ∈ Sg A b, ∀ k i, x k i ≤ y i := by
    intro y hy k
    have hy_mem := (mem_Sg_iff A b y).mp hy
    induction k with
    | zero =>
      intro i
      rw [show x 0 = 0 from splitIter_zero m A P Q b 0]
      exact hy_mem.1 i
    | succ k ih =>
      refine le_of_mulVec_powVec_le hm hP_M (hx_nn (k + 1)) hy_mem.1 fun i ↦ ?_
      rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b 0 k,
        mulVec_powVec_splitStep hm hP_M (harg k), Pi.add_apply,
        ← contract_add_splitTensor hm hPQ_eq y, Pi.add_apply, add_comm (contract A y i)]
      exact add_le_add (contract_mono_vec hL_nn (hx_nn k) ih i) (hy_mem.2 i)
  obtain ⟨y₀, hy₀⟩ := hSg
  have hmono_coord : ∀ i : V, Monotone (fun k ↦ x k i) := fun i ↦
    monotone_nat_of_le_succ fun k ↦ hx_mono k i
  have hbdd_coord : ∀ i : V, BddAbove (Set.range (fun k ↦ x k i)) := fun i ↦
    ⟨y₀ i, fun _ ⟨k, hk⟩ ↦ hk ▸ hx_le_Sg y₀ hy₀ k i⟩
  let xMin : V → ℝ := fun i ↦ ⨆ k : ℕ, x k i
  have hlim : Tendsto x atTop (𝓝 xMin) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (hmono_coord i) (hbdd_coord i)
  have hxMin_nn : xMin ∈ nonnegOrthant V := fun i ↦
    (hx_nn 0 i).trans (le_ciSup (hbdd_coord i) 0)
  have hxMin_le : ∀ y ∈ Sg A b, ∀ i, xMin i ≤ y i := fun y hy i ↦
    le_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k ↦ hx_le_Sg y hy k i)
  have hxMin_sol : contract A xMin = b := by
    ext i
    have hlhs : Tendsto (fun k ↦ (P *ᵥ powVec (m - 1) (x (k + 1))) i) atTop
        (𝓝 ((P *ᵥ powVec (m - 1) xMin) i)) :=
      tendsto_mulVec_powVec P ((tendsto_add_atTop_iff_nat 1).mpr hlim) i
    have hrhs : Tendsto (fun k ↦ contract (splitTensor m A Q) (x k) i + b i) atTop
        (𝓝 (contract (splitTensor m A Q) xMin i + b i)) :=
      (tendsto_contract hm (splitTensor m A Q) hlim i).add tendsto_const_nhds
    have heq_seq : (fun k ↦ (P *ᵥ powVec (m - 1) (x (k + 1))) i) =
        fun k ↦ contract (splitTensor m A Q) (x k) i + b i := funext fun k ↦ by
      rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b 0 k,
        mulVec_powVec_splitStep hm hP_M (harg k), Pi.add_apply]
    rw [heq_seq] at hlhs
    have hlim_eq := tendsto_nhds_unique hlhs hrhs
    have hsplit_eq := congrFun (contract_add_splitTensor hm hPQ_eq xMin) i
    rw [Pi.add_apply] at hsplit_eq
    linarith
  have hxMin_Sg : xMin ∈ Sg A b :=
    (mem_Sg_iff A b xMin).mpr ⟨hxMin_nn, fun i ↦ (congrFun hxMin_sol i).ge⟩
  exact ⟨hx_nn, hx_mono, hx_le_Sg,
    ⟨xMin, hlim, isMinNonnegSol_of_least_Sg hxMin_Sg hxMin_sol hxMin_le, hxMin_le⟩⟩

omit [DecidableEq V] in
/-- If `A` is a `Z`-tensor (`2 ≤ m`), `b ≥ 0`, and `Sg A b` is nonempty, then `Sg A b` has a
least element, which is the minimal nonnegative solution of `contract A x = b`. -/
theorem thmmin (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {b : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hSg : (Sg A b).Nonempty) :
    ∃ xMin, xMin ∈ Sg A b ∧ IsMinNonnegSol A b xMin ∧ ∀ y ∈ Sg A b, ∀ i, xMin i ≤ y i := by
  classical
  let d : V → ℝ := fun i ↦ max (A fun _ ↦ i) 1
  have hd_pos : ∀ i, 0 < d i := fun i ↦ zero_lt_one.trans_le (le_max_right _ _)
  have hd_ge : ∀ i, A (fun _ ↦ i) ≤ d i := fun i ↦ le_max_left _ _
  obtain ⟨_, _, _, xMin, _, hxMin_sol, hxMin_le⟩ :=
    thmmin_iter hm hA hb hSg hd_pos hd_ge
  have hxMin_mem : xMin ∈ Sg A b :=
    (mem_Sg_iff A b xMin).mpr
      ⟨(isMinNonnegSol_iff A b xMin).mp hxMin_sol |>.1,
        fun i ↦ (congrFun ((isMinNonnegSol_iff A b xMin).mp hxMin_sol).2.1 i).ge⟩
  exact ⟨xMin, hxMin_mem, hxMin_sol, hxMin_le⟩

/-- Every nonsingular `M`-tensor equation `contract A x = b` (`2 ≤ m`) with `b ≥ 0` admits a
minimal nonnegative solution. -/
theorem exists_isMinNonnegSol_of_isNonsingularMTensor (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) {b : V → ℝ} (hb : b ∈ nonnegOrthant V) :
    ∃ xMin, IsMinNonnegSol A b xMin := by
  obtain ⟨u, hu_pos, _, hu_ge⟩ := hA.exists_pos_contract_pos_ge hm b
  have hSg : (Sg A b).Nonempty :=
    ⟨u, (mem_Sg_iff A b u).mpr ⟨posOrthant_subset_nonnegOrthant V hu_pos, hu_ge⟩⟩
  obtain ⟨xMin, _, hxMin, _⟩ := thmmin hm hA.isZTensor hb hSg
  exact ⟨xMin, hxMin⟩

/-- For a nonsingular `M`-tensor `A` (`2 ≤ m`) and `b > 0`, the unique positive solution of
`contract A x = b` is the unique nonnegative solution (proved via `thmmin_iter`). -/
theorem unique_nonneg_solution_of_pos_via_thmmin (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) {b : V → ℝ} (hb : b ∈ posOrthant V) :
    (∃! x, x ∈ nonnegOrthant V ∧ contract A x = b) ∧
      ∀ x, x ∈ nonnegOrthant V ∧ contract A x = b → x ∈ posOrthant V := by
  have hb_nn : b ∈ nonnegOrthant V := posOrthant_subset_nonnegOrthant V hb
  obtain ⟨u, hu_pos, _, hu_ge⟩ := hA.exists_pos_contract_pos_ge hm b
  have hSg : (Sg A b).Nonempty :=
    ⟨u, (mem_Sg_iff A b u).mpr ⟨posOrthant_subset_nonnegOrthant V hu_pos, hu_ge⟩⟩
  let d : V → ℝ := fun i ↦ max (A fun _ ↦ i) 1
  have hd_pos : ∀ i, 0 < d i := fun i ↦ zero_lt_one.trans_le (le_max_right _ _)
  have hd_ge : ∀ i, A (fun _ ↦ i) ≤ d i := fun i ↦ le_max_left _ _
  obtain ⟨_, hx_mono, _, xMin, hlim, hxMin_sol, _⟩ :=
    thmmin_iter hm hA.isZTensor hb_nn hSg hd_pos hd_ge
  let P := Matrix.diagonal d
  let Q := P - A.majorizationMatrix
  let x := splitIter m A P Q b 0
  have hxMin_pos : xMin ∈ posOrthant V := by
    intro i
    have hx1_pos : 0 < x 1 i := by
      have hx1_eq : x 1 i = (b i / d i) ^ (((m - 1 : ℕ) : ℝ)⁻¹) := by
        rw [show x 1 = splitStep m A P Q b (x 0) from splitIter_succ m A P Q b 0 0,
          show x 0 = 0 from splitIter_zero m A P Q b 0, splitStep_apply,
          contract_zero_vec hm (splitTensor m A Q), zero_add,
          diagonal_inv_mulVec (fun j ↦ (hd_pos j).ne')]
      rw [hx1_eq]
      exact Real.rpow_pos_of_pos (div_pos (hb i) (hd_pos i)) _
    have hx1_le : x 1 i ≤ xMin i :=
      ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
        (eventually_atTop.mpr ⟨1, fun k hk ↦ by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
          dsimp only [Function.comp_apply]
          clear hx1_pos hk
          induction r with
          | zero => exact le_rfl
          | succ r ih => exact ih.trans (hx_mono (r + 1) i)⟩)
    exact lt_of_lt_of_le hx1_pos hx1_le
  have hxMin' := (isMinNonnegSol_iff A b xMin).mp hxMin_sol
  have hall_pos : ∀ y, y ∈ nonnegOrthant V ∧ contract A y = b → y ∈ posOrthant V := by
    rintro y ⟨hy_nn, hy_eq⟩ i
    exact lt_of_lt_of_le (hxMin_pos i) (hxMin'.2.2 y hy_nn hy_eq i)
  refine ⟨⟨xMin, ⟨hxMin'.1, hxMin'.2.1⟩, fun y ⟨hy_nn, hy_eq⟩ ↦ ?_⟩, hall_pos⟩
  exact hA.isZTensor.eq_of_contract_eq_of_pos hm hy_nn hxMin'.1
    (hy_eq.trans hxMin'.2.1.symm) fun i ↦ by rw [congrFun hxMin'.2.1 i]; exact hb i

omit [DecidableEq V] in
/-- Decreasing `b` (staying nonnegative) or increasing entries of `A` (staying a `Z`-tensor)
preserves existence of the minimal nonnegative solution and cannot increase it. -/
theorem minNonnegSol_mono_change (hm : 2 ≤ m) {A A' : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    (hA' : A'.IsZTensor) {b b' : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hb' : b' ∈ nonnegOrthant V) (hSg : (Sg A b).Nonempty) (hb_le : ∀ i, b' i ≤ b i)
    (hA_le : ∀ idx, A idx ≤ A' idx) :
    ∃ xMin xMin', IsMinNonnegSol A b xMin ∧ IsMinNonnegSol A' b' xMin' ∧
      ∀ i, xMin' i ≤ xMin i := by
  have hsub : Sg A b ⊆ Sg A' b' := by
    intro x hx
    rw [mem_Sg_iff] at hx ⊢
    exact ⟨hx.1, fun i ↦ (hb_le i).trans ((hx.2 i).trans (contract_mono hA_le hx.1 i))⟩
  obtain ⟨y, hy⟩ := hSg
  obtain ⟨xMin, hxMin_mem, hxMin, _⟩ := thmmin hm hA hb ⟨y, hy⟩
  obtain ⟨xMin', _, hxMin', hxMin'_least⟩ := thmmin hm hA' hb' ⟨y, hsub hy⟩
  exact ⟨xMin, xMin', hxMin, hxMin', hxMin'_least xMin (hsub hxMin_mem)⟩

end MinNonnegSol

/-! ### Section 3: Maximal nonnegative solution via Jacobi iteration -/

section MaxNonnegSol

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Antitone Jacobi iteration from an upper positive initial vector `x₀ > 0` satisfying
`contract A x₀ > 0` and `b ≤ contract A x₀` converges to the greatest element of `Sl A b`, which is
the maximal nonnegative solution of `contract A x = b` (for arbitrary `b : V → ℝ`). -/
theorem MMax_iter (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor)
    {b x₀ : V → ℝ} (hSl : (Sl A b).Nonempty) (hx₀ : x₀ ∈ posOrthant V)
    (hAx₀_pos : ∀ i, 0 < contract A x₀ i) (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i) :
    let D := diagMatrix A
    let Q := D - A.majorizationMatrix
    let x := splitIter m A D Q b x₀
    (∀ k i, 0 ≤ (D⁻¹ *ᵥ (contract (splitTensor m A Q) (x k) + b)) i) ∧
      (∀ k, x k ∈ nonnegOrthant V) ∧
      (∀ y ∈ Sl A b, ∀ k i, y i ≤ x k i) ∧
      (∀ k i, x (k + 1) i ≤ x k i) ∧
      ∃ xMax, Tendsto x atTop (𝓝 xMax) ∧ IsMaxNonnegSol A b xMax ∧
        ∀ y ∈ Sl A b, ∀ i, y i ≤ xMax i := by
  intro D Q x
  have hD_eq : D = Matrix.diagonal fun i ↦ A fun _ ↦ i := diagMatrix_def A
  have hDQ : IsLevelTwoSplitting A D Q := by
    rw [show Q = D - A.majorizationMatrix from rfl, hD_eq]
    exact isLevelTwoSplitting_diagonal hm hA.isZTensor (hA.diag_pos hm) fun _ ↦ le_rfl
  obtain ⟨hDQ_eq, hD_M, hQ_nn⟩ := (isLevelTwoSplitting_iff A D Q).mp hDQ
  have hL_nn : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA.isZTensor hQ_nn
  have hD_nn : D.IsEntrywiseNonneg := by
    intro i j
    dsimp only [D]
    rw [diagMatrix_apply]
    split_ifs
    · exact (hA.diag_pos hm i).le
    · exact le_rfl
  have hstep : ∀ k, x k ∈ nonnegOrthant V ∧ (∀ y ∈ Sl A b, ∀ i, y i ≤ x k i) ∧
      ∀ i, contract (splitTensor m A Q) (x k) i + b i ≤ (D *ᵥ powVec (m - 1) (x k)) i := by
    intro k
    induction k with
    | zero =>
      have hx0_eq : x 0 = x₀ := splitIter_zero m A D Q b x₀
      refine ⟨?_, ?_, ?_⟩
      · rw [hx0_eq]; exact posOrthant_subset_nonnegOrthant V hx₀
      · intro y hy i
        have hy_mem := (mem_Sl_iff A b y).mp hy
        rw [hx0_eq]
        exact hA.isZTensor.le_of_contract_le_of_pos hm hy_mem.1 hx₀
          (fun j ↦ (hy_mem.2 j).trans (hAx₀_ge j)) hAx₀_pos i
      · intro i
        rw [hx0_eq, ← contract_add_splitTensor hm hDQ_eq x₀, Pi.add_apply, add_comm]
        exact add_le_add_left (hAx₀_ge i) _
    | succ k ih =>
      rcases ih with ⟨hxk_nn, hxk_ge, hxk_ub⟩
      obtain ⟨y₀, hy₀⟩ := hSl
      have hy₀_mem := (mem_Sl_iff A b y₀).mp hy₀
      have harg_k : ∀ i, 0 ≤ (D⁻¹ *ᵥ (contract (splitTensor m A Q) (x k) + b)) i := fun i ↦ by
        refine hD_M.isEntrywiseNonneg_inv.mulVec_nonneg (fun j ↦ ?_) i
        have hDy0 : 0 ≤ (D *ᵥ powVec (m - 1) y₀) j :=
          hD_nn.mulVec_nonneg (fun r ↦ pow_nonneg (hy₀_mem.1 r) _) j
        rw [← contract_add_splitTensor hm hDQ_eq y₀, Pi.add_apply] at hDy0
        have hle_y0 : 0 ≤ b j + contract (splitTensor m A Q) y₀ j := by
          linarith [hy₀_mem.2 j]
        have hle_xk : b j + contract (splitTensor m A Q) y₀ j ≤
            contract (splitTensor m A Q) (x k) j + b j := by
          linarith [contract_mono_vec hL_nn hy₀_mem.1 (hxk_ge y₀ hy₀) j]
        exact hle_y0.trans hle_xk
      have hxk1_eq : x (k + 1) = splitStep m A D Q b (x k) := splitIter_succ m A D Q b x₀ k
      have hxk1_nn : x (k + 1) ∈ nonnegOrthant V := by
        rw [hxk1_eq]; exact splitStep_nonneg harg_k
      have hmul_xk1 : D *ᵥ powVec (m - 1) (x (k + 1)) = contract (splitTensor m A Q) (x k) + b := by
        rw [hxk1_eq]; exact mulVec_powVec_splitStep hm hD_M harg_k
      have hxk1_ge : ∀ y ∈ Sl A b, ∀ i, y i ≤ x (k + 1) i := fun y hy ↦ by
        have hy_mem := (mem_Sl_iff A b y).mp hy
        refine le_of_mulVec_powVec_le hm hD_M hy_mem.1 hxk1_nn fun i ↦ ?_
        rw [← contract_add_splitTensor hm hDQ_eq y, hmul_xk1, Pi.add_apply, Pi.add_apply]
        linarith [hy_mem.2 i, contract_mono_vec hL_nn hy_mem.1 (hxk_ge y hy) i]
      have hxk1_le_xk : ∀ i, x (k + 1) i ≤ x k i :=
        le_of_mulVec_powVec_le hm hD_M hxk1_nn hxk_nn fun i ↦ by
          rw [hmul_xk1, Pi.add_apply]; exact hxk_ub i
      have hxk1_ub : ∀ i, contract (splitTensor m A Q) (x (k + 1)) i + b i ≤
          (D *ᵥ powVec (m - 1) (x (k + 1))) i := fun i ↦ by
        rw [hmul_xk1, Pi.add_apply]
        exact add_le_add (contract_mono_vec hL_nn hxk1_nn hxk1_le_xk i) le_rfl
      exact ⟨hxk1_nn, hxk1_ge, hxk1_ub⟩
  have hx_nn : ∀ k, x k ∈ nonnegOrthant V := fun k ↦ (hstep k).1
  have hx_ge_Sl : ∀ y ∈ Sl A b, ∀ k i, y i ≤ x k i := fun y hy k i ↦ (hstep k).2.1 y hy i
  have harg : ∀ k i, 0 ≤ (D⁻¹ *ᵥ (contract (splitTensor m A Q) (x k) + b)) i := fun k i ↦ by
    obtain ⟨y₀, hy₀⟩ := hSl
    have hy₀_mem := (mem_Sl_iff A b y₀).mp hy₀
    refine hD_M.isEntrywiseNonneg_inv.mulVec_nonneg (fun j ↦ ?_) i
    have hDy0 : 0 ≤ (D *ᵥ powVec (m - 1) y₀) j :=
      hD_nn.mulVec_nonneg (fun r ↦ pow_nonneg (hy₀_mem.1 r) _) j
    rw [← contract_add_splitTensor hm hDQ_eq y₀, Pi.add_apply] at hDy0
    rw [Pi.add_apply]
    linarith [hy₀_mem.2 j, contract_mono_vec hL_nn hy₀_mem.1 (hx_ge_Sl y₀ hy₀ k) j]
  have hx_anti : ∀ k i, x (k + 1) i ≤ x k i := fun k ↦
    le_of_mulVec_powVec_le hm hD_M (hx_nn (k + 1)) (hx_nn k) fun i ↦ by
      rw [show x (k + 1) = splitStep m A D Q b (x k) from splitIter_succ m A D Q b x₀ k,
        mulVec_powVec_splitStep hm hD_M (harg k), Pi.add_apply]
      exact (hstep k).2.2 i
  obtain ⟨y₀, hy₀⟩ := hSl
  have hanti_coord : ∀ i : V, Antitone (fun k ↦ x k i) := fun i ↦
    antitone_nat_of_succ_le fun k ↦ hx_anti k i
  have hbdd_coord : ∀ i : V, BddBelow (Set.range (fun k ↦ x k i)) := fun i ↦
    ⟨y₀ i, fun _ ⟨k, hk⟩ ↦ hk ▸ hx_ge_Sl y₀ hy₀ k i⟩
  let xMax : V → ℝ := fun i ↦ ⨅ k : ℕ, x k i
  have hlim : Tendsto x atTop (𝓝 xMax) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf (hanti_coord i) (hbdd_coord i)
  have hxMax_nn : xMax ∈ nonnegOrthant V := fun i ↦ le_ciInf fun k ↦ hx_nn k i
  have hxMax_ge : ∀ y ∈ Sl A b, ∀ i, y i ≤ xMax i := fun y hy i ↦
    le_ciInf fun k ↦ hx_ge_Sl y hy k i
  have hxMax_sol : contract A xMax = b := by
    ext i
    have hlhs : Tendsto (fun k ↦ (D *ᵥ powVec (m - 1) (x (k + 1))) i) atTop
        (𝓝 ((D *ᵥ powVec (m - 1) xMax) i)) :=
      tendsto_mulVec_powVec D ((tendsto_add_atTop_iff_nat 1).mpr hlim) i
    have hrhs : Tendsto (fun k ↦ contract (splitTensor m A Q) (x k) i + b i) atTop
        (𝓝 (contract (splitTensor m A Q) xMax i + b i)) :=
      (tendsto_contract hm (splitTensor m A Q) hlim i).add tendsto_const_nhds
    have heq_seq : (fun k ↦ (D *ᵥ powVec (m - 1) (x (k + 1))) i) =
        fun k ↦ contract (splitTensor m A Q) (x k) i + b i := funext fun k ↦ by
      rw [show x (k + 1) = splitStep m A D Q b (x k) from splitIter_succ m A D Q b x₀ k,
        mulVec_powVec_splitStep hm hD_M (harg k), Pi.add_apply]
    rw [heq_seq] at hlhs
    have hlim_eq := tendsto_nhds_unique hlhs hrhs
    have hsplit_eq := congrFun (contract_add_splitTensor hm hDQ_eq xMax) i
    rw [Pi.add_apply] at hsplit_eq
    linarith
  have hxMax_Sl : xMax ∈ Sl A b :=
    (mem_Sl_iff A b xMax).mpr ⟨hxMax_nn, fun i ↦ (congrFun hxMax_sol i).le⟩
  exact ⟨harg, hx_nn, hx_ge_Sl, hx_anti,
    ⟨xMax, hlim, isMaxNonnegSol_of_greatest_Sl hxMax_Sl hxMax_sol hxMax_ge, hxMax_ge⟩⟩

/-- For any `bHat > 0` with `b ≤ bHat`, the unique positive solution `x₀` of
`contract A x₀ = bHat` satisfies `x₀ > 0`, `contract A x₀ > 0`, and `b ≤ contract A x₀`. -/
theorem exists_init_upper_of_isNonsingularMTensor (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) {b bHat : V → ℝ} (hbHat : bHat ∈ posOrthant V)
    (hble : ∀ i, b i ≤ bHat i) :
    ∃! x₀ : V → ℝ, x₀ ∈ posOrthant V ∧ contract A x₀ = bHat ∧
      (∀ i, 0 < contract A x₀ i) ∧ ∀ i, b i ≤ contract A x₀ i := by
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_eq⟩, huniq⟩ := hA.existsUnique_pos_solution_of_pos hm hbHat
  refine ⟨x₀, ⟨hx₀_pos, hx₀_eq, fun i ↦ by rw [congrFun hx₀_eq i]; exact hbHat i,
    fun i ↦ by rw [congrFun hx₀_eq i]; exact hble i⟩, fun y ⟨hy_pos, hy_eq, _, _⟩ ↦ ?_⟩
  exact huniq y ⟨hy_pos, hy_eq⟩

/-- If `A` is a nonsingular `M`-tensor (`2 ≤ m`) and `Sl A b` is nonempty, then `Sl A b` has a
greatest element, which is the maximal nonnegative solution of `contract A x = b`. -/
theorem MMax (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {b : V → ℝ}
    (hSl : (Sl A b).Nonempty) :
    ∃ xMax, xMax ∈ Sl A b ∧ IsMaxNonnegSol A b xMax ∧ ∀ y ∈ Sl A b, ∀ i, y i ≤ xMax i := by
  let bHat : V → ℝ := fun i ↦ max (b i) 1
  have hbHat : bHat ∈ posOrthant V := fun i ↦ zero_lt_one.trans_le (le_max_right _ _)
  have hble : ∀ i, b i ≤ bHat i := fun i ↦ le_max_left _ _
  obtain ⟨x₀, ⟨hx₀_pos, _, hAx₀_pos, hAx₀_ge⟩, _⟩ :=
    exists_init_upper_of_isNonsingularMTensor hm hA hbHat hble
  obtain ⟨_, _, _, _, xMax, _, hxMax_sol, hxMax_ge⟩ :=
    MMax_iter hm hA hSl hx₀_pos hAx₀_pos hAx₀_ge
  have hxMax_mem : xMax ∈ Sl A b :=
    (mem_Sl_iff A b xMax).mpr
      ⟨(isMaxNonnegSol_iff A b xMax).mp hxMax_sol |>.1,
        fun i ↦ (congrFun ((isMaxNonnegSol_iff A b xMax).mp hxMax_sol).2.1 i).le⟩
  exact ⟨xMax, hxMax_mem, hxMax_sol, hxMax_ge⟩

/-- Every nonsingular `M`-tensor equation `contract A x = b` (`2 ≤ m`) with `b ≥ 0` admits a
maximal nonnegative solution. -/
theorem exists_isMaxNonnegSol_of_isNonsingularMTensor (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) {b : V → ℝ} (hb : b ∈ nonnegOrthant V) :
    ∃ xMax, IsMaxNonnegSol A b xMax := by
  have hSl : (Sl A b).Nonempty := ⟨0, (mem_Sl_iff A b 0).mpr ⟨fun _ ↦ le_rfl, fun i ↦ by
    rw [contract_zero_vec hm A, Pi.zero_apply]; exact hb i⟩⟩
  obtain ⟨xMax, _, hxMax, _⟩ := MMax hm hA hSl
  exact ⟨xMax, hxMax⟩

omit [DecidableEq V] in
/-- For `b > 0` and a nonnegative solution `xSol` of `contract A xSol = b` (`2 ≤ m`, `V`
nonempty), both `x₀ = 0` and any non-solution `x₀ ≥ 0` with `b ≤ contract A x₀` fail the lower
bound requirement `0 < contract A x₀ ≤ b`. -/
theorem init_choices_excluded_by_lower_bound [Nonempty V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {b xSol : V → ℝ} (hb : b ∈ posOrthant V)
    (hxSol_nn : xSol ∈ nonnegOrthant V) (hxSol : contract A xSol = b) :
    (¬ ∀ i, 0 < contract A 0 i) ∧
      ∀ x₀ ∈ nonnegOrthant V, (∀ i, b i ≤ contract A x₀ i) → x₀ ≠ xSol →
        ¬ ∀ i, contract A x₀ i ≤ b i := by
  refine ⟨fun hpos ↦ ?_, fun x₀ hx₀_nn hx₀_ge hx₀_ne hx₀_le ↦ ?_⟩
  · have i₀ : V := Classical.arbitrary V
    have h0 := hpos i₀
    rw [contract_zero_vec hm A, Pi.zero_apply] at h0
    exact lt_irrefl 0 h0
  · have hcon : contract A x₀ = b := funext fun i ↦ le_antisymm (hx₀_le i) (hx₀_ge i)
    exact hx₀_ne (hA.eq_of_contract_eq_of_pos hm hx₀_nn hxSol_nn (hcon.trans hxSol.symm)
      fun i ↦ by rw [congrFun hxSol i]; exact hb i)

/-- Increasing `b` or decreasing entries of `A` (while remaining a nonsingular `M`-tensor) preserves
nonemptiness of `Sl` and cannot decrease the maximal nonnegative solution. -/
theorem maxNonnegSol_mono_change (hm : 2 ≤ m) {A A' : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) (hA' : A'.IsNonsingularMTensor) {b b' : V → ℝ}
    (hSl : (Sl A b).Nonempty) (hb_le : ∀ i, b i ≤ b' i) (hA_le : ∀ idx, A' idx ≤ A idx) :
    (Sl A' b').Nonempty ∧
      ∃ xMax xMax', IsMaxNonnegSol A b xMax ∧ IsMaxNonnegSol A' b' xMax' ∧
        ∀ i, xMax i ≤ xMax' i := by
  have hsub : Sl A b ⊆ Sl A' b' := by
    intro x hx
    rw [mem_Sl_iff] at hx ⊢
    exact ⟨hx.1, fun i ↦ ((contract_mono hA_le hx.1 i).trans (hx.2 i)).trans (hb_le i)⟩
  obtain ⟨y, hy⟩ := hSl
  have hSl' : (Sl A' b').Nonempty := ⟨y, hsub hy⟩
  obtain ⟨xMax, hxMax_mem, hxMax, _⟩ := MMax hm hA ⟨y, hy⟩
  obtain ⟨xMax', _, hxMax', hxMax'_great⟩ := MMax hm hA' hSl'
  exact ⟨hSl', xMax, xMax', hxMax, hxMax', hxMax'_great xMax (hsub hxMax_mem)⟩

/-- If `bseq k > 0` decreases monotonically to `b ≥ 0`, then the corresponding positive solutions
`xseq k` of `contract A (xseq k) = bseq k` decrease monotonically and converge to the maximal
nonnegative solution of `contract A x = b`. -/
theorem tendsto_pos_sol_seq_eq_maxNonnegSol (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) {b : V → ℝ} (hb : b ∈ nonnegOrthant V) (bseq : ℕ → V → ℝ)
    (hbseq_pos : ∀ k, bseq k ∈ posOrthant V) (hbseq_anti : ∀ k i, bseq (k + 1) i ≤ bseq k i)
    (hbseq_lim : Tendsto bseq atTop (𝓝 b)) (xseq : ℕ → V → ℝ)
    (hxseq_pos : ∀ k, xseq k ∈ posOrthant V)
    (hxseq_sol : ∀ k, contract A (xseq k) = bseq k) :
    (∀ k i, xseq (k + 1) i ≤ xseq k i) ∧
      ∃ xMax, IsMaxNonnegSol A b xMax ∧ Tendsto xseq atTop (𝓝 xMax) := by
  obtain ⟨xMax, hxMax⟩ := exists_isMaxNonnegSol_of_isNonsingularMTensor hm hA hb
  have hxMax' := (isMaxNonnegSol_iff A b xMax).mp hxMax
  have hx_anti : ∀ k i, xseq (k + 1) i ≤ xseq k i := fun k ↦
    hA.isZTensor.le_of_contract_le_of_pos hm
      (posOrthant_subset_nonnegOrthant V (hxseq_pos (k + 1))) (hxseq_pos k)
      (fun i ↦ by
        rw [congrFun (hxseq_sol (k + 1)) i, congrFun (hxseq_sol k) i]
        exact hbseq_anti k i)
      (fun i ↦ by rw [congrFun (hxseq_sol k) i]; exact hbseq_pos k i)
  have hb_le_bseq : ∀ k i, b i ≤ bseq k i := fun k i ↦
    le_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hbseq_lim)
      (eventually_atTop.mpr ⟨k, fun n hn ↦ by
        induction hn with
        | refl => exact le_rfl
        | step _ ih => exact (hbseq_anti _ i).trans ih⟩)
  have hxMax_le : ∀ k i, xMax i ≤ xseq k i := fun k ↦
    hA.isZTensor.le_of_contract_le_of_pos hm hxMax'.1 (hxseq_pos k)
      (fun i ↦ by
        rw [congrFun hxMax'.2.1 i, congrFun (hxseq_sol k) i]
        exact hb_le_bseq k i)
      (fun i ↦ by rw [congrFun (hxseq_sol k) i]; exact hbseq_pos k i)
  have hanti_coord : ∀ i : V, Antitone (fun k ↦ xseq k i) := fun i ↦
    antitone_nat_of_succ_le fun k ↦ hx_anti k i
  have hbdd_coord : ∀ i : V, BddBelow (Set.range (fun k ↦ xseq k i)) := fun i ↦
    ⟨xMax i, fun _ ⟨k, hk⟩ ↦ hk ▸ hxMax_le k i⟩
  let xStar : V → ℝ := fun i ↦ ⨅ k : ℕ, xseq k i
  have hlim : Tendsto xseq atTop (𝓝 xStar) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf (hanti_coord i) (hbdd_coord i)
  have hxStar_nn : xStar ∈ nonnegOrthant V := fun i ↦
    (hxMax'.1 i).trans (le_ciInf fun k ↦ hxMax_le k i)
  have hxStar_sol : contract A xStar = b := by
    ext i
    have h1 := tendsto_contract hm A hlim i
    have h2 : Tendsto (fun k ↦ contract A (xseq k) i) atTop (𝓝 (b i)) := by
      have heq : (fun k ↦ contract A (xseq k) i) = fun k ↦ bseq k i :=
        funext fun k ↦ congrFun (hxseq_sol k) i
      rw [heq]
      exact (continuous_apply i).continuousAt.tendsto.comp hbseq_lim
    exact tendsto_nhds_unique h1 h2
  have hxStar_eq : xStar = xMax := by
    ext i
    exact le_antisymm (hxMax'.2.2 xStar hxStar_nn hxStar_sol i) (le_ciInf fun k ↦ hxMax_le k i)
  rw [hxStar_eq] at hlim
  exact ⟨hx_anti, xMax, hxMax, hlim⟩

end MaxNonnegSol

end Papers.arxiv_2210_15171
