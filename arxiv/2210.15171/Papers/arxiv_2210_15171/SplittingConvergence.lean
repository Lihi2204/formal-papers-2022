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
# Global Splitting Convergence and Monotone Comparison for `arXiv:2210.15171`

Global monotone convergence and splitting comparison theorems for general level-2 splittings
`A.majorizationMatrix = P - Q` on `Z`-tensors and nonsingular `M`-tensors (`2 ≤ m`):

1. **Minimal nonnegative solution (`thmminM`)**: monotone increasing convergence from `x₀ = 0` for
   `Z`-tensors with `Sg A b` nonempty, unconditional monotonicity (`splitIter_zero_monotone`),
   equivalence between `Sg A b` nonemptiness and upper boundedness
   (`sg_nonempty_iff_bddAbove_splitIter_zero`), and termwise comparison (`ratecompm`).
2. **Maximal nonnegative solution (`MMaxCon`)**: monotone decreasing convergence for nonsingular
   `M`-tensors and arbitrary `b : V → ℝ` when `Sl A b` is nonempty, feasibility equivalence via
   nonnegativity of iteration arguments (`sl_nonempty_iff_forall_splitIter_arg_nonneg`), common
   initialization for finite families of right-hand sides (`exists_common_init_of_family`), and
   termwise comparison (`ratecompM`).
-/

public section

open Filter Hypermatrix
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2210_15171

section Helpers

private lemma mulVec_mono_sc {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsEntrywiseNonneg) {x y : V → ℝ} (hxy : ∀ i, x i ≤ y i) (i : V) :
    (M *ᵥ x) i ≤ (M *ᵥ y) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hM i j)

private lemma tendsto_contract {r : ℕ} {V : Type*} [Fintype V] (B : Hypermatrix r V ℝ)
    {x : ℕ → V → ℝ} {xStar : V → ℝ} (hx : Tendsto x atTop (𝓝 xStar)) :
    Tendsto (fun k ↦ contract B (x k)) atTop (𝓝 (contract B xStar)) := by
  rw [tendsto_pi_nhds]
  intro i
  cases r with
  | zero => simp
  | succ d =>
    simp only [contract_apply_succ]
    refine tendsto_finsetSum _ fun t _ ↦ tendsto_const_nhds.mul ?_
    exact tendsto_finsetProd _ fun l _ ↦
      (continuous_apply (t l)).continuousAt.tendsto.comp hx

private lemma tendsto_mulVec_powVec {V : Type*} [Fintype V] (M : Matrix V V ℝ) (d : ℕ)
    {x : ℕ → V → ℝ} {xStar : V → ℝ} (hx : Tendsto x atTop (𝓝 xStar)) :
    Tendsto (fun k ↦ M *ᵥ powVec d (x k)) atTop (𝓝 (M *ᵥ powVec d xStar)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec, dotProduct, powVec_apply]
  refine tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_
  exact ((continuous_apply j).continuousAt.tendsto.comp hx).pow d

private lemma splitIter_arg_nonneg_of_nonneg {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hx : x ∈ nonnegOrthant V) (i : V) :
    0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := by
  obtain ⟨_, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  exact hP.isEntrywiseNonneg_inv.mulVec_nonneg (fun j ↦
    add_nonneg (contract_nonneg (splitTensor_nonneg hm hA hQ) hx j) (hb j)) i

private lemma contract_eq_of_splitIter_tendsto {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b x₀ xStar : V → ℝ}
    (harg : ∀ k i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (splitIter m A P Q b x₀ k) + b)) i)
    (hlim : Tendsto (splitIter m A P Q b x₀) atTop (𝓝 xStar)) :
    contract A xStar = b := by
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hstep : ∀ k, P *ᵥ powVec (m - 1) (splitIter m A P Q b x₀ (k + 1)) =
      contract (splitTensor m A Q) (splitIter m A P Q b x₀ k) + b := fun k ↦ by
    rw [splitIter_succ]
    exact mulVec_powVec_splitStep hm hP (harg k)
  have hL : Tendsto (fun k ↦ P *ᵥ powVec (m - 1) (splitIter m A P Q b x₀ (k + 1))) atTop
      (𝓝 (P *ᵥ powVec (m - 1) xStar)) :=
    tendsto_mulVec_powVec P (m - 1) ((tendsto_add_atTop_iff_nat 1).mpr hlim)
  have hR : Tendsto (fun k ↦ contract (splitTensor m A Q) (splitIter m A P Q b x₀ k) + b) atTop
      (𝓝 (contract (splitTensor m A Q) xStar + b)) :=
    (tendsto_contract (splitTensor m A Q) hlim).add tendsto_const_nhds
  have heq : P *ᵥ powVec (m - 1) xStar = contract (splitTensor m A Q) xStar + b :=
    tendsto_nhds_unique (hL.congr hstep) hR
  have hadd := contract_add_splitTensor hm hPQ_eq xStar
  rw [heq, add_comm (contract (splitTensor m A Q) xStar) b] at hadd
  exact add_right_cancel hadd

end Helpers

/-! ### Section 1: Minimal nonnegative solution convergence and comparison -/

section MinimalSolution

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `Z`-tensor `A`, level-2 splitting `M(𝒜) = P - Q`, and `b ≥ 0`, the splitting sequence
starting from `x₀ = 0` is unconditionally nonnegative and coordinatewise monotone increasing. -/
theorem splitIter_zero_monotone (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b : V → ℝ} (hb : b ∈ nonnegOrthant V) :
    let x := splitIter m A P Q b 0
    (∀ k, x k ∈ nonnegOrthant V) ∧ ∀ k i, x k i ≤ x (k + 1) i := by
  intro x
  have hx_nn : ∀ k, x k ∈ nonnegOrthant V := by
    intro k
    induction k with
    | zero =>
      rw [show x 0 = 0 from splitIter_zero m A P Q b 0]
      exact fun _ ↦ le_rfl
    | succ k ih =>
      rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b 0 k]
      exact splitStep_nonneg_of_nonneg hm hA hPQ hb ih
  have hmono : ∀ k i, x k i ≤ x (k + 1) i := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [show x 0 = 0 from splitIter_zero m A P Q b 0, Pi.zero_apply]
      exact hx_nn 1 i
    | succ k ih =>
      intro i
      rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b 0 k,
        show x (k + 1 + 1) = splitStep m A P Q b (x (k + 1)) from
          splitIter_succ m A P Q b 0 (k + 1)]
      exact splitStep_mono_vec hm hA hPQ (hx_nn k) ih
        (splitIter_arg_nonneg_of_nonneg hm hA hPQ hb (hx_nn k)) i
  exact ⟨hx_nn, hmono⟩

private lemma splitIter_zero_le_of_mem_Sg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hx_nn : ∀ k, splitIter m A P Q b 0 k ∈ nonnegOrthant V)
    {y : V → ℝ} (hy : y ∈ Sg A b) :
    ∀ k i, splitIter m A P Q b 0 k i ≤ y i := by
  obtain ⟨hPQ_eq, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ
  obtain ⟨hy_nn, hy_ge⟩ := (mem_Sg_iff A b y).mp hy
  intro k
  induction k with
  | zero =>
    intro i
    rw [splitIter_zero, Pi.zero_apply]
    exact hy_nn i
  | succ k ih =>
    have harg := splitIter_arg_nonneg_of_nonneg hm hA hPQ hb (hx_nn k)
    refine le_of_mulVec_powVec_le hm hP (hx_nn (k + 1)) hy_nn fun i ↦ ?_
    rw [splitIter_succ, mulVec_powVec_splitStep hm hP harg,
      ← contract_add_splitTensor hm hPQ_eq y, Pi.add_apply, Pi.add_apply,
      add_comm (contract A y i)]
    exact add_le_add (contract_mono_vec hL (hx_nn k) ih i) (hy_ge i)

private lemma splitIter_zero_tendsto_of_bddAbove (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hx_nn : ∀ k, splitIter m A P Q b 0 k ∈ nonnegOrthant V)
    (hmono : ∀ k i, splitIter m A P Q b 0 k i ≤ splitIter m A P Q b 0 (k + 1) i)
    {u : V → ℝ} (hu : ∀ k i, splitIter m A P Q b 0 k i ≤ u i) :
    ∃ xStar, Tendsto (splitIter m A P Q b 0) atTop (𝓝 xStar) ∧
      xStar ∈ nonnegOrthant V ∧ contract A xStar = b := by
  let x := splitIter m A P Q b 0
  let xStar : V → ℝ := fun i ↦ ⨆ k : ℕ, x k i
  have hbdd : ∀ i, BddAbove (Set.range fun k ↦ x k i) := fun i ↦
    ⟨u i, fun _ ⟨k, hk⟩ ↦ hk ▸ hu k i⟩
  have hlim : Tendsto x atTop (𝓝 xStar) := tendsto_pi_nhds.mpr fun i ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ hmono k i) (hbdd i)
  have hxStar_nn : xStar ∈ nonnegOrthant V := fun i ↦
    (hx_nn 0 i).trans (le_ciSup (hbdd i) 0)
  have hsol : contract A xStar = b :=
    contract_eq_of_splitIter_tendsto hm hPQ
      (fun k ↦ splitIter_arg_nonneg_of_nonneg hm hA hPQ hb (hx_nn k)) hlim
  exact ⟨xStar, hlim, hxStar_nn, hsol⟩

/-- Minimal nonnegative solution convergence for a general level-2 splitting on a `Z`-tensor:
when `Sg A b` is nonempty, the iteration starting from `0` is nonnegative, coordinatewise
monotone increasing, bounded above by every element of `Sg A b`, and converges to the minimal
nonnegative solution of `contract A x = b`. -/
theorem thmminM (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b : V → ℝ} (hb : b ∈ nonnegOrthant V) (hSg : (Sg A b).Nonempty) :
    let x := splitIter m A P Q b 0
    (∀ k, x k ∈ nonnegOrthant V) ∧
    (∀ k i, x k i ≤ x (k + 1) i) ∧
    (∀ y ∈ Sg A b, ∀ k i, x k i ≤ y i) ∧
    ∃ xMin, Tendsto x atTop (𝓝 xMin) ∧ IsMinNonnegSol A b xMin ∧
      ∀ y ∈ Sg A b, ∀ i, xMin i ≤ y i := by
  intro x
  obtain ⟨hx_nn, hmono⟩ := splitIter_zero_monotone hm hA hPQ hb
  have hle_Sg : ∀ y ∈ Sg A b, ∀ k i, x k i ≤ y i := fun y hy ↦
    splitIter_zero_le_of_mem_Sg hm hA hPQ hb hx_nn hy
  obtain ⟨u, hu⟩ := hSg
  obtain ⟨xMin, hlim, hxMin_nn, hxMin_sol⟩ :=
    splitIter_zero_tendsto_of_bddAbove hm hA hPQ hb hx_nn hmono (hle_Sg u hu)
  have hxMin_le : ∀ y ∈ Sg A b, ∀ i, xMin i ≤ y i := fun y hy i ↦
    le_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k ↦ hle_Sg y hy k i)
  have hxMin_mem : xMin ∈ Sg A b :=
    (mem_Sg_iff A b xMin).mpr ⟨hxMin_nn, fun i ↦ (congrFun hxMin_sol i).ge⟩
  have hxMin_min : IsMinNonnegSol A b xMin :=
    isMinNonnegSol_of_least_Sg hxMin_mem hxMin_sol hxMin_le
  exact ⟨hx_nn, hmono, hle_Sg, xMin, hlim, hxMin_min, hxMin_le⟩

/-- For a `Z`-tensor `A` and `b ≥ 0`, the upper-solution set `Sg A b` is nonempty if and only if
the level-2 splitting sequence starting from `0` is coordinatewise bounded above. -/
theorem sg_nonempty_iff_bddAbove_splitIter_zero (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b : V → ℝ} (hb : b ∈ nonnegOrthant V) :
    (Sg A b).Nonempty ↔ ∃ u : V → ℝ, ∀ k i, splitIter m A P Q b 0 k i ≤ u i := by
  constructor
  · intro hSg
    obtain ⟨u, hu⟩ := hSg
    obtain ⟨_, _, hle_Sg, _⟩ := thmminM hm hA hPQ hb ⟨u, hu⟩
    exact ⟨u, hle_Sg u hu⟩
  · rintro ⟨u, hu⟩
    obtain ⟨hx_nn, hmono⟩ := splitIter_zero_monotone hm hA hPQ hb
    obtain ⟨xStar, _, hxStar_nn, hxStar_sol⟩ :=
      splitIter_zero_tendsto_of_bddAbove hm hA hPQ hb hx_nn hmono hu
    exact ⟨xStar, (mem_Sg_iff A b xStar).mpr ⟨hxStar_nn, fun i ↦ (congrFun hxStar_sol i).ge⟩⟩

/-- Termwise comparison for minimal-solution splittings: if `Q_hat ≤ Q` entrywise, then the
`Q_hat`-splitting iterates dominate the `Q`-splitting iterates at every step `k` and coordinate
`i`. -/
theorem ratecompm (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {b : V → ℝ} (hb : b ∈ nonnegOrthant V) (hSg : (Sg A b).Nonempty)
    {P Q P_hat Q_hat : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    (hPQ_hat : IsLevelTwoSplitting A P_hat Q_hat) (hQ_le : ∀ i j, Q_hat i j ≤ Q i j) :
    ∀ k i, splitIter m A P Q b 0 k i ≤ splitIter m A P_hat Q_hat b 0 k i := by
  obtain ⟨hPQ_eq, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  obtain ⟨hPQ_hat_eq, hP_hat, hQ_hat⟩ := (isLevelTwoSplitting_iff A P_hat Q_hat).mp hPQ_hat
  obtain ⟨hx_nn, _, _, _⟩ := thmminM hm hA hPQ hb hSg
  obtain ⟨hxHat_nn, hxHat_mono, _, _⟩ := thmminM hm hA hPQ_hat hb hSg
  let x := splitIter m A P Q b 0
  let xHat := splitIter m A P_hat Q_hat b 0
  have hQ_sub_nn : (Q - Q_hat).IsEntrywiseNonneg := fun i j ↦ sub_nonneg.mpr (hQ_le i j)
  have hP_split : P = (Q - Q_hat) + P_hat := by
    have hsub : P - Q = P_hat - Q_hat := hPQ_eq.symm.trans hPQ_hat_eq
    ext i j
    have hij := congr_fun₂ hsub i j
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  have hL_nn : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA hQ
  intro k
  induction k with
  | zero =>
    intro i
    rw [splitIter_zero, splitIter_zero]
  | succ k ih =>
    have harg_x := splitIter_arg_nonneg_of_nonneg hm hA hPQ hb (hx_nn k)
    have harg_hat := splitIter_arg_nonneg_of_nonneg hm hA hPQ_hat hb (hxHat_nn k)
    refine le_of_mulVec_powVec_le hm hP (hx_nn (k + 1)) (hxHat_nn (k + 1)) fun i ↦ ?_
    have hpow_hat_le : ∀ j, powVec (m - 1) (xHat k) j ≤ powVec (m - 1) (xHat (k + 1)) j :=
      fun j ↦ pow_le_pow_left₀ (hxHat_nn k j) (hxHat_mono k j) (m - 1)
    have hQdiff_le : ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat k)) i ≤
        ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat (k + 1))) i :=
      mulVec_mono_sc hQ_sub_nn hpow_hat_le i
    have hstep_x : (P *ᵥ powVec (m - 1) (x (k + 1))) i =
        contract (splitTensor m A Q) (x k) i + b i := by
      simpa [x, splitIter_succ] using congrFun (mulVec_powVec_splitStep hm hP harg_x) i
    have hstep_hat : (P_hat *ᵥ powVec (m - 1) (xHat (k + 1))) i =
        (Q_hat *ᵥ powVec (m - 1) (xHat k)) i + contract (levelOneOff m A) (xHat k) i + b i := by
      have h1 := congrFun (mulVec_powVec_splitStep hm hP_hat harg_hat) i
      simpa [xHat, splitIter_succ, contract_splitTensor hm, add_assoc] using h1
    have hP_hat_eq : (P *ᵥ powVec (m - 1) (xHat (k + 1))) i =
        ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat (k + 1))) i +
          (P_hat *ᵥ powVec (m - 1) (xHat (k + 1))) i := by
      nth_rw 1 [hP_split]
      rw [Matrix.add_mulVec, Pi.add_apply]
    have hQ_comb : ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat k)) i +
        (Q_hat *ᵥ powVec (m - 1) (xHat k)) i = (Q *ᵥ powVec (m - 1) (xHat k)) i := by
      rw [← Pi.add_apply, ← Matrix.add_mulVec, sub_add_cancel]
    have hcon_le : contract (splitTensor m A Q) (x k) i ≤
        contract (splitTensor m A Q) (xHat k) i :=
      contract_mono_vec hL_nn (hx_nn k) ih i
    have hsplit_hat : contract (splitTensor m A Q) (xHat k) i =
        (Q *ᵥ powVec (m - 1) (xHat k)) i + contract (levelOneOff m A) (xHat k) i := by
      simpa using congrFun (contract_splitTensor hm A Q (xHat k)) i
    linarith

end MinimalSolution

/-! ### Section 2: Maximal nonnegative solution convergence and comparison -/

section MaximalSolution

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma splitIter_tendsto_sol_of_arg_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsZTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b x₀ : V → ℝ} (hx₀ : x₀ ∈ posOrthant V) (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (harg : ∀ k i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (splitIter m A P Q b x₀ k) + b)) i) :
    let x := splitIter m A P Q b x₀
    (∀ k, x k ∈ nonnegOrthant V) ∧
    (∀ k i, x (k + 1) i ≤ x k i) ∧
    ∃ xMax, Tendsto x atTop (𝓝 xMax) ∧ xMax ∈ nonnegOrthant V ∧ contract A xMax = b := by
  intro x
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hx_nn : ∀ k, x k ∈ nonnegOrthant V := by
    intro k
    induction k with
    | zero =>
      rw [show x 0 = x₀ from splitIter_zero m A P Q b x₀]
      exact posOrthant_subset_nonnegOrthant V hx₀
    | succ k _ =>
      rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b x₀ k]
      exact splitStep_nonneg (harg k)
  have hanti : ∀ k i, x (k + 1) i ≤ x k i := by
    intro k
    induction k with
    | zero =>
      refine le_of_mulVec_powVec_le hm hP (hx_nn 1) (hx_nn 0) fun i ↦ ?_
      rw [show x 1 = splitStep m A P Q b (x 0) from splitIter_succ m A P Q b x₀ 0,
        mulVec_powVec_splitStep hm hP (harg 0), splitIter_zero,
        show x 0 = x₀ from splitIter_zero m A P Q b x₀,
        ← contract_add_splitTensor hm hPQ_eq x₀, Pi.add_apply, Pi.add_apply,
        add_comm (contract A x₀ i)]
      exact add_le_add le_rfl (hAx₀_ge i)
    | succ k ih =>
      intro i
      rw [show x (k + 1 + 1) = splitStep m A P Q b (x (k + 1)) from
          splitIter_succ m A P Q b x₀ (k + 1)]
      conv_rhs =>
        rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b x₀ k]
      exact splitStep_mono_vec hm hA hPQ (hx_nn (k + 1)) ih (harg (k + 1)) i
  let xMax : V → ℝ := fun i ↦ ⨅ k : ℕ, x k i
  have hbdd : ∀ i, BddBelow (Set.range fun k ↦ x k i) := fun i ↦
    ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ hx_nn k i⟩
  have hlim : Tendsto x atTop (𝓝 xMax) := tendsto_pi_nhds.mpr fun i ↦
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ hanti k i) (hbdd i)
  have hxMax_nn : xMax ∈ nonnegOrthant V := fun i ↦ le_ciInf fun k ↦ hx_nn k i
  have hsol : contract A xMax = b := contract_eq_of_splitIter_tendsto hm hPQ harg hlim
  exact ⟨hx_nn, hanti, xMax, hlim, hxMax_nn, hsol⟩

private lemma arg_nonneg_of_mem_Sl_le {A : Hypermatrix m V ℝ} (hm : 2 ≤ m)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    (hL : (splitTensor m A Q).IsNonneg) {b x y : V → ℝ}
    (hy : y ∈ Sl A b) (hy_le : ∀ i, y i ≤ x i) (i : V) :
    0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := by
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  obtain ⟨hy_nn, hy_le_b⟩ := (mem_Sl_iff A b y).mp hy
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPy_le : ∀ j, (P *ᵥ powVec (m - 1) y) j ≤ (contract (splitTensor m A Q) x + b) j :=
    fun j ↦ by
      rw [← contract_add_splitTensor hm hPQ_eq y, Pi.add_apply, Pi.add_apply,
        add_comm (contract A y j)]
      exact add_le_add (contract_mono_vec hL hy_nn hy_le j) (hy_le_b j)
  have hinv_le : (P⁻¹ *ᵥ (P *ᵥ powVec (m - 1) y)) i ≤
      (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i :=
    mulVec_mono_sc hP.isEntrywiseNonneg_inv hPy_le i
  have hPy_eq : P⁻¹ *ᵥ (P *ᵥ powVec (m - 1) y) = powVec (m - 1) y := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
  rw [hPy_eq, powVec_apply] at hinv_le
  exact (pow_nonneg (hy_nn i) (m - 1)).trans hinv_le

/-- Maximal nonnegative solution convergence for a general level-2 splitting on a nonsingular
`M`-tensor with arbitrary `b : V → ℝ`: when `Sl A b` is nonempty and `x₀ > 0` satisfies
`0 < contract A x₀` and `b ≤ contract A x₀`, every iteration argument is nonnegative, the
iterates are nonnegative, dominate every `y ∈ Sl A b`, decrease monotonically, and converge to the
maximal nonnegative solution of `contract A x = b`. -/
theorem MMaxCon (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b : V → ℝ} (hSl : (Sl A b).Nonempty) {x₀ : V → ℝ} (hx₀ : x₀ ∈ posOrthant V)
    (hAx₀_pos : ∀ i, 0 < contract A x₀ i) (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i) :
    let x := splitIter m A P Q b x₀
    (∀ k i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (x k) + b)) i) ∧
    (∀ k, x k ∈ nonnegOrthant V) ∧
    (∀ y ∈ Sl A b, ∀ k i, y i ≤ x k i) ∧
    (∀ k i, x (k + 1) i ≤ x k i) ∧
    ∃ xMax, Tendsto x atTop (𝓝 xMax) ∧ IsMaxNonnegSol A b xMax ∧
      ∀ y ∈ Sl A b, ∀ i, y i ≤ xMax i := by
  intro x
  obtain ⟨hPQ_eq, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hL : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA.isZTensor hQ
  obtain ⟨y₀, hy₀⟩ := hSl
  have hstep : ∀ k, (∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (x k) + b)) i) ∧
      x k ∈ nonnegOrthant V ∧ (∀ y ∈ Sl A b, ∀ i, y i ≤ x k i) := by
    intro k
    induction k with
    | zero =>
      have hy_le0 : ∀ y ∈ Sl A b, ∀ i, y i ≤ x 0 i := fun y hy ↦ by
        obtain ⟨hy_nn, hy_le_b⟩ := (mem_Sl_iff A b y).mp hy
        rw [show x 0 = x₀ from splitIter_zero m A P Q b x₀]
        exact hA.isZTensor.le_of_contract_le_of_pos hm hy_nn hx₀
          (fun i ↦ (hy_le_b i).trans (hAx₀_ge i)) hAx₀_pos
      have harg0 : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (x 0) + b)) i :=
        arg_nonneg_of_mem_Sl_le hm hPQ hL hy₀ (hy_le0 y₀ hy₀)
      have hx0_nn : x 0 ∈ nonnegOrthant V := by
        rw [show x 0 = x₀ from splitIter_zero m A P Q b x₀]
        exact posOrthant_subset_nonnegOrthant V hx₀
      exact ⟨harg0, hx0_nn, hy_le0⟩
    | succ k ih =>
      obtain ⟨harg_k, _, hy_le_k⟩ := ih
      have hxk1_nn : x (k + 1) ∈ nonnegOrthant V := by
        rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b x₀ k]
        exact splitStep_nonneg harg_k
      have hy_le_k1 : ∀ y ∈ Sl A b, ∀ i, y i ≤ x (k + 1) i := fun y hy ↦ by
        obtain ⟨hy_nn, hy_le_b⟩ := (mem_Sl_iff A b y).mp hy
        refine le_of_mulVec_powVec_le hm hP hy_nn hxk1_nn fun i ↦ ?_
        rw [show x (k + 1) = splitStep m A P Q b (x k) from splitIter_succ m A P Q b x₀ k,
          mulVec_powVec_splitStep hm hP harg_k, ← contract_add_splitTensor hm hPQ_eq y,
          Pi.add_apply, Pi.add_apply, add_comm (contract A y i)]
        exact add_le_add (contract_mono_vec hL hy_nn (hy_le_k y hy) i) (hy_le_b i)
      have harg_k1 : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (x (k + 1)) + b)) i :=
        arg_nonneg_of_mem_Sl_le hm hPQ hL hy₀ (hy_le_k1 y₀ hy₀)
      exact ⟨harg_k1, hxk1_nn, hy_le_k1⟩
  have harg : ∀ k i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (x k) + b)) i :=
    fun k ↦ (hstep k).1
  have hy_le : ∀ y ∈ Sl A b, ∀ k i, y i ≤ x k i := fun y hy k ↦ (hstep k).2.2 y hy
  obtain ⟨hx_nn, hanti, xMax, hlim, hxMax_nn, hxMax_sol⟩ :=
    splitIter_tendsto_sol_of_arg_nonneg hm hA.isZTensor hPQ hx₀ hAx₀_ge harg
  have hxMax_ge : ∀ y ∈ Sl A b, ∀ i, y i ≤ xMax i := fun y hy i ↦
    ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k ↦ hy_le y hy k i)
  have hxMax_mem : xMax ∈ Sl A b :=
    (mem_Sl_iff A b xMax).mpr ⟨hxMax_nn, fun i ↦ (congrFun hxMax_sol i).le⟩
  have hxMax_max : IsMaxNonnegSol A b xMax :=
    isMaxNonnegSol_of_greatest_Sl hxMax_mem hxMax_sol hxMax_ge
  exact ⟨harg, hx_nn, hy_le, hanti, xMax, hlim, hxMax_max, hxMax_ge⟩

/-- For a nonsingular `M`-tensor `A`, arbitrary `b : V → ℝ`, and `x₀ > 0` satisfying
`0 < contract A x₀` and `b ≤ contract A x₀`, the lower-solution set `Sl A b` is nonempty if and
only if the explicit iteration arguments stay coordinatewise nonnegative for every `k`. -/
theorem sl_nonempty_iff_forall_splitIter_arg_nonneg (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    {b x₀ : V → ℝ} (hx₀ : x₀ ∈ posOrthant V) (hAx₀_pos : ∀ i, 0 < contract A x₀ i)
    (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i) :
    (Sl A b).Nonempty ↔
      ∀ k i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) (splitIter m A P Q b x₀ k) + b)) i := by
  constructor
  · intro hSl
    exact (MMaxCon hm hA hPQ hSl hx₀ hAx₀_pos hAx₀_ge).1
  · intro harg
    obtain ⟨_, _, xMax, _, hxMax_nn, hxMax_sol⟩ :=
      splitIter_tendsto_sol_of_arg_nonneg hm hA.isZTensor hPQ hx₀ hAx₀_ge harg
    exact ⟨xMax, (mem_Sl_iff A b xMax).mpr ⟨hxMax_nn, fun i ↦ (congrFun hxMax_sol i).le⟩⟩

/-- For any nonsingular `M`-tensor `A` and any finite family of right-hand sides `bs`, there exists
a common strictly positive vector `x₀` such that `0 < contract A x₀` and `bs s ≤ contract A x₀`
coordinatewise for every `s`. -/
theorem exists_common_init_of_family (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) {ι : Type*} [Finite ι] (bs : ι → V → ℝ) :
    ∃ x₀ ∈ posOrthant V, (∀ i, 0 < contract A x₀ i) ∧ ∀ s i, bs s i ≤ contract A x₀ i := by
  have := Fintype.ofFinite ι
  let bHat : V → ℝ := fun i ↦ 1 + ∑ s : ι, max (bs s i) 0
  have hbHat_pos : bHat ∈ posOrthant V := fun i ↦ by
    have hsum : 0 ≤ ∑ s : ι, max (bs s i) 0 := Finset.sum_nonneg fun s _ ↦ le_max_right _ _
    dsimp only [bHat]
    linarith
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_sol⟩, _⟩ := hA.existsUnique_pos_solution_of_pos hm hbHat_pos
  refine ⟨x₀, hx₀_pos, fun i ↦ ?_, fun s i ↦ ?_⟩
  · rw [congrFun hx₀_sol i]
    exact hbHat_pos i
  · rw [congrFun hx₀_sol i]
    have hle : max (bs s i) 0 ≤ ∑ t : ι, max (bs t i) 0 :=
      Finset.single_le_sum (fun t _ ↦ le_max_right (bs t i) 0) (Finset.mem_univ s)
    have h1 : bs s i ≤ max (bs s i) 0 := le_max_left _ _
    dsimp only [bHat]
    linarith

/-- Termwise comparison for maximal-solution splittings: if `Q_hat ≤ Q` entrywise and the initial
vectors satisfy `x₀_hat ≤ x₀`, then the `Q_hat`-splitting iterates lie coordinatewise below the
`Q`-splitting iterates at every step `k` and coordinate `i`. -/
theorem ratecompM (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor)
    {b : V → ℝ} (hSl : (Sl A b).Nonempty) {P Q P_hat Q_hat : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) (hPQ_hat : IsLevelTwoSplitting A P_hat Q_hat)
    (hQ_le : ∀ i j, Q_hat i j ≤ Q i j) {x₀ x₀_hat : V → ℝ} (hx₀ : x₀ ∈ posOrthant V)
    (hx₀_hat : x₀_hat ∈ posOrthant V) (hx₀_ge : ∀ i, x₀_hat i ≤ x₀ i)
    (hAx₀ : (∀ i, 0 < contract A x₀ i) ∧ ∀ i, b i ≤ contract A x₀ i)
    (hAx₀_hat : (∀ i, 0 < contract A x₀_hat i) ∧ ∀ i, b i ≤ contract A x₀_hat i) :
    ∀ k i, splitIter m A P_hat Q_hat b x₀_hat k i ≤ splitIter m A P Q b x₀ k i := by
  obtain ⟨hPQ_eq, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  obtain ⟨hPQ_hat_eq, hP_hat, _⟩ := (isLevelTwoSplitting_iff A P_hat Q_hat).mp hPQ_hat
  obtain ⟨harg, hx_nn, _, _, _⟩ := MMaxCon hm hA hPQ hSl hx₀ hAx₀.1 hAx₀.2
  obtain ⟨harg_hat, hxHat_nn, _, hxHat_anti, _⟩ :=
    MMaxCon hm hA hPQ_hat hSl hx₀_hat hAx₀_hat.1 hAx₀_hat.2
  let x := splitIter m A P Q b x₀
  let xHat := splitIter m A P_hat Q_hat b x₀_hat
  have hQ_sub_nn : (Q - Q_hat).IsEntrywiseNonneg := fun i j ↦ sub_nonneg.mpr (hQ_le i j)
  have hP_split : P = (Q - Q_hat) + P_hat := by
    have hsub : P - Q = P_hat - Q_hat := hPQ_eq.symm.trans hPQ_hat_eq
    ext i j
    have hij := congr_fun₂ hsub i j
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith
  have hL_nn : (splitTensor m A Q).IsNonneg := splitTensor_nonneg hm hA.isZTensor hQ
  intro k
  induction k with
  | zero =>
    intro i
    simpa [x, xHat, splitIter_zero] using hx₀_ge i
  | succ k ih =>
    refine le_of_mulVec_powVec_le hm hP (hxHat_nn (k + 1)) (hx_nn (k + 1)) fun i ↦ ?_
    have hpow_hat_le : ∀ j, powVec (m - 1) (xHat (k + 1)) j ≤ powVec (m - 1) (xHat k) j :=
      fun j ↦ pow_le_pow_left₀ (hxHat_nn (k + 1) j) (hxHat_anti k j) (m - 1)
    have hQdiff_le : ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat (k + 1))) i ≤
        ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat k)) i :=
      mulVec_mono_sc hQ_sub_nn hpow_hat_le i
    have hstep_x : (P *ᵥ powVec (m - 1) (x (k + 1))) i =
        contract (splitTensor m A Q) (x k) i + b i := by
      simpa [x, splitIter_succ] using congrFun (mulVec_powVec_splitStep hm hP (harg k)) i
    have hstep_hat : (P_hat *ᵥ powVec (m - 1) (xHat (k + 1))) i =
        (Q_hat *ᵥ powVec (m - 1) (xHat k)) i + contract (levelOneOff m A) (xHat k) i + b i := by
      have h1 := congrFun (mulVec_powVec_splitStep hm hP_hat (harg_hat k)) i
      simpa [xHat, splitIter_succ, contract_splitTensor hm, add_assoc] using h1
    have hP_hat_eq : (P *ᵥ powVec (m - 1) (xHat (k + 1))) i =
        ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat (k + 1))) i +
          (P_hat *ᵥ powVec (m - 1) (xHat (k + 1))) i := by
      nth_rw 1 [hP_split]
      rw [Matrix.add_mulVec, Pi.add_apply]
    have hQ_comb : ((Q - Q_hat) *ᵥ powVec (m - 1) (xHat k)) i +
        (Q_hat *ᵥ powVec (m - 1) (xHat k)) i = (Q *ᵥ powVec (m - 1) (xHat k)) i := by
      rw [← Pi.add_apply, ← Matrix.add_mulVec, sub_add_cancel]
    have hcon_le : contract (splitTensor m A Q) (xHat k) i ≤
        contract (splitTensor m A Q) (x k) i :=
      contract_mono_vec hL_nn (hxHat_nn k) ih i
    have hsplit_hat : contract (splitTensor m A Q) (xHat k) i =
        (Q *ᵥ powVec (m - 1) (xHat k)) i + contract (levelOneOff m A) (xHat k) i := by
      simpa using congrFun (contract_splitTensor hm A Q (xHat k)) i
    linarith

end MaximalSolution

end Papers.arxiv_2210_15171
