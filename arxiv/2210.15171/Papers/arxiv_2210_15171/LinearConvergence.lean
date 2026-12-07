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

public import Papers.arxiv_2210_15171.Existence
public import Papers.arxiv_2210_15171.Ostrowski
public import Papers.arxiv_2210_15171.SplittingConvergence

/-!
# Linear Convergence and Reducibility Reductions for `arXiv:2210.15171`

R-linear convergence rates and subtensor reduction theorems for Section 3 (`rateMin`, `rateMaxP`,
`rateMax`, `LiRed`, and the Newton-method comparison) of `arXiv:2210.15171v1`:

1. **Minimal-solution linear convergence (`rateMin`)**: immediate termination when `b = 0`,
   unique positive convergence when `b > 0`, finite zero-pattern stabilization and principal
   subtensor reduction (`rateMin_reduction`), and all four sufficient spectral conditions (a)–(d)
   on the reduced equation for general level-2 splittings.
2. **Maximal-solution linear convergence with positive limit (`rateMaxP`)**: unconditional
   R-linear convergence under (a) or (c) for arbitrary right-hand sides `b`, together with the
   repaired conditions (b) and (d) requiring `b ∈ nonnegOrthant V`.
3. **Maximal-solution reduction and convergence (`rateMax`)**: finite zero-pattern stabilization
   and principal subtensor reduction (`rateMax_reduction`), plus reduced-equation R-linear
   convergence (`rateMax`).
4. **Li–Guan–Xu reduction (`LiRed`) and Newton-condition comparison**: construction of the
   maximal reducible index set `I ⊆ zeroSet b` coinciding with the minimal-iteration zero set,
   and implication from the Newton-method condition to condition (d).
-/

public section

open Filter Hypermatrix
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2210_15171

/-! ### Common helpers -/

section Helpers

private lemma contract_zero_vec {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    (A : Hypermatrix m V ℝ) : contract A 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  ext i
  simp [contract_apply_succ]

private lemma mulVec_inv_pos_of_pos_entry {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P.IsNonsingularMMatrix) {b : V → ℝ}
    (hb : b ∈ nonnegOrthant V) {i : V} (hbi : 0 < b i) : 0 < (P⁻¹ *ᵥ b) i := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hP.inv_apply_nonneg i j) (hb j)) ?_
  exact ⟨i, Finset.mem_univ i, mul_pos (hP.inv_diag_pos i) hbi⟩

private lemma splitStep_fixedPt_of_sol {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} {P Q : Matrix V V ℝ} (hP : P.IsNonsingularMMatrix)
    (hPQ : A.majorizationMatrix = P - Q) {b x : V → ℝ} (hx : x ∈ nonnegOrthant V)
    (hsol : contract A x = b) :
    splitStep m A P Q b x = x := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hsum : contract (splitTensor m A Q) x + b = P *ᵥ powVec (m - 1) x := by
    rw [← hsol, add_comm, contract_add_splitTensor hm hPQ x]
  have hinv : P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b) = powVec (m - 1) x := by
    rw [hsum, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
  have harg : ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) x + b)) i := fun i ↦ by
    rw [hinv, powVec_apply]
    exact pow_nonneg (hx i) _
  exact (splitStep_fixedPt_iff hm hP hPQ hx harg).mpr hsol

private lemma splitTensor_Q_le_diagMatrix {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {A : Hypermatrix m V ℝ} {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    (hP_diag : ∀ i, P i i = A fun _ ↦ i) :
    ∀ i j, Q i j ≤ (diagMatrix A - A.majorizationMatrix) i j := by
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  intro i j
  have hij_eq := congr_fun₂ hPQ_eq i j
  rw [Matrix.sub_apply] at hij_eq
  rw [Matrix.sub_apply, diagMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; linarith [hP_diag i]
  · simp only [hij, ↓reduceIte, zero_sub]; linarith [hP.isZMatrix.offDiag_nonpos hij]

private lemma b_eq_zero_of_isZTensor_of_sol_zero {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {b x : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hx : x ∈ nonnegOrthant V) (hsol : contract A x = b) {i : V} (hxi : x i = 0) :
    b i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hcon_nonpos : contract A x i ≤ 0 := by
    rw [contract_apply_succ]
    refine Finset.sum_nonpos fun t _ ↦ ?_
    by_cases ht : t = fun _ ↦ i
    · have hp : ∏ l : Fin (k + 1), x (t l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) (by simp [ht, hxi])
      rw [hp, mul_zero]
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp ht
      exact mul_nonpos_of_nonpos_of_nonneg
        (hA.offDiag_nonpos (j := 0) (k := l.succ) (by simpa using Ne.symm hl))
        (Finset.prod_nonneg fun s _ ↦ hx (t s))
  exact le_antisymm (congrFun hsol i ▸ hcon_nonpos) (hb i)

private lemma ne_zero_of_isMinNonnegSol_pos {m : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} {b xMin : V → ℝ} (hxMin : IsMinNonnegSol A b xMin)
    (hxMin_pos : xMin ∈ posOrthant V) : b ≠ 0 := by
  intro hb0
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hle : xMin i₀ ≤ 0 := ((isMinNonnegSol_iff A b xMin).mp hxMin).2.2 0 (fun _ ↦ le_rfl)
    ((contract_zero_vec hm A).trans hb0.symm) i₀
  exact not_lt_of_ge hle (hxMin_pos i₀)

private lemma ne_zero_of_isMaxNonnegSol_pos {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor)
    {b xMax : V → ℝ} (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V) :
    b ≠ 0 := by
  intro hb0
  obtain ⟨i₀⟩ := ‹Nonempty V›
  obtain ⟨hxMax_nn, hxMax_eq, _⟩ := (isMaxNonnegSol_iff A b xMax).mp hxMax
  have h0 := hA.eq_zero_of_contract_eq_zero hm hxMax_nn (hxMax_eq.trans hb0)
  exact absurd (congrFun h0 i₀) (hxMax_pos i₀).ne'

private lemma isLevelTwoSplitting_jacobi {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) (hdiag : ∀ i, 0 < A fun _ ↦ i) :
    IsLevelTwoSplitting A (diagMatrix A) (diagMatrix A - A.majorizationMatrix) := by
  rw [diagMatrix_def]
  exact isLevelTwoSplitting_diagonal hm hA hdiag fun _ ↦ le_rfl

private lemma sg_nonempty_of_minSol {m : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix m V ℝ}
    {b xMin : V → ℝ} (hxMin : IsMinNonnegSol A b xMin) : (Sg A b).Nonempty := by
  obtain ⟨hx_nn, hx_eq, _⟩ := (isMinNonnegSol_iff A b xMin).mp hxMin
  exact ⟨xMin, (mem_Sg_iff A b xMin).mpr ⟨hx_nn, fun i ↦ (congrFun hx_eq i).ge⟩⟩

private lemma sl_nonempty_of_nonneg {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} {b : V → ℝ} (hb : b ∈ nonnegOrthant V) : (Sl A b).Nonempty :=
  ⟨0, (mem_Sl_iff A b 0).mpr ⟨fun _ ↦ le_rfl, fun i ↦ by
    rw [contract_zero_vec hm A, Pi.zero_apply]; exact hb i⟩⟩

private lemma convergesRLinearly_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (f : ℕ → V → ℝ)
    (x : V → ℝ) : ConvergesRLinearly f x :=
  Subsingleton.elim f (fun _ ↦ x) ▸ convergesRLinearly_const x

private lemma subtensor_ne_zero_of_subset_zeroSet {V : Type*} {b : V → ℝ} {I : Set V}
    (hb0 : b ≠ 0) (hI : I ⊆ zeroSet b) : b ∘ (Subtype.val : (Iᶜ : Set V) → V) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb0
  exact fun h0 ↦ hi₀ (congrFun h0 ⟨i₀, fun hiI ↦ hi₀ ((mem_zeroSet_iff b i₀).mp (hI hiI))⟩)

private lemma eq_zero_of_sameZeroPattern_compl {V : Type*} {x y : V → ℝ}
    (hsame : SameZeroPattern x y) {i : V} (hi : i ∉ (zeroSet y)ᶜ) : x i = 0 :=
  ((sameZeroPattern_iff x y).mp hsame i).mpr
    ((mem_zeroSet_iff y i).mp (Set.notMem_compl_iff.mp hi))

private lemma convergesRLinearly_min_of_perronRoot_lt_one {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b xMin : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hxMin : IsMinNonnegSol A b xMin) (hxMin_pos : xMin ∈ posOrthant V)
    (hρ : Matrix.perronRoot (splitDerivMatrix m A P Q xMin) < 1) :
    ConvergesRLinearly (splitIter m A P Q b 0) xMin := by
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  obtain ⟨hxMin_nn, hxMin_eq, _⟩ := (isMinNonnegSol_iff A b xMin).mp hxMin
  obtain ⟨_, _, _, xMin', hlim, hxMin', _⟩ := thmminM hm hA hPQ hb (sg_nonempty_of_minSol hxMin)
  obtain rfl := hxMin.unique hxMin'
  have hfix : splitStep m A P Q b xMin = xMin :=
    (splitStep_fixedPt_iff_of_nonneg hm hA hPQ hb hxMin_nn).mpr hxMin_eq
  have hf := hasFDerivAt_splitStep hm hP hPQ_eq hxMin_pos hxMin_eq
  exact convergesRLinearly_of_hasFDerivAt_perronRoot_lt_one
    (splitDerivMatrix_nonneg hm hA hPQ hxMin_nn) hρ hfix hf
    (fun k ↦ splitIter_succ m A P Q b 0 k) hlim

private lemma convergesRLinearly_min_of_Q_le {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q P' Q' : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) (hPQ' : IsLevelTwoSplitting A P' Q')
    {b xMin : V → ℝ} (hb : b ∈ nonnegOrthant V) (hxMin : IsMinNonnegSol A b xMin)
    (hQ_le : ∀ i j, Q i j ≤ Q' i j)
    (hlin' : ConvergesRLinearly (splitIter m A P' Q' b 0) xMin) :
    ConvergesRLinearly (splitIter m A P Q b 0) xMin := by
  obtain ⟨hxMin_nn, hxMin_eq, _⟩ := (isMinNonnegSol_iff A b xMin).mp hxMin
  have hSg := sg_nonempty_of_minSol hxMin
  have hxMin_Sg : xMin ∈ Sg A b :=
    (mem_Sg_iff A b xMin).mpr ⟨hxMin_nn, fun i ↦ (congrFun hxMin_eq i).ge⟩
  obtain ⟨_, _, hle_PQ, xMin1, _, hxMin1, _⟩ := thmminM hm hA hPQ hb hSg
  obtain rfl := hxMin.unique hxMin1
  obtain ⟨_, _, hle_PQ', xMin2, _, hxMin2, _⟩ := thmminM hm hA hPQ' hb hSg
  obtain rfl := hxMin.unique hxMin2
  have hcomp := ratecompm hm hA hb hSg hPQ' hPQ hQ_le
  refine convergesRLinearly_of_abs_le (fun k i ↦ ?_) hlin'
  have h1 := hcomp k i
  have h2 := hle_PQ xMin hxMin_Sg k i
  have h3 := hle_PQ' xMin hxMin_Sg k i
  rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h3)]
  linarith

private lemma convergesRLinearly_max_of_perronRoot_lt_one {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b x₀ xMax : V → ℝ}
    (hSl : (Sl A b).Nonempty) (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V)
    (hx₀ : x₀ ∈ posOrthant V) (hAx₀_pos : ∀ i, 0 < contract A x₀ i)
    (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (hρ : Matrix.perronRoot (splitDerivMatrix m A P Q xMax) < 1) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax := by
  obtain ⟨hPQ_eq, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  obtain ⟨hxMax_nn, hxMax_eq, _⟩ := (isMaxNonnegSol_iff A b xMax).mp hxMax
  obtain ⟨_, _, _, _, xMax', hlim, hxMax', _⟩ :=
    MMaxCon hm hA hPQ hSl hx₀ hAx₀_pos hAx₀_ge
  obtain rfl := hxMax.unique hxMax'
  have hfix := splitStep_fixedPt_of_sol hm hP hPQ_eq hxMax_nn hxMax_eq
  have hf := hasFDerivAt_splitStep hm hP hPQ_eq hxMax_pos hxMax_eq
  exact convergesRLinearly_of_hasFDerivAt_perronRoot_lt_one
    (splitDerivMatrix_nonneg hm hA.isZTensor hPQ hxMax_nn) hρ hfix hf
    (fun k ↦ splitIter_succ m A P Q b x₀ k) hlim

private lemma convergesRLinearly_max_of_Q_le {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor)
    {P Q P' Q' : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    (hPQ' : IsLevelTwoSplitting A P' Q') {b x₀ xMax : V → ℝ} (hSl : (Sl A b).Nonempty)
    (hxMax : IsMaxNonnegSol A b xMax) (hx₀ : x₀ ∈ posOrthant V)
    (hAx₀_pos : ∀ i, 0 < contract A x₀ i) (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (hQ_le : ∀ i j, Q i j ≤ Q' i j)
    (hlin' : ConvergesRLinearly (splitIter m A P' Q' b x₀) xMax) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax := by
  obtain ⟨hxMax_nn, hxMax_eq, _⟩ := (isMaxNonnegSol_iff A b xMax).mp hxMax
  have hxMax_Sl : xMax ∈ Sl A b :=
    (mem_Sl_iff A b xMax).mpr ⟨hxMax_nn, fun i ↦ (congrFun hxMax_eq i).le⟩
  obtain ⟨_, _, hy_le_PQ, _, xMax1, _, hxMax1, _⟩ :=
    MMaxCon hm hA hPQ hSl hx₀ hAx₀_pos hAx₀_ge
  obtain rfl := hxMax.unique hxMax1
  obtain ⟨_, _, hy_le_PQ', _, xMax2, _, hxMax2, _⟩ :=
    MMaxCon hm hA hPQ' hSl hx₀ hAx₀_pos hAx₀_ge
  obtain rfl := hxMax.unique hxMax2
  have hcomp := ratecompM hm hA hSl hPQ' hPQ hQ_le hx₀ hx₀ (fun _ ↦ le_rfl)
    ⟨hAx₀_pos, hAx₀_ge⟩ ⟨hAx₀_pos, hAx₀_ge⟩
  refine convergesRLinearly_of_abs_le (fun k i ↦ ?_) hlin'
  have h1 := hy_le_PQ xMax hxMax_Sl k i
  have h2 := hcomp k i
  have h3 := hy_le_PQ' xMax hxMax_Sl k i
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h3)]
  linarith

end Helpers

/-! ### Section 1: Minimal-solution linear convergence (`rateMin`) -/

section RateMin

/-- When `zeroSet b = Set.univ` (`b = 0`), the minimal-solution iteration stays identically zero
and converges R-linearly to the minimal nonnegative solution `0`. -/
theorem rateMin_of_zeroSet_eq_univ {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (A : Hypermatrix m V ℝ) (P Q : Matrix V V ℝ) {b : V → ℝ} (hb0 : zeroSet b = Set.univ) :
    IsMinNonnegSol A b 0 ∧ (splitIter m A P Q b 0 = fun _ ↦ 0) ∧
      ConvergesRLinearly (splitIter m A P Q b 0) 0 := by
  have hb_eq : b = 0 := funext fun i ↦ (mem_zeroSet_iff b i).mp (Set.eq_univ_iff_forall.mp hb0 i)
  have hmin : IsMinNonnegSol A b 0 :=
    (isMinNonnegSol_iff A b 0).mpr
      ⟨fun _ ↦ le_rfl, (contract_zero_vec hm A).trans hb_eq.symm, fun _ hy _ i ↦ hy i⟩
  have hpow_ne : (((m - 1 : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hseq : splitIter m A P Q b 0 = fun _ ↦ 0 := by
    funext k
    induction k with
    | zero => exact splitIter_zero m A P Q b 0
    | succ k ih =>
      rw [splitIter_succ, ih]
      ext i
      rw [splitStep_apply, contract_zero_vec hm _, hb_eq, add_zero, Matrix.mulVec_zero,
        Pi.zero_apply, Real.zero_rpow hpow_ne]
  exact ⟨hmin, hseq, hseq ▸ convergesRLinearly_const 0⟩

/-- For a `Z`-tensor (`2 ≤ m`), level-2 splitting `M(𝒜) = P - Q`, `b > 0`, and `Sg A b` nonempty,
the splitting iteration from `0` converges R-linearly to the unique nonnegative solution `xMin`. -/
theorem rateMin_of_zeroSet_eq_empty {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b : V → ℝ} (hb_pos : b ∈ posOrthant V)
    (hSg : (Sg A b).Nonempty) :
    ∃ xMin, IsMinNonnegSol A b xMin ∧ xMin ∈ posOrthant V ∧
      (∀ y ∈ nonnegOrthant V, contract A y = b → y = xMin) ∧
      Tendsto (splitIter m A P Q b 0) atTop (𝓝 xMin) ∧
      ConvergesRLinearly (splitIter m A P Q b 0) xMin := by
  have hb := posOrthant_subset_nonnegOrthant V hb_pos
  obtain ⟨_, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  obtain ⟨_, _, _, xMin, hlim, hxMin_sol, _⟩ := thmminM hm hA hPQ hb hSg
  obtain ⟨hxMin_nn, hxMin_eq, _⟩ := (isMinNonnegSol_iff A b xMin).mp hxMin_sol
  have hb_eq_pos : ∀ i, 0 < contract A xMin i := fun i ↦ congrFun hxMin_eq i ▸ hb_pos i
  have hxMin_pos := hA.pos_of_contract_pos_of_nonneg hm hxMin_nn hb_eq_pos
  have huniq : ∀ y ∈ nonnegOrthant V, contract A y = b → y = xMin := fun y hy hy_eq ↦
    hA.eq_of_contract_eq_of_pos hm hy hxMin_nn (hy_eq.trans hxMin_eq.symm) hb_eq_pos
  have hρ := perronRoot_splitDerivMatrix_lt_one_of_pos_inv_mulVec hm hA hPQ hxMin_pos hxMin_eq
    fun i ↦ mulVec_inv_pos_of_pos_entry hP hb (hb_pos i)
  exact ⟨xMin, hxMin_sol, hxMin_pos, huniq, hlim,
    convergesRLinearly_min_of_perronRoot_lt_one hm hA hPQ hb hxMin_sol hxMin_pos hρ⟩

/-- Condition (a) for minimal-solution R-linear convergence on the reduced equation:
if `xMin > 0` and `P⁻¹ *ᵥ b > 0`, then `splitIter m A P Q b 0` converges R-linearly to `xMin`. -/
theorem rateMin_of_pos_inv_mulVec {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b xMin : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hxMin : IsMinNonnegSol A b xMin) (hxMin_pos : xMin ∈ posOrthant V)
    (hPb : ∀ i, 0 < (P⁻¹ *ᵥ b) i) :
    ConvergesRLinearly (splitIter m A P Q b 0) xMin :=
  convergesRLinearly_min_of_perronRoot_lt_one hm hA hPQ hb hxMin hxMin_pos
    (perronRoot_splitDerivMatrix_lt_one_of_pos_inv_mulVec hm hA hPQ hxMin_pos
      ((isMinNonnegSol_iff A b xMin).mp hxMin).2.1 hPb)

/-- Condition (b) for minimal-solution R-linear convergence on the reduced equation:
if `xMin > 0` and `P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1` is irreducible,
then `splitIter m A P Q b 0` converges R-linearly to `xMin`. -/
theorem rateMin_of_isIrreducible {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b xMin : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hxMin : IsMinNonnegSol A b xMin) (hxMin_pos : xMin ∈ posOrthant V)
    (hirr : (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1).IsIrreducible) :
    ConvergesRLinearly (splitIter m A P Q b 0) xMin := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact convergesRLinearly_of_isEmpty _ xMin
  · exact convergesRLinearly_min_of_perronRoot_lt_one hm hA hPQ hb hxMin hxMin_pos
      (perronRoot_splitDerivMatrix_lt_one_of_isIrreducible hm hA hPQ hb
        (ne_zero_of_isMinNonnegSol_pos hm hxMin hxMin_pos) hxMin_pos
        ((isMinNonnegSol_iff A b xMin).mp hxMin).2.1 hirr)

/-- Condition (c) for minimal-solution R-linear convergence on the reduced equation:
if `xMin > 0`, `diag(𝒜) > 0`, all diagonal entries of `𝒜` lie in `P`, and
`contractMatrix (semiSymmetrize (diagonalTensor m (diag 𝒜) - 𝒜)) 1` is strictly lower or upper
triangular, then `splitIter m A P Q b 0` converges R-linearly to `xMin`. -/
theorem rateMin_of_isStrictlyTriangular {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    (hdiag : ∀ i, 0 < A fun _ ↦ i) {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    (hP_diag : ∀ i, P i i = A fun _ ↦ i) {b xMin : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hxMin : IsMinNonnegSol A b xMin) (hxMin_pos : xMin ∈ posOrthant V)
    (htri :
      let B := diagonalTensor m (fun i ↦ A fun _ ↦ i) - A
      let L := contractMatrix (semiSymmetrize B) 1
      (L.IsLowerTriangular ∧ ∀ i, L i i = 0) ∨ (L.IsUpperTriangular ∧ ∀ i, L i i = 0)) :
    ConvergesRLinearly (splitIter m A P Q b 0) xMin := by
  let D := diagMatrix A
  let QJ := D - A.majorizationMatrix
  have hDQ := isLevelTwoSplitting_jacobi hm hA hdiag
  have hρJ : Matrix.perronRoot (splitDerivMatrix m A D QJ xMin) < 1 :=
    (perronRoot_splitDerivMatrix_eq_zero_of_isStrictlyTriangular hm hA hdiag hxMin_pos htri) ▸
      zero_lt_one
  exact convergesRLinearly_min_of_Q_le hm hA hPQ hDQ hb hxMin
    (splitTensor_Q_le_diagMatrix hPQ hP_diag)
    (convergesRLinearly_min_of_perronRoot_lt_one hm hA hDQ hb hxMin hxMin_pos hρJ)

/-- Condition (d) for minimal-solution R-linear convergence on the reduced equation:
if `xMin > 0` and every `i ∈ zeroSet b` connects via a nonzero entry `A idx ≠ 0` (`idx 0 = i`)
to some coordinate outside `zeroSet b`, then `splitIter m A P Q b 0` converges R-linearly to
`xMin` for any level-2 splitting. -/
theorem rateMin_of_nonzero_off_I0 {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b xMin : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hxMin : IsMinNonnegSol A b xMin) (hxMin_pos : xMin ∈ posOrthant V)
    (hd : ∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
      (∃ l : Fin m, l ≠ ⟨0, by omega⟩ ∧ b (idx l) ≠ 0) ∧ A idx ≠ 0) :
    ConvergesRLinearly (splitIter m A P Q b 0) xMin := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact convergesRLinearly_of_isEmpty _ xMin
  · have hb0 := ne_zero_of_isMinNonnegSol_pos hm hxMin hxMin_pos
    let D := Matrix.diagonal fun i ↦ P i i
    let Qp := D - A.majorizationMatrix
    obtain ⟨hDQp, hQ_le, _⟩ := isLevelTwoSplitting_diagPart hm hA hPQ
    have hD_diag : ∀ i j, i ≠ j → D i j = 0 := fun i j hij ↦ Matrix.diagonal_apply_ne _ hij
    have hρD := perronRoot_splitDerivMatrix_lt_one_of_nonzero_off_I0 hm hA hDQp hD_diag hb hb0
      hxMin_pos ((isMinNonnegSol_iff A b xMin).mp hxMin).2.1 hd
    exact convergesRLinearly_min_of_Q_le hm hA hPQ hDQp hb hxMin hQ_le
      (convergesRLinearly_min_of_perronRoot_lt_one hm hA hDQp hb hxMin hxMin_pos hρD)

/-- Combined reduced-equation R-linear convergence for the minimal nonnegative solution under
any of conditions (a), (b), (c), or (d). -/
theorem rateMin_of_reduced_cases {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) (hdiag : ∀ i, 0 < A fun _ ↦ i)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b xMin : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hxMin : IsMinNonnegSol A b xMin) (hxMin_pos : xMin ∈ posOrthant V)
    (hcond :
      (∀ i, 0 < (P⁻¹ *ᵥ b) i) ∨
      (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1).IsIrreducible ∨
      ((∀ i, P i i = A fun _ ↦ i) ∧
        let B := diagonalTensor m (fun i ↦ A fun _ ↦ i) - A
        let L := contractMatrix (semiSymmetrize B) 1
        (L.IsLowerTriangular ∧ ∀ i, L i i = 0) ∨ (L.IsUpperTriangular ∧ ∀ i, L i i = 0)) ∨
      (∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
        (∃ l : Fin m, l ≠ ⟨0, by omega⟩ ∧ b (idx l) ≠ 0) ∧ A idx ≠ 0)) :
    ConvergesRLinearly (splitIter m A P Q b 0) xMin := by
  rcases hcond with hPinv | hIrr | ⟨hP_diag, hTri⟩ | hD
  · exact rateMin_of_pos_inv_mulVec hm hA hPQ hb hxMin hxMin_pos hPinv
  · exact rateMin_of_isIrreducible hm hA hPQ hb hxMin hxMin_pos hIrr
  · exact rateMin_of_isStrictlyTriangular hm hA hdiag hPQ hP_diag hb hxMin hxMin_pos hTri
  · exact rateMin_of_nonzero_off_I0 hm hA hPQ hb hxMin hxMin_pos hD

/-- If `x₀ ∈ nonnegOrthant V` lies coordinatewise below the minimal nonnegative solution `xMin`
and the iteration from `0` converges R-linearly to `xMin`, then the iteration from `x₀` also
converges R-linearly to `xMin`. -/
theorem convergesRLinearly_splitIter_of_nonneg_le_minSol {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsZTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q) {b x₀ xMin : V → ℝ}
    (hb : b ∈ nonnegOrthant V) (hx₀ : x₀ ∈ nonnegOrthant V) (hx₀_le : ∀ i, x₀ i ≤ xMin i)
    (hxMin : IsMinNonnegSol A b xMin)
    (h0_lin : ConvergesRLinearly (splitIter m A P Q b 0) xMin) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMin := by
  obtain ⟨hxMin_nn, hxMin_eq, _⟩ := (isMinNonnegSol_iff A b xMin).mp hxMin
  obtain ⟨hx0_nn, _, _, xMin', _, hxMin', _⟩ := thmminM hm hA hPQ hb (sg_nonempty_of_minSol hxMin)
  obtain rfl := hxMin.unique hxMin'
  obtain ⟨_, hP, hQ⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  have hL_nn := splitTensor_nonneg hm hA hQ
  have hfix := (splitStep_fixedPt_iff_of_nonneg hm hA hPQ hb hxMin_nn).mpr hxMin_eq
  have harg : ∀ {u}, u ∈ nonnegOrthant V →
      ∀ i, 0 ≤ (P⁻¹ *ᵥ (contract (splitTensor m A Q) u + b)) i := fun hu ↦
    hP.isEntrywiseNonneg_inv.mulVec_nonneg fun j ↦ add_nonneg (contract_nonneg hL_nn hu j) (hb j)
  have hbounds : ∀ k, splitIter m A P Q b x₀ k ∈ nonnegOrthant V ∧
      (∀ i, splitIter m A P Q b 0 k i ≤ splitIter m A P Q b x₀ k i) ∧
      (∀ i, splitIter m A P Q b x₀ k i ≤ xMin i) := by
    intro k
    induction k with
    | zero => simp only [splitIter_zero, Pi.zero_apply]; exact ⟨hx₀, hx₀, hx₀_le⟩
    | succ k ih =>
      rcases ih with ⟨hzk_nn, hyk_le, hzk_le⟩
      refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [splitIter_succ]; exact splitStep_nonneg (harg hzk_nn)
      · rw [splitIter_succ, splitIter_succ]
        exact splitStep_mono_vec hm hA hPQ (hx0_nn k) hyk_le (harg (hx0_nn k)) i
      · rw [splitIter_succ, ← hfix]
        exact splitStep_mono_vec hm hA hPQ hzk_nn hzk_le (harg hzk_nn) i
  refine convergesRLinearly_of_abs_le (fun k i ↦ ?_) h0_lin
  obtain ⟨_, hlo, hhi⟩ := hbounds k
  rw [abs_of_nonpos (sub_nonpos.mpr (hhi i)),
    abs_of_nonpos (sub_nonpos.mpr ((hlo i).trans (hhi i)))]
  linarith [hlo i]

end RateMin

/-! ### Section 2: Maximal-solution linear convergence with positive limit (`rateMaxP`) -/

section RateMaxP

/-- Unconditional condition (a) for maximal-solution R-linear convergence (`xMax > 0`):
for arbitrary `b : V → ℝ` (not necessarily nonnegative), if `P⁻¹ *ᵥ b > 0`, then `splitIter`
converges R-linearly to `xMax`. -/
theorem rateMaxP_of_pos_inv_mulVec {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x₀ xMax : V → ℝ} (hSl : (Sl A b).Nonempty)
    (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V) (hx₀ : x₀ ∈ posOrthant V)
    (hAx₀_pos : ∀ i, 0 < contract A x₀ i) (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (hPb : ∀ i, 0 < (P⁻¹ *ᵥ b) i) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax :=
  convergesRLinearly_max_of_perronRoot_lt_one hm hA hPQ hSl hxMax hxMax_pos hx₀ hAx₀_pos
    hAx₀_ge (perronRoot_splitDerivMatrix_lt_one_of_pos_inv_mulVec hm hA.isZTensor hPQ hxMax_pos
      ((isMaxNonnegSol_iff A b xMax).mp hxMax).2.1 hPb)

/-- Unconditional condition (c) for maximal-solution R-linear convergence (`xMax > 0`):
for arbitrary `b : V → ℝ`, if all diagonal entries of `𝒜` lie in `P` and
`contractMatrix (semiSymmetrize (diagonalTensor m (diag 𝒜) - 𝒜)) 1` is strictly lower or upper
triangular, then `splitIter` converges R-linearly to `xMax`. -/
theorem rateMaxP_of_isStrictlyTriangular {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor)
    {P Q : Matrix V V ℝ} (hPQ : IsLevelTwoSplitting A P Q)
    (hP_diag : ∀ i, P i i = A fun _ ↦ i) {b x₀ xMax : V → ℝ} (hSl : (Sl A b).Nonempty)
    (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V) (hx₀ : x₀ ∈ posOrthant V)
    (hAx₀_pos : ∀ i, 0 < contract A x₀ i) (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (htri :
      let B := diagonalTensor m (fun i ↦ A fun _ ↦ i) - A
      let L := contractMatrix (semiSymmetrize B) 1
      (L.IsLowerTriangular ∧ ∀ i, L i i = 0) ∨ (L.IsUpperTriangular ∧ ∀ i, L i i = 0)) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax := by
  let D := diagMatrix A
  let QJ := D - A.majorizationMatrix
  have hdiag := hA.diag_pos hm
  have hDQ := isLevelTwoSplitting_jacobi hm hA.isZTensor hdiag
  have hρJ : Matrix.perronRoot (splitDerivMatrix m A D QJ xMax) < 1 :=
    (perronRoot_splitDerivMatrix_eq_zero_of_isStrictlyTriangular hm hA.isZTensor hdiag hxMax_pos
      htri) ▸ zero_lt_one
  exact convergesRLinearly_max_of_Q_le hm hA hPQ hDQ hSl hxMax hx₀ hAx₀_pos hAx₀_ge
    (splitTensor_Q_le_diagMatrix hPQ hP_diag)
    (convergesRLinearly_max_of_perronRoot_lt_one hm hA hDQ hSl hxMax hxMax_pos hx₀ hAx₀_pos
      hAx₀_ge hρJ)

/-- Condition (b) for maximal-solution R-linear convergence (`xMax > 0`, repaired with
`b ∈ nonnegOrthant V`): if `P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1` is
irreducible, then `splitIter` converges R-linearly to `xMax`. -/
theorem rateMaxP_of_isIrreducible {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x₀ xMax : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hSl : (Sl A b).Nonempty) (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V)
    (hx₀ : x₀ ∈ posOrthant V) (hAx₀_pos : ∀ i, 0 < contract A x₀ i)
    (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (hirr : (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1).IsIrreducible) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact convergesRLinearly_of_isEmpty _ xMax
  · exact convergesRLinearly_max_of_perronRoot_lt_one hm hA hPQ hSl hxMax hxMax_pos hx₀ hAx₀_pos
      hAx₀_ge (perronRoot_splitDerivMatrix_lt_one_of_isIrreducible hm hA.isZTensor hPQ hb
        (ne_zero_of_isMaxNonnegSol_pos hm hA hxMax hxMax_pos) hxMax_pos
        ((isMaxNonnegSol_iff A b xMax).mp hxMax).2.1 hirr)

/-- Condition (d) for maximal-solution R-linear convergence (`xMax > 0`, repaired with
`b ∈ nonnegOrthant V`): if every `i ∈ zeroSet b` connects via a nonzero entry `A idx ≠ 0`
(`idx 0 = i`) to some coordinate outside `zeroSet b`, then `splitIter` converges R-linearly to
`xMax` for any level-2 splitting. -/
theorem rateMaxP_of_nonzero_off_I0 {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x₀ xMax : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hSl : (Sl A b).Nonempty) (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V)
    (hx₀ : x₀ ∈ posOrthant V) (hAx₀_pos : ∀ i, 0 < contract A x₀ i)
    (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (hd : ∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
      (∃ l : Fin m, l ≠ ⟨0, by omega⟩ ∧ b (idx l) ≠ 0) ∧ A idx ≠ 0) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact convergesRLinearly_of_isEmpty _ xMax
  · have hb0 := ne_zero_of_isMaxNonnegSol_pos hm hA hxMax hxMax_pos
    let D := Matrix.diagonal fun i ↦ P i i
    let Qp := D - A.majorizationMatrix
    obtain ⟨hDQp, hQ_le, _⟩ := isLevelTwoSplitting_diagPart hm hA.isZTensor hPQ
    have hD_diag : ∀ i j, i ≠ j → D i j = 0 := fun i j hij ↦ Matrix.diagonal_apply_ne _ hij
    have hρD := perronRoot_splitDerivMatrix_lt_one_of_nonzero_off_I0 hm hA.isZTensor hDQp hD_diag hb
      hb0 hxMax_pos ((isMaxNonnegSol_iff A b xMax).mp hxMax).2.1 hd
    exact convergesRLinearly_max_of_Q_le hm hA hPQ hDQp hSl hxMax hx₀ hAx₀_pos hAx₀_ge hQ_le
      (convergesRLinearly_max_of_perronRoot_lt_one hm hA hDQp hSl hxMax hxMax_pos hx₀ hAx₀_pos
        hAx₀_ge hρD)

/-- Combined maximal-solution R-linear convergence when `xMax > 0` (`main.tex` Theorem 14,
lines 640–653): conditions (a) and (c) hold unconditionally for arbitrary `b : V → ℝ`, while
conditions (b) and (d) carry the sharp repaired hypothesis `b ∈ nonnegOrthant V`. -/
theorem rateMaxP {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x₀ xMax : V → ℝ}
    (hSl : (Sl A b).Nonempty) (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V)
    (hx₀ : x₀ ∈ posOrthant V) (hAx₀_pos : ∀ i, 0 < contract A x₀ i)
    (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (hcond :
      (∀ i, 0 < (P⁻¹ *ᵥ b) i) ∨
      (b ∈ nonnegOrthant V ∧
        (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1).IsIrreducible) ∨
      ((∀ i, P i i = A fun _ ↦ i) ∧
        let B := diagonalTensor m (fun i ↦ A fun _ ↦ i) - A
        let L := contractMatrix (semiSymmetrize B) 1
        (L.IsLowerTriangular ∧ ∀ i, L i i = 0) ∨ (L.IsUpperTriangular ∧ ∀ i, L i i = 0)) ∨
      (b ∈ nonnegOrthant V ∧
        ∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
          (∃ l : Fin m, l ≠ ⟨0, by omega⟩ ∧ b (idx l) ≠ 0) ∧ A idx ≠ 0)) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax := by
  rcases hcond with hPinv | ⟨hb, hIrr⟩ | ⟨hP_diag, hTri⟩ | ⟨hb, hD⟩
  · exact rateMaxP_of_pos_inv_mulVec hm hA hPQ hSl hxMax hxMax_pos hx₀ hAx₀_pos hAx₀_ge hPinv
  · exact rateMaxP_of_isIrreducible hm hA hPQ hb hSl hxMax hxMax_pos hx₀ hAx₀_pos hAx₀_ge hIrr
  · exact rateMaxP_of_isStrictlyTriangular hm hA hPQ hP_diag hSl hxMax hxMax_pos hx₀ hAx₀_pos
      hAx₀_ge hTri
  · exact rateMaxP_of_nonzero_off_I0 hm hA hPQ hb hSl hxMax hxMax_pos hx₀ hAx₀_pos hAx₀_ge hD

end RateMaxP

/-! ### Section 3: Reduction theorems (`rateMin_reduction`, `rateMax_reduction`, `LiRed`) -/

section ReductionTheorems

/-- Finite zero-pattern stabilization and principal subtensor reduction for the minimal-solution
iteration starting from `0` when `b ∈ nonnegOrthant V` and `b ≠ 0`. -/
theorem rateMin_reduction {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsZTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b : V → ℝ} (hb : b ∈ nonnegOrthant V) (hb0 : b ≠ 0)
    (hSg : (Sg A b).Nonempty) :
    let x := splitIter m A P Q b 0
    ∃ xMin, IsMinNonnegSol A b xMin ∧ Tendsto x atTop (𝓝 xMin) ∧
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ Fintype.card V ∧
        SameZeroPattern (x k₀) (x (k₀ + 1)) ∧
        (∀ j < k₀, ¬ SameZeroPattern (x j) (x (j + 1))) ∧
        let I := zeroSet (x k₀)
        let I_c : Set V := Iᶜ
        let _ : Fintype I_c := Fintype.ofFinite I_c
        (∀ k, k₀ ≤ k → SameZeroPattern (x k) (x k₀)) ∧
        SameZeroPattern xMin (x k₀) ∧
        I ⊆ zeroSet b ∧
        IsReducibleWrt (by omega : 0 < m) A I ∧
        (A.subtensor I_c).IsZTensor ∧
        b ∘ (Subtype.val : I_c → V) ∈ nonnegOrthant I_c ∧
        b ∘ (Subtype.val : I_c → V) ≠ 0 ∧
        IsLevelTwoSplitting (A.subtensor I_c) (P.submatrix Subtype.val Subtype.val)
          (Q.submatrix Subtype.val Subtype.val) ∧
        (∀ n : ℕ, (x (k₀ + n)) ∘ (Subtype.val : I_c → V) =
          splitIter m (A.subtensor I_c) (P.submatrix Subtype.val Subtype.val)
            (Q.submatrix Subtype.val Subtype.val) (b ∘ (Subtype.val : I_c → V))
            ((x k₀) ∘ (Subtype.val : I_c → V)) n) ∧
        (xMin ∘ (Subtype.val : I_c → V)) ∈ posOrthant I_c ∧
        IsMinNonnegSol (A.subtensor I_c) (b ∘ (Subtype.val : I_c → V))
          (xMin ∘ (Subtype.val : I_c → V)) ∧
        (∀ j : I_c, 0 < A.subtensor I_c fun _ ↦ j) ∧
        (ConvergesRLinearly x xMin ↔
          ConvergesRLinearly (fun n ↦ (x (k₀ + n)) ∘ (Subtype.val : I_c → V))
            (xMin ∘ (Subtype.val : I_c → V))) := by
  intro x
  obtain ⟨_, hP, _⟩ := (isLevelTwoSplitting_iff A P Q).mp hPQ
  obtain ⟨hx_nn, hx_mono, hle_Sg, xMin, hlim, hxMin_sol, _⟩ := thmminM hm hA hPQ hb hSg
  obtain ⟨hxMin_nn, hxMin_eq, hxMin_least⟩ := (isMinNonnegSol_iff A b xMin).mp hxMin_sol
  obtain ⟨k₀, hk₀_le, hsame_k₀, hmin_k₀⟩ := exists_sameZeroPattern_step_mono hx_nn hx_mono
  have hx1_pos_of_b : ∀ i, 0 < b i → 0 < x 1 i := fun i hbi ↦ by
    have hx1_eq : x 1 i = ((P⁻¹ *ᵥ b) i) ^ (((m - 1 : ℕ) : ℝ)⁻¹) := by
      dsimp only [x]
      rw [splitIter_succ, splitIter_zero, splitStep_apply,
        contract_zero_vec hm (splitTensor m A Q), zero_add]
    exact hx1_eq ▸ Real.rpow_pos_of_pos (mulVec_inv_pos_of_pos_entry hP hb hbi) _
  have hx1_ne0 : x 1 ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb0
    exact (hx1_pos_of_b i₀ (lt_of_le_of_ne (hb i₀) (Ne.symm hi₀))).ne' (congrFun h0 i₀)
  have hk₀_ge1 := one_le_of_zero_ne_one (splitIter_zero m A P Q b 0) hx1_ne0 hsame_k₀
  have hsame_ge := sameZeroPattern_splitIter_ge hm hA hPQ hb (fun _ ↦ le_rfl) hsame_k₀
  have hsame_min := sameZeroPattern_tendsto_of_mono (hx_nn k₀) hx_mono hlim hsame_ge
  let I := zeroSet (x k₀)
  let I_c : Set V := Iᶜ
  let _ : Fintype I_c := Fintype.ofFinite I_c
  have hx_mono_le : ∀ a c, a ≤ c → ∀ i, x a i ≤ x c i := fun a c hac i ↦ by
    induction hac with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hx_mono _ i)
  have hI_sub_I0 : I ⊆ zeroSet b := fun i hi ↦ (mem_zeroSet_iff b i).mpr <| by
    by_contra hbi0
    have h1 := hx1_pos_of_b i (lt_of_le_of_ne (hb i) (Ne.symm hbi0))
    have h2 := hx_mono_le 1 k₀ hk₀_ge1 i
    have h3 : x k₀ i = 0 := (mem_zeroSet_iff (x k₀) i).mp hi
    linarith
  have hred : IsReducibleWrt (by omega : 0 < m) A I :=
    (reducibility_of_sameZeroPattern_step hm hA hPQ hb (hx_nn k₀)
      (by simpa [x, splitIter_succ] using hsame_k₀)).1
  have hA_sub := hA.subtensor I_c
  have hb_sub : b ∘ (Subtype.val : I_c → V) ∈ nonnegOrthant I_c := fun j ↦ hb j.1
  have hb0_sub := subtensor_ne_zero_of_subset_zeroSet hb0 hI_sub_I0
  have hPQ_sub := hPQ.subtensor I_c
  have hiter_sub :=
    splitIter_subtensor_eq_of_sameZeroPattern hm hA hPQ hb (fun _ ↦ le_rfl) hsame_ge I_c rfl
  have hxMin_zero : ∀ i ∉ I_c, xMin i = 0 := fun i hi ↦
    eq_zero_of_sameZeroPattern_compl hsame_min hi
  have hx_zero : ∀ k, k₀ ≤ k → ∀ i ∉ I_c, x k i = 0 := fun k hk i hi ↦
    eq_zero_of_sameZeroPattern_compl (hsame_ge k hk) hi
  have hxHatMin_pos : (xMin ∘ (Subtype.val : I_c → V)) ∈ posOrthant I_c := fun j ↦
    lt_of_le_of_ne (hxMin_nn j.1)
      (Ne.symm fun h0 ↦ j.2 ((mem_zeroSet_iff (x k₀) j.1).mpr
        (((sameZeroPattern_iff xMin (x k₀)).mp hsame_min j.1).mp h0)))
  have hxHatMin_sol : IsMinNonnegSol (A.subtensor I_c) (b ∘ (Subtype.val : I_c → V))
      (xMin ∘ (Subtype.val : I_c → V)) := by
    rw [isMinNonnegSol_iff]
    refine ⟨fun j ↦ hxMin_nn j.1, ?_, fun y hy hy_sol j ↦ ?_⟩
    · ext j
      rw [← contract_subtensor_eq_of_zero_compl hm A I_c hxMin_zero j,
        congrFun hxMin_eq j.1, Function.comp_apply]
    · have hz_sol := contract_zeroExtend_of_isReducibleWrt hm hred hI_sub_I0 y hy_sol
      calc (xMin ∘ (Subtype.val : I_c → V)) j = xMin j.1 := rfl
        _ ≤ zeroExtend I_c y j.1 := hxMin_least _ (zeroExtend_mem_nonnegOrthant hy) hz_sol j.1
        _ = y j := zeroExtend_of_mem j.2
  have hdiag_sub : ∀ j : I_c, 0 < A.subtensor I_c fun _ ↦ j := fun j ↦ by
    rw [subtensor_apply]
    exact pos_diag_reduced_of_minSol hm hA hPQ hb hxMin_nn hxMin_eq
      (hle_Sg xMin ((mem_Sg_iff A b xMin).mpr ⟨hxMin_nn, fun i ↦ (congrFun hxMin_eq i).ge⟩))
      hlim (hxHatMin_pos j)
  exact ⟨xMin, hxMin_sol, hlim, k₀, hk₀_ge1, hk₀_le, hsame_k₀, hmin_k₀, hsame_ge, hsame_min,
    hI_sub_I0, hred, hA_sub, hb_sub, hb0_sub, hPQ_sub, hiter_sub, hxHatMin_pos, hxHatMin_sol,
    hdiag_sub, convergesRLinearly_subtensor_iff I_c hx_zero hxMin_zero⟩

/-- Finite zero-pattern stabilization and principal subtensor reduction for the maximal-solution
iteration when `A` is a nonsingular `M`-tensor and `b ∈ nonnegOrthant V` is nonzero. -/
theorem rateMax_reduction {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x₀ : V → ℝ} (hb : b ∈ nonnegOrthant V) (hb0 : b ≠ 0)
    (hx₀ : x₀ ∈ posOrthant V) (hAx₀_pos : ∀ i, 0 < contract A x₀ i)
    (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i) :
    let x := splitIter m A P Q b x₀
    ∃ xMax, IsMaxNonnegSol A b xMax ∧ Tendsto x atTop (𝓝 xMax) ∧
      ∃ k₀ : ℕ, k₀ ≤ Fintype.card V - 1 ∧
        SameZeroPattern (x k₀) (x (k₀ + 1)) ∧
        (∀ j < k₀, ¬ SameZeroPattern (x j) (x (j + 1))) ∧
        let I := zeroSet (x k₀)
        let I_c : Set V := Iᶜ
        let _ : Fintype I_c := Fintype.ofFinite I_c
        (∀ k, k₀ ≤ k → SameZeroPattern (x k) (x k₀)) ∧
        I ⊆ zeroSet b ∧
        IsReducibleWrt (by omega : 0 < m) A I ∧
        (A.subtensor I_c).IsNonsingularMTensor ∧
        IsLevelTwoSplitting (A.subtensor I_c) (P.submatrix Subtype.val Subtype.val)
          (Q.submatrix Subtype.val Subtype.val) ∧
        b ∘ (Subtype.val : I_c → V) ∈ nonnegOrthant I_c ∧
        b ∘ (Subtype.val : I_c → V) ≠ 0 ∧
        (∀ n : ℕ, (x (k₀ + n)) ∘ (Subtype.val : I_c → V) =
          splitIter m (A.subtensor I_c) (P.submatrix Subtype.val Subtype.val)
            (Q.submatrix Subtype.val Subtype.val) (b ∘ (Subtype.val : I_c → V))
            ((x k₀) ∘ (Subtype.val : I_c → V)) n) ∧
        IsMaxNonnegSol (A.subtensor I_c) (b ∘ (Subtype.val : I_c → V))
          (xMax ∘ (Subtype.val : I_c → V)) ∧
        (ConvergesRLinearly x xMax ↔
          ConvergesRLinearly (fun n ↦ (x (k₀ + n)) ∘ (Subtype.val : I_c → V))
            (xMax ∘ (Subtype.val : I_c → V))) := by
  intro x
  obtain ⟨_, hx_nn, hy_le, hanti, xMax, hlim, hxMax_sol, _⟩ :=
    MMaxCon hm hA hPQ (sl_nonempty_of_nonneg hm hb) hx₀ hAx₀_pos hAx₀_ge
  obtain ⟨hxMax_nn, hxMax_eq, hxMax_great⟩ := (isMaxNonnegSol_iff A b xMax).mp hxMax_sol
  have hxMax_Sl : xMax ∈ Sl A b :=
    (mem_Sl_iff A b xMax).mpr ⟨hxMax_nn, fun i ↦ (congrFun hxMax_eq i).le⟩
  have hxMax_ne0 : xMax ≠ 0 := fun hx0 ↦
    hb0 (hxMax_eq.symm.trans (hx0 ▸ contract_zero_vec hm A))
  have hx_ne0 : ∀ k, x k ≠ 0 := fun k hk0 ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxMax_ne0
    have hle : xMax i₀ ≤ x k i₀ := hy_le xMax hxMax_Sl k i₀
    linarith [lt_of_le_of_ne (hxMax_nn i₀) (Ne.symm hi₀),
      (congrFun hk0 i₀).trans (Pi.zero_apply i₀)]
  have hx0_pos : x 0 ∈ posOrthant V := by simpa [x, splitIter_zero] using hx₀
  obtain ⟨k₀, hk₀_le, hsame_k₀, hmin_k₀⟩ :=
    exists_sameZeroPattern_step_antitone hx_nn hanti hx0_pos hx_ne0
  have hsame_ge := sameZeroPattern_splitIter_ge hm hA.isZTensor hPQ hb
    (posOrthant_subset_nonnegOrthant V hx₀) hsame_k₀
  let I := zeroSet (x k₀)
  let I_c : Set V := Iᶜ
  let _ : Fintype I_c := Fintype.ofFinite I_c
  have hxMax_zero : ∀ i ∉ I_c, xMax i = 0 := fun i hi ↦
    le_antisymm ((hy_le xMax hxMax_Sl k₀ i).trans_eq
      ((mem_zeroSet_iff (x k₀) i).mp (Set.notMem_compl_iff.mp hi))) (hxMax_nn i)
  have hI_sub_I0 : I ⊆ zeroSet b := fun i hi ↦ (mem_zeroSet_iff b i).mpr <|
    b_eq_zero_of_isZTensor_of_sol_zero hm hA.isZTensor hb hxMax_nn hxMax_eq
      (hxMax_zero i (Set.notMem_compl_iff.mpr hi))
  have hred : IsReducibleWrt (by omega : 0 < m) A I :=
    (reducibility_of_sameZeroPattern_step hm hA.isZTensor hPQ hb (hx_nn k₀)
      (by simpa [x, splitIter_succ] using hsame_k₀)).1
  have hA_sub := hA.subtensor hm I_c
  have hPQ_sub := hPQ.subtensor I_c
  have hb_sub : b ∘ (Subtype.val : I_c → V) ∈ nonnegOrthant I_c := fun j ↦ hb j.1
  have hb0_sub := subtensor_ne_zero_of_subset_zeroSet hb0 hI_sub_I0
  have hiter_sub := splitIter_subtensor_eq_of_sameZeroPattern hm hA.isZTensor hPQ hb
    (posOrthant_subset_nonnegOrthant V hx₀) hsame_ge I_c rfl
  have hx_zero : ∀ k, k₀ ≤ k → ∀ i ∉ I_c, x k i = 0 := fun k hk i hi ↦
    eq_zero_of_sameZeroPattern_compl (hsame_ge k hk) hi
  have hxHatMax_sol : IsMaxNonnegSol (A.subtensor I_c) (b ∘ (Subtype.val : I_c → V))
      (xMax ∘ (Subtype.val : I_c → V)) := by
    rw [isMaxNonnegSol_iff]
    refine ⟨fun j ↦ hxMax_nn j.1, ?_, fun y hy hy_sol j ↦ ?_⟩
    · ext j
      rw [← contract_subtensor_eq_of_zero_compl hm A I_c hxMax_zero j,
        congrFun hxMax_eq j.1, Function.comp_apply]
    · have hz_sol := contract_zeroExtend_of_isReducibleWrt hm hred hI_sub_I0 y hy_sol
      calc y j = zeroExtend I_c y j.1 := (zeroExtend_of_mem j.2).symm
        _ ≤ xMax j.1 := hxMax_great _ (zeroExtend_mem_nonnegOrthant hy) hz_sol j.1
  exact ⟨xMax, hxMax_sol, hlim, k₀, hk₀_le, hsame_k₀, hmin_k₀, hsame_ge, hI_sub_I0, hred,
    hA_sub, hPQ_sub, hb_sub, hb0_sub, hiter_sub, hxHatMax_sol,
    convergesRLinearly_subtensor_iff I_c hx_zero hxMax_zero⟩

/-- Reduced-equation R-linear convergence for the maximal nonnegative solution when `xMax > 0`
and `b ∈ nonnegOrthant V` is nonzero, under any of conditions (a), (b), (c), or (d). -/
theorem rateMax {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {P Q : Matrix V V ℝ}
    (hPQ : IsLevelTwoSplitting A P Q) {b x₀ xMax : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (_hb0 : b ≠ 0) (hxMax : IsMaxNonnegSol A b xMax) (hxMax_pos : xMax ∈ posOrthant V)
    (hx₀ : x₀ ∈ posOrthant V) (hAx₀_pos : ∀ i, 0 < contract A x₀ i)
    (hAx₀_ge : ∀ i, b i ≤ contract A x₀ i)
    (hcond :
      (∀ i, 0 < (P⁻¹ *ᵥ b) i) ∨
      (P⁻¹ * contractMatrix (semiSymmetrize (splitTensor m A Q)) 1).IsIrreducible ∨
      ((∀ i, P i i = A fun _ ↦ i) ∧
        let B := diagonalTensor m (fun i ↦ A fun _ ↦ i) - A
        let L := contractMatrix (semiSymmetrize B) 1
        (L.IsLowerTriangular ∧ ∀ i, L i i = 0) ∨ (L.IsUpperTriangular ∧ ∀ i, L i i = 0)) ∨
      (∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
        (∃ l : Fin m, l ≠ ⟨0, by omega⟩ ∧ b (idx l) ≠ 0) ∧ A idx ≠ 0)) :
    ConvergesRLinearly (splitIter m A P Q b x₀) xMax := by
  rcases hcond with hPinv | hIrr | hTri | hD
  · exact rateMaxP hm hA hPQ (sl_nonempty_of_nonneg hm hb) hxMax hxMax_pos hx₀ hAx₀_pos hAx₀_ge
      (Or.inl hPinv)
  · exact rateMaxP hm hA hPQ (sl_nonempty_of_nonneg hm hb) hxMax hxMax_pos hx₀ hAx₀_pos hAx₀_ge
      (Or.inr (Or.inl ⟨hb, hIrr⟩))
  · exact rateMaxP hm hA hPQ (sl_nonempty_of_nonneg hm hb) hxMax hxMax_pos hx₀ hAx₀_pos hAx₀_ge
      (Or.inr (Or.inr (Or.inl hTri)))
  · exact rateMaxP hm hA hPQ (sl_nonempty_of_nonneg hm hb) hxMax hxMax_pos hx₀ hAx₀_pos hAx₀_ge
      (Or.inr (Or.inr (Or.inr ⟨hb, hD⟩)))

/-- Li–Guan–Xu reduction and maximal-reducibility characterization: for a nonsingular
`M`-tensor `A` and nonzero `b ≥ 0`, the zero set `I = zeroSet xMin` of the minimal nonnegative
solution satisfies `I ⊆ zeroSet b`, reduces the equation to `A.subtensor Iᶜ` where every
nonnegative solution is positive, extends every positive reduced solution to a nonnegative
solution, is reducible, is the largest reducible subset inside `zeroSet b`, and coincides with
the stabilized zero set from `rateMin_reduction` for every level-2 splitting. -/
theorem LiRed_and_largest_reducible {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonsingularMTensor) {b : V → ℝ} (hb : b ∈ nonnegOrthant V)
    (hb0 : b ≠ 0) :
    ∃ I : Set V,
      let I_c : Set V := Iᶜ
      let _ : Fintype I_c := Fintype.ofFinite I_c
      I ⊆ zeroSet b ∧
      (∀ y ∈ nonnegOrthant I_c,
        contract (A.subtensor I_c) y = b ∘ (Subtype.val : I_c → V) →
        y ∈ posOrthant I_c) ∧
      (∀ y ∈ posOrthant I_c,
        contract (A.subtensor I_c) y = b ∘ (Subtype.val : I_c → V) →
        zeroExtend I_c y ∈ nonnegOrthant V ∧ contract A (zeroExtend I_c y) = b) ∧
      IsReducibleWrt (by omega : 0 < m) A I ∧
      (∀ J : Set V, J ⊆ zeroSet b → IsReducibleWrt (by omega : 0 < m) A J → J ⊆ I) ∧
      ∀ {P Q : Matrix V V ℝ}, IsLevelTwoSplitting A P Q →
        ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ Fintype.card V ∧
          SameZeroPattern (splitIter m A P Q b 0 k₀) (splitIter m A P Q b 0 (k₀ + 1)) ∧
          (∀ j < k₀, ¬ SameZeroPattern (splitIter m A P Q b 0 j)
            (splitIter m A P Q b 0 (j + 1))) ∧
          I = zeroSet (splitIter m A P Q b 0 k₀) := by
  obtain ⟨u, hu_pos, _, hu_ge⟩ := hA.exists_pos_contract_pos_ge hm b
  have hSg : (Sg A b).Nonempty :=
    ⟨u, (mem_Sg_iff A b u).mpr ⟨posOrthant_subset_nonnegOrthant V hu_pos, hu_ge⟩⟩
  let D := diagMatrix A
  let QJ := D - A.majorizationMatrix
  have hDQ := isLevelTwoSplitting_jacobi hm hA.isZTensor (hA.diag_pos hm)
  obtain ⟨xMin, hxMin_sol, _, k₀, _, _, _, _, _, hsame_minJ, hI_sub_J, hredJ, _⟩ :=
    rateMin_reduction hm hA.isZTensor hDQ hb hb0 hSg
  obtain ⟨hxMin_nn, _, hxMin_least⟩ := (isMinNonnegSol_iff A b xMin).mp hxMin_sol
  let I := zeroSet xMin
  let I_c : Set V := Iᶜ
  let _ : Fintype I_c := Fintype.ofFinite I_c
  have hI_eq : I = zeroSet (splitIter m A D QJ b 0 k₀) :=
    (sameZeroPattern_iff_zeroSet_eq xMin _).mp hsame_minJ
  have hI_sub : I ⊆ zeroSet b := hI_eq ▸ hI_sub_J
  have hred : IsReducibleWrt (by omega : 0 < m) A I := hI_eq ▸ hredJ
  refine ⟨I, hI_sub, fun y hy hy_sol j ↦ ?_, fun y hy hy_sol ↦ ?_, hred,
    fun J hJ_sub hJ_red i hi ↦ ?_, fun {P Q} hPQ ↦ ?_⟩
  · have hz_sol := contract_zeroExtend_of_isReducibleWrt hm hred hI_sub y hy_sol
    have hpos := lt_of_le_of_ne (hxMin_nn j.1)
      (Ne.symm fun h0 ↦ j.2 ((mem_zeroSet_iff xMin j.1).mpr h0))
    exact hpos.trans_le <| by
      simpa [zeroExtend_of_mem j.2] using
        hxMin_least (zeroExtend I_c y) (zeroExtend_mem_nonnegOrthant hy) hz_sol j.1
  · exact ⟨zeroExtend_mem_nonnegOrthant (posOrthant_subset_nonnegOrthant I_c hy),
      contract_zeroExtend_of_isReducibleWrt hm hred hI_sub y hy_sol⟩
  · let J_c : Set V := Jᶜ
    let _ : Fintype J_c := Fintype.ofFinite J_c
    obtain ⟨v, hv⟩ := exists_isMinNonnegSol_of_isNonsingularMTensor hm (hA.subtensor hm J_c)
      fun j ↦ hb j.1
    obtain ⟨hv_nn, hv_eq, _⟩ := (isMinNonnegSol_iff _ _ v).mp hv
    have hle := hxMin_least (zeroExtend J_c v) (zeroExtend_mem_nonnegOrthant hv_nn)
      (contract_zeroExtend_of_isReducibleWrt hm hJ_red hJ_sub v hv_eq) i
    have hz0 : zeroExtend J_c v i = 0 := zeroExtend_of_notMem (by simpa [J_c] using hi)
    exact (mem_zeroSet_iff xMin i).mpr (le_antisymm (hle.trans_eq hz0) (hxMin_nn i))
  · obtain ⟨xMin', hxMin', _, k₀', hk₀'_ge, hk₀'_le, hsame', hmin', _, hsame_min', _⟩ :=
      rateMin_reduction hm hA.isZTensor hPQ hb hb0 hSg
    obtain rfl := hxMin_sol.unique hxMin'
    exact ⟨k₀', hk₀'_ge, hk₀'_le, hsame', hmin',
      (sameZeroPattern_iff_zeroSet_eq xMin _).mp hsame_min'⟩

end ReductionTheorems

/-! ### Section 4: Newton-method condition implies condition (d) -/

section LXG21Comparison

/-- On a reduced equation (`2 ≤ m`), the Newton-method condition of Li–Xie–Guo requiring all
tail indices `idx l` (`l ≠ 0`) to lie outside `zeroSet b` implies condition (d). -/
theorem lxg21_newton_implies_cond_d {m : ℕ} {V : Type*} (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} {b : V → ℝ}
    (hlxg : ∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
      (∀ l : Fin m, l ≠ ⟨0, by omega⟩ → b (idx l) ≠ 0) ∧ A idx ≠ 0) :
    ∀ i : V, b i = 0 → ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = i ∧
      (∃ l : Fin m, l ≠ ⟨0, by omega⟩ ∧ b (idx l) ≠ 0) ∧ A idx ≠ 0 := by
  intro i hbi
  obtain ⟨idx, h0, hall, hA⟩ := hlxg i hbi
  have h1_ne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h
  exact ⟨idx, h0, ⟨⟨1, by omega⟩, h1_ne, hall ⟨1, by omega⟩ h1_ne⟩, hA⟩

end LXG21Comparison

end Papers.arxiv_2210_15171
