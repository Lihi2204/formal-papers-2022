module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Arthur Sidorenko, "An
   Axiomatic Viewpoint on the Rogers--Veraart and Suzuki--Elsinger Models of Systemic Risk",
   arXiv:2212.13188 (v1), https://arxiv.org/abs/2212.13188v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13188.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equity Evaluation, Unique Solvability, and Lemma 2.1–2.2 (`arXiv:2212.13188`, Section 2)

Section 2 results on relative liabilities, clearing-pair axioms, equity evaluation operators
`G` and `G_+`, unique solvability and `[0, l]` monotonicity/convexity of `H(x)` (Lemma 2.1),
the uniform equity upper bound `K`, `V = G(p, V) = G_+(p, V)` on clearing pairs (Lemma 2.2), and
counterexamples to global affineness/monotonicity/convexity on `ℝ^N` (`arXiv:2212.13188v1`,
`Kabanov-Sidorenko.tex`, lines 147–233).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_13188

section LiabilitiesAndClearing

variable {ι : Type*} [Fintype ι]

/-- Total nominal liabilities are nonnegative when all bilateral liabilities are nonnegative. -/
theorem totalLiabilities_nonneg {lMat : Matrix ι ι ℝ} (hl : ∀ i j, 0 ≤ lMat i j) :
    0 ≤ totalLiabilities lMat := fun i ↦
  Finset.sum_nonneg fun j _ ↦ hl i j

/-- Relative liabilities are entrywise nonnegative when all nominal liabilities are nonnegative. -/
theorem relativeLiabilities_nonneg [DecidableEq ι] {lMat : Matrix ι ι ℝ}
    (hl : ∀ i j, 0 ≤ lMat i j) (i j : ι) :
    0 ≤ relativeLiabilities lMat i j := by
  simp only [relativeLiabilities_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hl i j) (totalLiabilities_nonneg hl i)

/-- Every row of `relativeLiabilities lMat` sums to `1`. -/
theorem sum_relativeLiabilities [DecidableEq ι] (lMat : Matrix ι ι ℝ) (i : ι) :
    ∑ j, relativeLiabilities lMat i j = 1 := by
  by_cases h0 : totalLiabilities lMat i = 0
  · simp only [relativeLiabilities_apply, h0, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [relativeLiabilities_apply, h0, ↓reduceIte, ← Finset.sum_div]
    exact div_self h0

/-- The relative liabilities matrix of nonnegative bilateral debts is row-stochastic. -/
theorem relativeLiabilities_mem_rowStochastic [DecidableEq ι] {lMat : Matrix ι ι ℝ}
    (hl : ∀ i j, 0 ≤ lMat i j) :
    relativeLiabilities lMat ∈ Matrix.rowStochastic ℝ ι :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨relativeLiabilities_nonneg hl, sum_relativeLiabilities lMat⟩

/-- The relative liabilities matrix of nonnegative bilateral debts is row-substochastic. -/
theorem relativeLiabilities_isRowSubstochastic [DecidableEq ι] {lMat : Matrix ι ι ℝ}
    (hl : ∀ i j, 0 ≤ lMat i j) :
    (relativeLiabilities lMat).IsRowSubstochastic :=
  Matrix.IsRowSubstochastic.of_mem_rowStochastic (relativeLiabilities_mem_rowStochastic hl)

/-- Diagonal entry `π^{ii} = 1` characterizes banks with zero total interbank debt (`l^i = 0`)
when `l^{ii} = 0` (`line 154`). -/
theorem relativeLiabilities_diag_eq_one_iff [DecidableEq ι] {lMat : Matrix ι ι ℝ}
    (hdiag : ∀ i, lMat i i = 0) (i : ι) :
    relativeLiabilities lMat i i = 1 ↔ totalLiabilities lMat i = 0 := by
  by_cases h0 : totalLiabilities lMat i = 0
  · simp only [relativeLiabilities_apply, h0, ↓reduceIte]
  · simp only [relativeLiabilities_apply, h0, ↓reduceIte, hdiag i, zero_div, zero_ne_one]

/-- Diagonal entry `π^{ii} = 1` characterizes banks with no interbank debts (`∀ j, l^{ij} = 0`)
when `l^{ij} ≥ 0` and `l^{ii} = 0` (`line 154`). -/
theorem relativeLiabilities_diag_eq_one_iff_forall_zero [DecidableEq ι] {lMat : Matrix ι ι ℝ}
    (hl : ∀ i j, 0 ≤ lMat i j) (hdiag : ∀ i, lMat i i = 0) (i : ι) :
    relativeLiabilities lMat i i = 1 ↔ ∀ j, lMat i j = 0 := by
  rw [relativeLiabilities_diag_eq_one_iff hdiag i, totalLiabilities_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hl i j]
  simp only [Finset.mem_univ, forall_true_left]

/-- Nonnegativity `0 ≤ V` in `IsClearingPair` is redundant given limited liability and the
equity evaluation rule (`line 181`). -/
theorem isClearingPair_iff_without_nonneg {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    {p V : ι → ℝ} :
    IsClearingPair e l P Θ α β γ p V ↔
      p ∈ Set.Icc 0 l ∧
        (∀ i, p i ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i) ∧
        (∀ i, p i = l i ∨ p i = α * e i + β * (Pᵀ *ᵥ p) i + γ * (Θᵀ *ᵥ V) i) ∧
        (∀ i, V i = if p i = l i then e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - p i else 0) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hp, hll, hprio, heq⟩ ↦ ⟨hp, fun i ↦ ?_, hll, hprio, heq⟩⟩
  rw [heq i]
  split_ifs
  · exact sub_nonneg.mpr (hll i)
  · exact le_rfl

end LiabilitiesAndClearing

section EquityMaps

variable {ι : Type*} [Fintype ι]

/-- Every coordinate of `equityMapPos` is nonnegative. -/
theorem equityMapPos_nonneg (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) :
    0 ≤ equityMapPos e l P Θ x V := fun i ↦ by
  simp only [equityMapPos_apply]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- `equityMapPos` is monotone in `V` when `Θ` is entrywise nonnegative. -/
theorem equityMapPos_mono_right {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hΘ : ∀ i j, 0 ≤ Θ i j) (x : ι → ℝ) {V₁ V₂ : ι → ℝ} (hV : V₁ ≤ V₂) :
    equityMapPos e l P Θ x V₁ ≤ equityMapPos e l P Θ x V₂ := fun i ↦ by
  simp only [equityMapPos_apply]
  split_ifs
  · have hΘV : (Θᵀ *ᵥ V₁) i ≤ (Θᵀ *ᵥ V₂) i :=
      Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ b a) hV i
    exact max_le_max_right 0 (by linarith)
  · exact le_rfl

end EquityMaps

section Lemmas21And22

private noncomputable def indicatorDiag {ι : Type*} [DecidableEq ι] (I : Set ι)
    [DecidablePred (· ∈ I)] : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ I then (1 : ℝ) else 0

private lemma indicatorDiag_transpose {ι : Type*} [DecidableEq ι] (I : Set ι)
    [DecidablePred (· ∈ I)] : (indicatorDiag I)ᵀ = indicatorDiag I := by
  ext a b; by_cases hab : a = b <;> simp [indicatorDiag, hab, eq_comm]

private lemma mul_indicatorDiag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Matrix ι ι ℝ}
    (hΘ : ∀ i j, 0 ≤ Θ i j) (I : Set ι) [DecidablePred (· ∈ I)] :
    (Θ * indicatorDiag I).IsEntrywiseNonneg := fun i j ↦ by
  dsimp only [indicatorDiag]; rw [Matrix.mul_diagonal]
  by_cases hj : j ∈ I <;> simp [hj, hΘ i j]

private lemma perronRoot_mul_indicatorDiag_transpose_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (I : Set ι) [DecidablePred (· ∈ I)] :
    Matrix.perronRoot (Θ * indicatorDiag I)ᵀ < 1 := by
  rw [Matrix.perronRoot_transpose]
  refine hΘ.perronRoot_lt_one_of_le hEig (mul_indicatorDiag_nonneg hΘ.nonneg I) fun i j ↦ ?_
  dsimp only [indicatorDiag]; rw [Matrix.mul_diagonal]
  by_cases hj : j ∈ I <;> simp [hj, hΘ.nonneg i j]

private lemma transpose_mul_indicatorDiag_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Θ : Matrix ι ι ℝ) (I : Set ι) [DecidablePred (· ∈ I)] (V : ι → ℝ) (i : ι) :
    ((Θ * indicatorDiag I)ᵀ *ᵥ V) i = if i ∈ I then (Θᵀ *ᵥ V) i else 0 := by
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, indicatorDiag_transpose]
  dsimp only [indicatorDiag]; rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp only [one_mul, zero_mul]

private lemma equityMap_eq_affine_mul_indicatorDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) :
    equityMap e l P Θ x V =
      (fun i ↦ if x i = l i then e i + (Pᵀ *ᵥ x) i - l i else 0) +
        (Θ * indicatorDiag {i | x i = l i})ᵀ *ᵥ V := by
  ext i
  rw [Pi.add_apply, equityMap_apply, transpose_mul_indicatorDiag_mulVec]
  by_cases hx : x i = l i <;> simp [hx]; ring

private lemma equityMapPos_eq_posPart_mul_indicatorDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e l : ι → ℝ) (P Θ : Matrix ι ι ℝ) (x V : ι → ℝ) (i : ι) :
    equityMapPos e l P Θ x V i =
      max ((if x i = l i then e i + (Pᵀ *ᵥ x) i - l i else 0) +
        ((Θ * indicatorDiag {j | x j = l j})ᵀ *ᵥ V) i) 0 := by
  rw [equityMapPos_apply, transpose_mul_indicatorDiag_mulVec]
  by_cases hx : x i = l i
  · simp only [hx, Set.mem_ofPred_eq, ↓reduceIte]
    rw [show e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ V) i - l i =
      e i + (Pᵀ *ᵥ x) i - l i + (Θᵀ *ᵥ V) i by ring]
  · simp [hx]

variable {ι : Type*} [Fintype ι]

/-- **Lemma 2.1 (part 1)**: For every `x : ι → ℝ`, the linear equation `V = G(x, V)` has a
unique solution when `Θ` is row-substochastic and `1` is not an eigenvalue of `Θ`. -/
theorem existsUnique_eq_equityMap (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (x : ι → ℝ) :
    ∃! V : ι → ℝ, V = equityMap e l P Θ x V := by
  classical
  let BT := (Θ * indicatorDiag {i | x i = l i})ᵀ
  have hUnit : IsUnit ((1 : Matrix ι ι ℝ) - BT) := Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_mul_indicatorDiag_transpose_lt_one hΘ hEig {i | x i = l i})
  let a : ι → ℝ := fun i ↦ if x i = l i then e i + (Pᵀ *ᵥ x) i - l i else 0
  let V₀ : ι → ℝ := ((1 : Matrix ι ι ℝ) - BT)⁻¹ *ᵥ a
  have hmul : ((1 : Matrix ι ι ℝ) - BT) * ((1 : Matrix ι ι ℝ) - BT)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hmul' : ((1 : Matrix ι ι ℝ) - BT)⁻¹ * ((1 : Matrix ι ι ℝ) - BT) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  refine ⟨V₀, ?_, fun V hV ↦ ?_⟩
  · dsimp only; rw [equityMap_eq_affine_mul_indicatorDiag]
    have h1 : ((1 : Matrix ι ι ℝ) - BT) *ᵥ V₀ = a := by
      rw [show V₀ = ((1 : Matrix ι ι ℝ) - BT)⁻¹ *ᵥ a from rfl, Matrix.mulVec_mulVec, hmul,
        Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    exact eq_add_of_sub_eq h1
  · dsimp only at hV; rw [equityMap_eq_affine_mul_indicatorDiag] at hV
    have h1 : ((1 : Matrix ι ι ℝ) - BT) *ᵥ V = a := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      change V - BT *ᵥ V = a; nth_rw 1 [hV]; exact add_sub_cancel_right a (BT *ᵥ V)
    calc V = ((1 : Matrix ι ι ℝ) - BT)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) - BT) *ᵥ V) := by
          rw [Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
      _ = V₀ := by rw [h1]

/-- Specification of `equityLinearSol` when `Θ` is row-substochastic without eigenvalue `1`. -/
theorem equityLinearSol_spec (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (x : ι → ℝ) :
    equityLinearSol e l P Θ x = equityMap e l P Θ x (equityLinearSol e l P Θ x) :=
  Classical.epsilon_spec (existsUnique_eq_equityMap e l P hΘ hEig x).exists

/-- Uniqueness characterization of `equityLinearSol`. -/
theorem equityLinearSol_eq (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {x V : ι → ℝ}
    (hV : V = equityMap e l P Θ x V) :
    V = equityLinearSol e l P Θ x :=
  (existsUnique_eq_equityMap e l P hΘ hEig x).unique hV (equityLinearSol_spec e l P hΘ hEig x)

/-- **Lemma 2.1 (part 2)**: For every `x : ι → ℝ`, the equation `V = G_+(x, V)` has a unique
solution when `Θ` is row-substochastic and `1` is not an eigenvalue of `Θ`. -/
theorem existsUnique_eq_equityMapPos (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (x : ι → ℝ) :
    ∃! V : ι → ℝ, V = equityMapPos e l P Θ x V := by
  classical
  let BT := (Θ * indicatorDiag {i | x i = l i})ᵀ
  have hBT0 : BT.IsEntrywiseNonneg :=
    fun a b ↦ mul_indicatorDiag_nonneg hΘ.nonneg {i | x i = l i} b a
  have hρBT : Matrix.perronRoot BT < 1 :=
    perronRoot_mul_indicatorDiag_transpose_lt_one hΘ hEig {i | x i = l i}
  let c : ι → ℝ := fun i ↦ if x i = l i then e i + (Pᵀ *ᵥ x) i - l i else 0
  have heq : ∀ V : ι → ℝ, V = equityMapPos e l P Θ x V ↔
      ∀ i, V i = max (c i + (BT *ᵥ V) i) 0 := fun V ↦ by
    simp only [funext_iff, equityMapPos_eq_posPart_mul_indicatorDiag, c, BT]
  obtain ⟨V, hV, huniq⟩ := Matrix.existsUnique_eq_posPart_add_mulVec hBT0 hρBT c
  exact ⟨V, (heq V).mpr hV, fun W hW ↦ huniq W ((heq W).mp hW)⟩

/-- Specification of `equitySol`: `H(x) = G_+(x, H(x))`. -/
theorem equitySol_spec (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (x : ι → ℝ) :
    equitySol e l P Θ x = equityMapPos e l P Θ x (equitySol e l P Θ x) :=
  Classical.epsilon_spec (existsUnique_eq_equityMapPos e l P hΘ hEig x).exists

/-- Uniqueness characterization of `equitySol`. -/
theorem equitySol_eq (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {x V : ι → ℝ}
    (hV : V = equityMapPos e l P Θ x V) :
    V = equitySol e l P Θ x :=
  (existsUnique_eq_equityMapPos e l P hΘ hEig x).unique hV (equitySol_spec e l P hΘ hEig x)

/-- Every coordinate of `H(x) = equitySol e l P Θ x` is nonnegative. -/
theorem equitySol_nonneg (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) (x : ι → ℝ) :
    0 ≤ equitySol e l P Θ x := fun i ↦ by
  rw [congrFun (equitySol_spec e l P hΘ hEig x) i]
  exact equityMapPos_nonneg e l P Θ x (equitySol e l P Θ x) i

/-- If `x i ≠ l i`, then `H(x) i = 0`. -/
theorem equitySol_apply_of_ne (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {x : ι → ℝ} {i : ι}
    (hxi : x i ≠ l i) :
    equitySol e l P Θ x i = 0 := by
  rw [congrFun (equitySol_spec e l P hΘ hEig x) i, equityMapPos_apply, ite_eq_right]
  exact fun h ↦ absurd h hxi

private lemma perronRoot_transpose_lt_one {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) : Matrix.perronRoot Θᵀ < 1 := by
  rw [Matrix.perronRoot_transpose]
  exact hΘ.perronRoot_lt_one_of_ne_one hEig

/-- Characterization of `H(l)` as the unique positive-part linear fixed point
`Matrix.posPartFixedSol Θᵀ (fun i ↦ e i + (Pᵀ *ᵥ l) i - l i)` (`lines 529–530`). -/
theorem equitySol_liab_eq_posPartFixedSol (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) :
    equitySol e l P Θ l = Matrix.posPartFixedSol Θᵀ (fun i ↦ e i + (Pᵀ *ᵥ l) i - l i) := by
  refine Matrix.posPartFixedSol_eq (fun a b ↦ hΘ.nonneg b a)
    (perronRoot_transpose_lt_one hΘ hEig) fun i ↦ ?_
  have hi := congrFun (equitySol_spec e l P hΘ hEig l) i
  simp only [equityMapPos_apply, ↓reduceIte] at hi
  refine hi.trans (congrArg (max · 0) ?_)
  change e i + (Pᵀ *ᵥ l) i + (Θᵀ *ᵥ equitySol e l P Θ l) i - l i =
    e i + (Pᵀ *ᵥ l) i - l i + (Θᵀ *ᵥ equitySol e l P Θ l) i
  ring

/-- `equityBoundVec e l P Θ` is nonnegative when `Θ` is row-substochastic without eigenvalue
`1`. -/
theorem equityBoundVec_nonneg [DecidableEq ι] (e l : ι → ℝ) (P : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) :
    0 ≤ equityBoundVec e l P Θ :=
  Matrix.mulVec_nonneg (Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one (fun a b ↦ hΘ.nonneg b a)
    (perronRoot_transpose_lt_one hΘ hEig)) fun _ ↦ le_max_right _ 0

/-- Fixed-point identity `(1 - Θᵀ) *ᵥ K = (e + Πᵀ *ᵥ l - l)⁺`, i.e.,
`K = (e + Πᵀ *ᵥ l - l)⁺ + Θᵀ *ᵥ K`. -/
theorem equityBoundVec_eq_add_mulVec [DecidableEq ι] (e l : ι → ℝ) (P : Matrix ι ι ℝ)
    {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) :
    equityBoundVec e l P Θ =
      (fun i ↦ max (e i + (Pᵀ *ᵥ l) i - l i) 0) + Θᵀ *ᵥ equityBoundVec e l P Θ := by
  have hUnit : IsUnit ((1 : Matrix ι ι ℝ) - Θᵀ) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_transpose_lt_one hΘ hEig)
  have hmul : ((1 : Matrix ι ι ℝ) - Θᵀ) * ((1 : Matrix ι ι ℝ) - Θᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have h1 : ((1 : Matrix ι ι ℝ) - Θᵀ) *ᵥ equityBoundVec e l P Θ =
      fun i ↦ max (e i + (Pᵀ *ᵥ l) i - l i) 0 := by
    rw [equityBoundVec_def, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  exact eq_add_of_sub_eq h1

/-- **Remark after Lemma 2.1**: for every `p ∈ [0, l]`, `V ↦ G_+(p, V)` maps `[0, K]` into
`[0, K]`. -/
theorem equityMapPos_le_equityBoundVec [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {p V : ι → ℝ} (hp : p ≤ l)
    (hV : V ≤ equityBoundVec e l P Θ) :
    equityMapPos e l P Θ p V ≤ equityBoundVec e l P Θ := fun i ↦ by
  have hK := congrFun (equityBoundVec_eq_add_mulVec e l P hΘ hEig) i
  have hK0 : 0 ≤ equityBoundVec e l P Θ i := equityBoundVec_nonneg e l P hΘ hEig i
  have hPp : (Pᵀ *ᵥ p) i ≤ (Pᵀ *ᵥ l) i :=
    Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) hp i
  have hΘV : (Θᵀ *ᵥ V) i ≤ (Θᵀ *ᵥ equityBoundVec e l P Θ) i :=
    Matrix.mulVec_mono (show ∀ a b, 0 ≤ Θᵀ a b from fun a b ↦ hΘ.nonneg b a) hV i
  simp only [equityMapPos_apply]
  split_ifs
  · refine max_le ?_ hK0
    rw [hK, Pi.add_apply]
    linarith [le_max_left (e i + (Pᵀ *ᵥ l) i - l i) 0]
  · exact hK0

/-- Consequently, `H(p) ≤ K` for every `p ≤ l`. -/
theorem equitySol_le_equityBoundVec [DecidableEq ι] {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) {p : ι → ℝ} (hp : p ≤ l) :
    equitySol e l P Θ p ≤ equityBoundVec e l P Θ := by
  let BT := (Θ * indicatorDiag {i | p i = l i})ᵀ
  have hBT0 : BT.IsEntrywiseNonneg :=
    fun a b ↦ mul_indicatorDiag_nonneg hΘ.nonneg {i | p i = l i} b a
  have hρBT : Matrix.perronRoot BT < 1 :=
    perronRoot_mul_indicatorDiag_transpose_lt_one hΘ hEig {i | p i = l i}
  let c : ι → ℝ := fun i ↦ if p i = l i then e i + (Pᵀ *ᵥ p) i - l i else 0
  have hH_eq : equitySol e l P Θ p = Matrix.posPartFixedSol BT c :=
    Matrix.posPartFixedSol_eq hBT0 hρBT fun i ↦ by
      have hi := congrFun (equitySol_spec e l P hΘ hEig p) i
      rwa [equityMapPos_eq_posPart_mul_indicatorDiag] at hi
  rw [hH_eq]
  refine Matrix.posPartFixedSol_le_of_le hBT0 hρBT fun i ↦ ?_
  rw [← equityMapPos_eq_posPart_mul_indicatorDiag]
  exact equityMapPos_le_equityBoundVec hP hΘ hEig hp le_rfl i

/-- **Lemma 2.1 (monotonicity on `[0, l]`)**: `H` is monotone increasing on `Set.Icc 0 l`. -/
theorem monotoneOn_equitySol_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hΘ : Θ.IsRowSubstochastic)
    (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) :
    MonotoneOn (equitySol e l P Θ) (Set.Icc 0 l) := by
  classical
  intro x _ y hy hxy
  let BT := (Θ * indicatorDiag {i | x i = l i})ᵀ
  have hBT0 : BT.IsEntrywiseNonneg :=
    fun a b ↦ mul_indicatorDiag_nonneg hΘ.nonneg {i | x i = l i} b a
  have hρBT : Matrix.perronRoot BT < 1 :=
    perronRoot_mul_indicatorDiag_transpose_lt_one hΘ hEig {i | x i = l i}
  let c₁ : ι → ℝ := fun i ↦ if x i = l i then e i + (Pᵀ *ᵥ x) i - l i else 0
  let c₂ : ι → ℝ := fun i ↦ if x i = l i then e i + (Pᵀ *ᵥ y) i - l i else 0
  have hc : c₁ ≤ c₂ := fun i ↦ by
    simp only [c₁, c₂]
    split_ifs
    · have hPxy : (Pᵀ *ᵥ x) i ≤ (Pᵀ *ᵥ y) i :=
        Matrix.mulVec_mono (show ∀ a b, 0 ≤ Pᵀ a b from fun a b ↦ hP b a) hxy i
      linarith
    · exact le_rfl
  have hv₁ : ∀ i, equitySol e l P Θ x i ≤ max (c₁ i + (BT *ᵥ equitySol e l P Θ x) i) 0 :=
    fun i ↦ by
      have hi := congrFun (equitySol_spec e l P hΘ hEig x) i
      rw [equityMapPos_eq_posPart_mul_indicatorDiag] at hi; exact hi.le
  have hv₂ : ∀ i, max (c₂ i + (BT *ᵥ equitySol e l P Θ y) i) 0 ≤ equitySol e l P Θ y i :=
    fun i ↦ by
      have hi := congrFun (equitySol_spec e l P hΘ hEig y) i
      rw [equityMapPos_apply] at hi
      have hHy0 : 0 ≤ equitySol e l P Θ y i := equitySol_nonneg e l P hΘ hEig y i
      dsimp only [BT]; rw [transpose_mul_indicatorDiag_mulVec]
      by_cases hxi : x i = l i
      · have hyi : y i = l i := le_antisymm (hy.2 i) (hxi ▸ hxy i)
        simp only [c₂, hxi, Set.mem_ofPred_eq, ↓reduceIte]
        simp only [hyi, ↓reduceIte] at hi
        rw [hi, show e i + (Pᵀ *ᵥ y) i - l i + (Θᵀ *ᵥ equitySol e l P Θ y) i =
          e i + (Pᵀ *ᵥ y) i + (Θᵀ *ᵥ equitySol e l P Θ y) i - l i by ring]
      · simp [c₂, hxi, hHy0]
  exact Matrix.posPartLinearComparison hBT0 hρBT hc hv₁ hv₂

/-- **Lemma 2.1 (convexity on `[0, l]`)**: `H` is convex on `Set.Icc 0 l`. -/
theorem convexOn_equitySol_Icc {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0) :
    ConvexOn ℝ (Set.Icc 0 l) (equitySol e l P Θ) := by
  classical
  refine ⟨convex_Icc 0 l, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp only [zero_smul, one_smul, zero_add, le_rfl]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp only [zero_smul, one_smul, add_zero, le_rfl]
  let z := a • x + b • y
  let BT := (Θ * indicatorDiag {i | z i = l i})ᵀ
  have hBT0 : BT.IsEntrywiseNonneg :=
    fun r s ↦ mul_indicatorDiag_nonneg hΘ.nonneg {i | z i = l i} s r
  have hρBT : Matrix.perronRoot BT < 1 :=
    perronRoot_mul_indicatorDiag_transpose_lt_one hΘ hEig {i | z i = l i}
  let c : ι → ℝ := fun i ↦ if z i = l i then e i + (Pᵀ *ᵥ z) i - l i else 0
  let W := a • equitySol e l P Θ x + b • equitySol e l P Θ y
  have hv₁ : ∀ i, equitySol e l P Θ z i ≤ max (c i + (BT *ᵥ equitySol e l P Θ z) i) 0 :=
    fun i ↦ by
      have hi := congrFun (equitySol_spec e l P hΘ hEig z) i
      rw [equityMapPos_eq_posPart_mul_indicatorDiag] at hi; exact hi.le
  have hv₂ : ∀ i, max (c i + (BT *ᵥ W) i) 0 ≤ W i := fun i ↦ by
    have hW0 : 0 ≤ W i := add_nonneg (mul_nonneg ha (equitySol_nonneg e l P hΘ hEig x i))
      (mul_nonneg hb (equitySol_nonneg e l P hΘ hEig y i))
    dsimp only [BT]; rw [transpose_mul_indicatorDiag_mulVec]
    by_cases hzi : z i = l i
    · have hl_eq : a * l i + b * l i = l i := by rw [← add_mul, hab, one_mul]
      have hxi : x i = l i := by
        by_contra hne
        have hlt2 : z i < a * l i + b * l i := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx.2 i) hne) ha_pos)
            (mul_le_mul_of_nonneg_left (hy.2 i) hb)
        linarith
      have hyi : y i = l i := by
        by_contra hne
        have hlt2 : z i < a * l i + b * l i := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx.2 i) ha)
            (mul_lt_mul_of_pos_left (lt_of_le_of_ne (hy.2 i) hne) hb_pos)
        linarith
      have hSx := congrFun (equitySol_spec e l P hΘ hEig x) i
      have hSy := congrFun (equitySol_spec e l P hΘ hEig y) i
      simp only [equityMapPos_apply, hxi, hyi, ↓reduceIte] at hSx hSy
      have hPz : (Pᵀ *ᵥ z) i = a * (Pᵀ *ᵥ x) i + b * (Pᵀ *ᵥ y) i := by
        simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      have hΘW : (Θᵀ *ᵥ W) i = a * (Θᵀ *ᵥ equitySol e l P Θ x) i +
          b * (Θᵀ *ᵥ equitySol e l P Θ y) i := by
        simp only [W, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
      simp only [c, hzi, Set.mem_ofPred_eq, ↓reduceIte]
      refine max_le ?_ hW0
      have hle_sum : e i + (Pᵀ *ᵥ z) i - l i + (Θᵀ *ᵥ W) i =
          a * (e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ equitySol e l P Θ x) i - l i) +
            b * (e i + (Pᵀ *ᵥ y) i + (Θᵀ *ᵥ equitySol e l P Θ y) i - l i) := by
        rw [hPz, hΘW]
        calc e i + (a * (Pᵀ *ᵥ x) i + b * (Pᵀ *ᵥ y) i) - l i +
              (a * (Θᵀ *ᵥ equitySol e l P Θ x) i + b * (Θᵀ *ᵥ equitySol e l P Θ y) i)
            = (a + b) * (e i - l i) + a * ((Pᵀ *ᵥ x) i + (Θᵀ *ᵥ equitySol e l P Θ x) i) +
                b * ((Pᵀ *ᵥ y) i + (Θᵀ *ᵥ equitySol e l P Θ y) i) := by
              rw [hab, one_mul]; ring
          _ = _ := by ring
      rw [hle_sum]
      have hax := mul_le_mul_of_nonneg_left (hSx ▸ le_max_left _ 0) ha
      have hby := mul_le_mul_of_nonneg_left (hSy ▸ le_max_left _ 0) hb
      simpa only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_le_add hax hby
    · simp [c, hzi, hW0]
  exact Matrix.posPartLinearComparison hBT0 hρBT le_rfl hv₁ hv₂

/-- Fixed-support affineness explaining the proof of Lemma 2.1: when the active indicator set
`I : Set ι` is held fixed (`Λ = diag(1_I)`), the unique solution of
`V = (e + Π' x + Θ' V - l) ∘ 1_I` is an affine function of `x : ι → ℝ`. -/
theorem exists_affineMap_fixedSupport {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    (I : Set ι) [DecidablePred (· ∈ I)] :
    ∃ A : (ι → ℝ) →ᵃ[ℝ] (ι → ℝ), ∀ x : ι → ℝ,
      A x = fun i ↦ if i ∈ I then e i + (Pᵀ *ᵥ x) i + (Θᵀ *ᵥ A x) i - l i else 0 := by
  classical
  let D := indicatorDiag I
  let BT := (Θ * D)ᵀ
  have hUnit : IsUnit ((1 : Matrix ι ι ℝ) - BT) := Matrix.isUnit_one_sub_of_perronRoot_lt_one
    (perronRoot_mul_indicatorDiag_transpose_lt_one hΘ hEig I)
  let Inv : Matrix ι ι ℝ := ((1 : Matrix ι ι ℝ) - BT)⁻¹
  let lin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    Inv.mulVecLin.comp (D.mulVecLin.comp Pᵀ.mulVecLin)
  let c0 : ι → ℝ := Inv *ᵥ fun i ↦ if i ∈ I then e i - l i else 0
  refine ⟨⟨fun x ↦ lin x + c0, lin, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · simp only [vadd_eq_add, map_add]; abel
  · have hmul : ((1 : Matrix ι ι ℝ) - BT) * Inv = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
    have hInv : ((1 : Matrix ι ι ℝ) - BT) *ᵥ (lin x + c0) =
        fun i ↦ if i ∈ I then e i + (Pᵀ *ᵥ x) i - l i else 0 := by
      have hlin : lin x = Inv *ᵥ (D *ᵥ (Pᵀ *ᵥ x)) := rfl
      rw [hlin, Matrix.mulVec_add, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      have hc0 : ((1 : Matrix ι ι ℝ) - BT) *ᵥ c0 = fun i ↦ if i ∈ I then e i - l i else 0 := by
        dsimp only [c0]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rw [hc0]; ext i; rw [Pi.add_apply]; dsimp only [D, indicatorDiag]
      rw [Matrix.mulVec_diagonal]; by_cases hi : i ∈ I <;> simp [hi]; ring
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hInv
    ext i
    have h1 := congrFun (eq_add_of_sub_eq hInv) i
    rw [Pi.add_apply] at h1
    change lin x i + c0 i = _
    rw [h1, Pi.add_apply, transpose_mul_indicatorDiag_mulVec]
    by_cases hi : i ∈ I <;> simp [hi]; ring

/-- Every clearing pair `(p, V) ∈ 𝒫` satisfies `V = G(p, V)` (`line 190`). -/
theorem eq_equityMap_of_isClearingPair {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    {p V : ι → ℝ} (h : IsClearingPair e l P Θ α β γ p V) :
    V = equityMap e l P Θ p V := by
  ext i; rw [h.2.2.2.2 i, equityMap_apply]; by_cases hpi : p i = l i <;> simp [hpi]

/-- **Lemma 2.2**: If `(p, V) ∈ 𝒫` is a clearing pair, then `V = G_+(p, V)`. -/
theorem eq_equityMapPos_of_isClearingPair {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ} {α β γ : ℝ}
    {p V : ι → ℝ} (h : IsClearingPair e l P Θ α β γ p V) :
    V = equityMapPos e l P Θ p V := by
  ext i; rw [h.2.2.2.2 i, equityMapPos_apply]
  by_cases hpi : p i = l i
  · have hll : 0 ≤ e i + (Pᵀ *ᵥ p) i + (Θᵀ *ᵥ V) i - l i := sub_nonneg.mpr (hpi ▸ h.2.2.1 i)
    simp [hpi, max_eq_left hll]
  · simp [hpi]

/-- Corollary of Lemmas 2.1–2.2: every clearing pair `(p, V) ∈ 𝒫` satisfies `V = H(p)`. -/
theorem eq_equitySol_of_isClearingPair {e l : ι → ℝ} {P Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsRowSubstochastic) (hEig : ∀ v : ι → ℝ, Θ *ᵥ v = v → v = 0)
    {α β γ : ℝ} {p V : ι → ℝ} (h : IsClearingPair e l P Θ α β γ p V) :
    V = equitySol e l P Θ p :=
  equitySol_eq e l P hΘ hEig (eq_equityMapPos_of_isClearingPair h)

end Lemmas21And22

section Lemma21Counterexamples

private def witnessCash : Fin 2 → ℝ := fun _ ↦ 2

private def witnessLiabMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma witnessLiab_eq_one (i : Fin 2) : totalLiabilities witnessLiabMat i = 1 := by
  fin_cases i <;> simp [totalLiabilities_apply, witnessLiabMat, Fin.sum_univ_two]

private lemma witnessRel_eq (i j : Fin 2) :
    relativeLiabilities witnessLiabMat i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [relativeLiabilities_apply, witnessLiabMat]

private lemma witnessStanding :
    0 ≤ witnessCash ∧ (∀ i j, 0 ≤ witnessLiabMat i j) ∧ (∀ i, witnessLiabMat i i = 0) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).IsRowSubstochastic ∧
      (∀ v : Fin 2 → ℝ, (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v → v = 0) := by
  refine ⟨fun _ ↦ by norm_num [witnessCash], fun i j ↦ ?_, fun i ↦ ?_,
    Matrix.isRowSubstochastic_zero, fun _ h ↦ by simpa using h.symm⟩
  · fin_cases i <;> fin_cases j <;> norm_num [witnessLiabMat]
  · fin_cases i <;> norm_num [witnessLiabMat]

/-- **Literal Lemma 2.1 counterexample (part 1 — non-affineness of `V₁(x)` even on `[0, l]`)**:
there exists a genuine 2-bank network satisfying all standing assumptions (`e ≥ 0`, `l^{ij} ≥ 0`,
`l^{ii} = 0`, `Θ` substochastic without eigenvalue `1`) for which the unique solution
`equityLinearSol` of `V = G(x, V)` fails midpoint affinity on `[0, l]`. -/
theorem equityLinearSol_not_affine_on_Icc :
    ∃ (e : Fin 2 → ℝ) (lMat Θ : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ e ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ.IsRowSubstochastic ∧ (∀ v, Θ *ᵥ v = v → v = 0) ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        ∃ x ∈ Set.Icc (0 : Fin 2 → ℝ) l, ∃ y ∈ Set.Icc (0 : Fin 2 → ℝ) l,
          equityLinearSol e l P Θ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≠
            (1 / 2 : ℝ) • equityLinearSol e l P Θ x + (1 / 2 : ℝ) • equityLinearSol e l P Θ y := by
  obtain ⟨he, hlM, hdiag, hΘ0, hEig0⟩ := witnessStanding
  let l := totalLiabilities witnessLiabMat
  let P := relativeLiabilities witnessLiabMat
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := ![1, 1]
  have hl0 : l 0 = 1 := witnessLiab_eq_one 0
  have hx : x ∈ Set.Icc 0 l := ⟨fun i ↦ by fin_cases i <;> norm_num [x],
    fun i ↦ by rw [show l i = 1 from witnessLiab_eq_one i]; fin_cases i <;> norm_num [x]⟩
  have hy : y ∈ Set.Icc 0 l := ⟨fun i ↦ by fin_cases i <;> norm_num [y],
    fun i ↦ by rw [show l i = 1 from witnessLiab_eq_one i]; fin_cases i <;> norm_num [y]⟩
  refine ⟨witnessCash, witnessLiabMat, 0, he, hlM, hdiag, hΘ0, hEig0, x, hx, y, hy, fun heq ↦ ?_⟩
  have hL (z : Fin 2 → ℝ) :
      equityLinearSol witnessCash l P 0 z = equityMap witnessCash l P 0 z 0 := by
    rw [equityLinearSol_spec witnessCash l P hΘ0 hEig0 z]; ext i; simp [equityMap_apply]
  have h0 := congrFun heq 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [hL, hL, hL] at h0
  have hPy0 : (Pᵀ *ᵥ y) 0 = 1 := by
    simp only [P, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      witnessRel_eq]
    norm_num [y]
  simp only [equityMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl0,
    show x 0 = 0 from rfl, show y 0 = 1 from rfl, witnessCash, hPy0, Matrix.transpose_zero,
    Matrix.zero_mulVec, Pi.zero_apply, add_zero] at h0
  norm_num at h0

/-- **Literal Lemma 2.1 counterexample (part 1b — non-affineness of `V₁` on `ℝ^N`)**:
there exists a genuine 2-bank network satisfying all standing assumptions for which
`equityLinearSol` is not an affine map on `ℝ²`. -/
theorem equityLinearSol_not_affine_univ :
    ∃ (e : Fin 2 → ℝ) (lMat Θ : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ e ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ.IsRowSubstochastic ∧ (∀ v, Θ *ᵥ v = v → v = 0) ∧
        let l := totalLiabilities lMat
        let P := relativeLiabilities lMat
        ¬ ∃ A : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ), ∀ x, equityLinearSol e l P Θ x = A x := by
  obtain ⟨e, lMat, Θ, he, hlM, hdiag, hΘ, hEig, x, _, y, _, hne⟩ :=
    equityLinearSol_not_affine_on_Icc
  refine ⟨e, lMat, Θ, he, hlM, hdiag, hΘ, hEig, fun ⟨A, hA⟩ ↦ hne ?_⟩
  have hmid : ∀ u v : Fin 2 → ℝ,
      (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = AffineMap.lineMap u v (1 / 2 : ℝ) := fun u v ↦ by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmid x y, hmid (equityLinearSol e (totalLiabilities lMat) (relativeLiabilities lMat) Θ x)
    (equityLinearSol e (totalLiabilities lMat) (relativeLiabilities lMat) Θ y),
    hA, hA, hA, AffineMap.apply_lineMap]

/-- **Literal Lemma 2.1 counterexample (part 2 — non-monotonicity of `H` on `ℝ^N`)**:
there exists a genuine 2-bank network satisfying all standing assumptions for which `H = equitySol`
is not monotone on `ℝ²` (`H(1, 1) 0 = 2 > 0 = H(2, 1) 0`). -/
theorem equitySol_not_monotone_univ :
    ∃ (e : Fin 2 → ℝ) (lMat Θ : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ e ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ.IsRowSubstochastic ∧ (∀ v, Θ *ᵥ v = v → v = 0) ∧
        ¬ Monotone (equitySol e (totalLiabilities lMat) (relativeLiabilities lMat) Θ) := by
  obtain ⟨he, hlM, hdiag, hΘ0, hEig0⟩ := witnessStanding
  let l := totalLiabilities witnessLiabMat
  let P := relativeLiabilities witnessLiabMat
  refine ⟨witnessCash, witnessLiabMat, 0, he, hlM, hdiag, hΘ0, hEig0, fun hmono ↦ ?_⟩
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![2, 1]
  have hl0 : l 0 = 1 := witnessLiab_eq_one 0
  have hH (z : Fin 2 → ℝ) :
      equitySol witnessCash l P 0 z = equityMapPos witnessCash l P 0 z 0 := by
    rw [equitySol_spec witnessCash l P hΘ0 hEig0 z]; ext i; simp [equityMapPos_apply]
  have h0 := hmono (fun i ↦ by fin_cases i <;> norm_num [x, y] : x ≤ y) 0
  rw [hH, hH] at h0
  have hPx0 : (Pᵀ *ᵥ x) 0 = 1 := by
    simp only [P, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      witnessRel_eq]
    norm_num [x]
  simp only [equityMapPos_apply, hl0, show x 0 = 1 from rfl,
    show y 0 = 2 from rfl, witnessCash, hPx0, Matrix.transpose_zero, Matrix.zero_mulVec,
    Pi.zero_apply, add_zero] at h0
  norm_num at h0

/-- **Literal Lemma 2.1 counterexample (part 3 — non-convexity of `H` on `ℝ^N`)**:
there exists a genuine 2-bank network satisfying all standing assumptions for which `H = equitySol`
is not convex on `ℝ²`. -/
theorem equitySol_not_convexOn_univ :
    ∃ (e : Fin 2 → ℝ) (lMat Θ : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ e ∧ (∀ i j, 0 ≤ lMat i j) ∧ (∀ i, lMat i i = 0) ∧
        Θ.IsRowSubstochastic ∧ (∀ v, Θ *ᵥ v = v → v = 0) ∧
        ¬ ConvexOn ℝ Set.univ
          (equitySol e (totalLiabilities lMat) (relativeLiabilities lMat) Θ) := by
  obtain ⟨he, hlM, hdiag, hΘ0, hEig0⟩ := witnessStanding
  let l := totalLiabilities witnessLiabMat
  let P := relativeLiabilities witnessLiabMat
  refine ⟨witnessCash, witnessLiabMat, 0, he, hlM, hdiag, hΘ0, hEig0, fun hconv ↦ ?_⟩
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := ![2, 1]
  have hl0 : l 0 = 1 := witnessLiab_eq_one 0
  have hH (z : Fin 2 → ℝ) :
      equitySol witnessCash l P 0 z = equityMapPos witnessCash l P 0 z 0 := by
    rw [equitySol_spec witnessCash l P hΘ0 hEig0 z]; ext i; simp [equityMapPos_apply]
  have h0 := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  rw [hH, hH, hH] at h0
  have hPmid : (Pᵀ *ᵥ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) 0 = 1 := by
    simp only [P, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      witnessRel_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num [x, y]
  simp only [equityMapPos_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl0,
    show x 0 = 0 from rfl, show y 0 = 2 from rfl, witnessCash, hPmid, Matrix.transpose_zero,
    Matrix.zero_mulVec, Pi.zero_apply, add_zero] at h0
  norm_num at h0

end Lemma21Counterexamples

end Papers.arxiv_2212_13188
