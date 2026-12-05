module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2205_01869.PortfolioValuation

/-!
# Integer NLP, Continuous Knapsack LP Relaxation, and Iterated Variable Elimination (Section 4.2)

Formalizes the integer nonlinear program, continuous knapsack LP relaxation with Dantzig's
greedy solver, and order-independent iterated variable
elimination (`elimUtility_comm`, `elimSetUtility`, `elimGamma`) from Section 4.2 of Max Kapur and
Sung-Pil Hong, *The College Application Problem* (`arXiv:2205.01869`, 2022-05-03). All declarations
live in `namespace Papers.arxiv_2205_01869`.

## Main declarations

* `portfolioValVec`, `IsIntegerNLPFeasible`, `IsIntegerNLPOptimal`,
  `isOptimalPortfolio_iff_isIntegerNLPOptimal`: binary NLP.
* `lpObj`, `portfolioValLP`, `IsLPFeasible`, `IsLPOptimal`, `continuousKnapsackOpt`,
  `continuousKnapsackOpt_isLPOptimal`, `ellisLPRelaxVal`, `portfolioVal_le_ellisLPRelaxVal`:
  LP relaxation and Dantzig greedy solver.
* `elimUtility_comm`, `elimUtility_le_self`, `elimSetUtility`, `elimGamma`,
  `portfolioVal_union_elimSetUtility`, `elimGamma_insert`: commutativity and iterated variable
  elimination.

## Source correspondence

* : `portfolioValVec`, `portfolioValVec_indicator_eq`,
  `IsIntegerNLPFeasible`, `IsIntegerNLPOptimal`, `isOptimalPortfolio_iff_isIntegerNLPOptimal`.
* : `lpObj`, `portfolioValLP`, `IsLPFeasible`, `IsLPOptimal`,
  `portfolioValVec_le_lp`, `continuousKnapsackOpt`, `continuousKnapsackOpt_isLPOptimal`,
  `ellisLPRelaxVal`, `portfolioVal_le_ellisLPRelaxVal`.
* Section 4.2 iterated elimination (lines 1139–1145): `elimUtility_comm`, `elimSetUtility`,
  `elimGamma`, `portfolioVal_union_elimSetUtility`, `elimGamma_insert`.

## Formalization Notes

None in the NLP/LP formulations or iterated variable elimination; see `BranchAndBound.lean` for
the Section 4.2 numerical example discrepancy.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

/-! ### 1. Integer NLP and LP Relaxation -/
section IntegerAndLP
variable {m : ℕ}

/-- Binary/continuous vector form `v(x)` of `portfolioVal` using rank order by `t`. -/
noncomputable def portfolioValVec (t f x : Fin m → ℝ) : ℝ := ∑ j : Fin m,
  f j * t j * x j * ∏ i : Fin m with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i * x i)
theorem portfolioValVec_def (t f x : Fin m → ℝ) : portfolioValVec t f x = ∑ j : Fin m,
    f j * t j * x j * ∏ i : Fin m with (t j < t i ∨ (t j = t i ∧ j < i)), (1 - f i * x i) := rfl
@[simp, grind =] theorem portfolioValVec_zero (t f : Fin m → ℝ) : portfolioValVec t f 0 = 0 := by
  simp [portfolioValVec_def]
/-- Evaluating `portfolioValVec` at the indicator vector of `X` recovers `portfolioVal 0 t f X`. -/
theorem portfolioValVec_indicator_eq (t f : Fin m → ℝ) (X : Finset (Fin m)) :
    portfolioValVec t f (fun j ↦ if j ∈ X then 1 else 0) = portfolioVal 0 t f X := by
  rw [portfolioValVec_def, portfolioVal_def, zero_mul, zero_add,
    ← Finset.sum_subset (Finset.subset_univ X) (fun j _ hj ↦ by simp [hj])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; simp only [hj, ↓reduceIte, mul_one]; congr 1
  let P : Fin m → Prop := fun i ↦ t j < t i ∨ (t j = t i ∧ j < i)
  rw [(Finset.prod_subset Finset.inter_subset_left fun i hi hni ↦ by
      simp [show i ∉ X from fun hx ↦ hni (Finset.mem_inter.mpr ⟨hi, hx⟩)]).symm,
    show (Finset.univ.filter P) ∩ X = X.filter P from by
      ext i; simp [Finset.mem_inter, Finset.mem_filter, and_comm]]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).1]
/-- Linear objective `\sum_j w_j x_j`. -/
noncomputable def lpObj (w x : Fin m → ℝ) : ℝ := ∑ j : Fin m, w j * x j
theorem lpObj_def (w x : Fin m → ℝ) : lpObj w x = ∑ j : Fin m, w j * x j := rfl
@[simp, grind =] theorem lpObj_zero (w : Fin m → ℝ) : lpObj w 0 = 0 := by simp [lpObj_def]
/-- LP relaxation objective `v_{\mathrm{LP}}(x) = \sum_j f_j t_j x_j`. -/
noncomputable def portfolioValLP (t f x : Fin m → ℝ) : ℝ := lpObj (fun j ↦ f j * t j) x
theorem portfolioValLP_def (t f x : Fin m → ℝ) :
    portfolioValLP t f x = ∑ j : Fin m, f j * t j * x j := rfl
/-- Upper bound `v(x) ≤ v_{\mathrm{LP}}(x)` on `[0, 1]^m` when `0 ≤ t_j` and `0 ≤ f_j ≤ 1`. -/
theorem portfolioValVec_le_lp {t f x : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    portfolioValVec t f x ≤ portfolioValLP t f x := by
  rw [portfolioValVec_def, portfolioValLP_def]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hf j).1
    (ht j)) (hx j).1) (Finset.prod_le_one₀ (fun i _ ↦ by
      nlinarith [(hf i).1, (hf i).2, (hx i).1, (hx i).2]) fun i _ ↦ by
      linarith [mul_nonneg (hf i).1 (hx i).1])
/-- Binary feasibility `x ∈ \{0, 1\}^m` and `\sum_j g_j x_j ≤ H` for . -/
def IsIntegerNLPFeasible (g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) : Prop :=
  (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : Fin m, g j * x j ≤ H
theorem isIntegerNLPFeasible_def (g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) :
    IsIntegerNLPFeasible g H x = ((∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : Fin m, g j * x j ≤ H) := rfl
@[simp, grind =] theorem isIntegerNLPFeasible_iff (g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) :
    IsIntegerNLPFeasible g H x ↔ (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j : Fin m, g j * x j ≤ H := Iff.rfl
/-- Binary optimality for . -/
def IsIntegerNLPOptimal (t f g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) : Prop :=
  IsIntegerNLPFeasible g H x ∧
    ∀ y : Fin m → ℝ, IsIntegerNLPFeasible g H y → portfolioValVec t f y ≤ portfolioValVec t f x
theorem isIntegerNLPOptimal_def (t f g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) :
    IsIntegerNLPOptimal t f g H x = (IsIntegerNLPFeasible g H x ∧ ∀ y : Fin m → ℝ,
      IsIntegerNLPFeasible g H y → portfolioValVec t f y ≤ portfolioValVec t f x) := rfl
@[simp, grind =] theorem isIntegerNLPOptimal_iff (t f g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) :
    IsIntegerNLPOptimal t f g H x ↔ IsIntegerNLPFeasible g H x ∧ ∀ y : Fin m → ℝ,
      IsIntegerNLPFeasible g H y → portfolioValVec t f y ≤ portfolioValVec t f x := Iff.rfl
private lemma binary_eq_indicator {x : Fin m → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    x = fun j ↦ if j ∈ Finset.univ.filter (fun i ↦ x i = 1) then (1 : ℝ) else 0 := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx j with h | h <;> simp [h]
/-- Equivalence between portfolio feasibility and binary vector feasibility. -/
theorem isFeasiblePortfolio_iff_isIntegerNLPFeasible (g : Fin m → ℝ) (H : ℝ) (X : Finset (Fin m)) :
    IsFeasiblePortfolio g H X ↔ IsIntegerNLPFeasible g H (fun j ↦ if j ∈ X then 1 else 0) := by
  have hsum : (∑ j : Fin m, g j * (if j ∈ X then (1 : ℝ) else 0)) = ∑ j ∈ X, g j := by
    rw [← Finset.sum_subset (Finset.subset_univ X) (fun j _ hj ↦ by simp [hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  rw [isFeasiblePortfolio_iff, isIntegerNLPFeasible_iff, hsum]
  exact ⟨fun h ↦ ⟨fun j ↦ by split_ifs <;> simp, h⟩, And.right⟩
/-- Equivalence between `IsOptimalPortfolio 0` and `{0, 1}^m` optimality in . -/
theorem isOptimalPortfolio_iff_isIntegerNLPOptimal (t f g : Fin m → ℝ) (H : ℝ)
    (X : Finset (Fin m)) : IsOptimalPortfolio 0 t f g H X ↔
      IsIntegerNLPOptimal t f g H (fun j ↦ if j ∈ X then 1 else 0) := by
  rw [isOptimalPortfolio_iff, isIntegerNLPOptimal_iff, isFeasiblePortfolio_iff_isIntegerNLPFeasible,
    portfolioValVec_indicator_eq]
  refine ⟨fun ⟨hfeas, hopt⟩ ↦ ⟨hfeas, fun y hy ↦ ?_⟩, fun ⟨hfeas, hopt⟩ ↦ ⟨hfeas, fun Y hY ↦ ?_⟩⟩
  · let Y := Finset.univ.filter (fun j ↦ y j = 1)
    have hy_eq := binary_eq_indicator hy.1; rw [hy_eq, portfolioValVec_indicator_eq]
    exact hopt Y ((isFeasiblePortfolio_iff_isIntegerNLPFeasible g H Y).mpr (hy_eq ▸ hy))
  · rw [← portfolioValVec_indicator_eq t f Y]
    exact hopt _ ((isFeasiblePortfolio_iff_isIntegerNLPFeasible g H Y).mp hY)
/-- Converse translation from a `{0, 1}^m` optimal vector `x` to `IsOptimalPortfolio 0`. -/
theorem isIntegerNLPOptimal_iff_isOptimalPortfolio (t f g : Fin m → ℝ) (H : ℝ)
    {x : Fin m → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) : IsIntegerNLPOptimal t f g H x ↔
      IsOptimalPortfolio 0 t f g H (Finset.univ.filter (fun j ↦ x j = 1)) := by
  have h := isOptimalPortfolio_iff_isIntegerNLPOptimal t f g H
    (Finset.univ.filter (fun j ↦ x j = 1))
  rw [← binary_eq_indicator hx] at h; exact h.symm
/-- LP feasibility `x ∈ [0, 1]^m` and `\sum_j g_j x_j ≤ H` for . -/
def IsLPFeasible (g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∑ j : Fin m, g j * x j ≤ H
theorem isLPFeasible_def (g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) :
    IsLPFeasible g H x = ((∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∑ j : Fin m, g j * x j ≤ H) := rfl
@[simp, grind =] theorem isLPFeasible_iff (g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) :
    IsLPFeasible g H x ↔ (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∑ j : Fin m, g j * x j ≤ H := Iff.rfl
/-- Optimality of `x` for the continuous knapsack LP `max ∑ w_j x_j` subject to `IsLPFeasible`. -/
def IsLPOptimal (w g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) : Prop :=
  IsLPFeasible g H x ∧ ∀ y : Fin m → ℝ, IsLPFeasible g H y → lpObj w y ≤ lpObj w x
theorem isLPOptimal_def (w g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) : IsLPOptimal w g H x =
    (IsLPFeasible g H x ∧ ∀ y : Fin m → ℝ, IsLPFeasible g H y → lpObj w y ≤ lpObj w x) := rfl
@[simp, grind =] theorem isLPOptimal_iff (w g : Fin m → ℝ) (H : ℝ) (x : Fin m → ℝ) :
    IsLPOptimal w g H x ↔
      IsLPFeasible g H x ∧ ∀ y : Fin m → ℝ, IsLPFeasible g H y → lpObj w y ≤ lpObj w x := Iff.rfl
end IntegerAndLP

/-! ### 2. Dantzig's Greedy Continuous-Knapsack Solver -/
section ContinuousKnapsack
variable {m : ℕ}
private def prefCost (g' : Fin m → ℝ) (k : Fin m) : ℝ := ∑ i : Fin m with i < k, g' i
private lemma prefCost_add_le_of_lt {g' : Fin m → ℝ} (hg : ∀ j, 0 < g' j) {k₁ k₂ : Fin m}
    (hk : k₁ < k₂) : prefCost g' k₁ + g' k₁ ≤ prefCost g' k₂ := by
  have hsub : insert k₁ (Finset.univ.filter (· < k₁)) ⊆ Finset.univ.filter (· < k₂) := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.elim (· ▸ hk) (·.trans hk)
  rw [prefCost, prefCost, add_comm, ← Finset.sum_insert (by simp : k₁ ∉ _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ (hg i).le
private lemma prefCost_add_self_le_sum {g' : Fin m → ℝ} (hg : ∀ j, 0 < g' j) (k : Fin m) :
    prefCost g' k + g' k ≤ ∑ i : Fin m, g' i := by
  rw [prefCost, add_comm, ← Finset.sum_insert (by simp : k ∉ _)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ (hg i).le
/-- Greedy fractional allocation on indices sorted descending by `w_j / g_j`. -/
noncomputable def continuousKnapsackSorted (g' : Fin m → ℝ) (H : ℝ) (k : Fin m) : ℝ :=
  let used := ∑ i : Fin m with i < k, g' i
  if used + g' k ≤ H then 1 else if used < H then (H - used) / g' k else 0
theorem continuousKnapsackSorted_def (g' : Fin m → ℝ) (H : ℝ) (k : Fin m) :
    continuousKnapsackSorted g' H k = let used := ∑ i : Fin m with i < k, g' i
      if used + g' k ≤ H then 1 else if used < H then (H - used) / g' k else 0 := rfl
private lemma continuousKnapsackSorted_mem_Icc {g' : Fin m → ℝ} (hg : ∀ j, 0 < g' j)
    {H : ℝ} (k : Fin m) :
    0 ≤ continuousKnapsackSorted g' H k ∧ continuousKnapsackSorted g' H k ≤ 1 := by
  rw [continuousKnapsackSorted_def]; dsimp only; split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr h2.le) (hg k).le,
      (div_le_one (hg k)).mpr (by linarith [not_le.mp h1])⟩
  · exact ⟨le_rfl, zero_le_one⟩
private lemma exists_break_index {g' : Fin m → ℝ} (hg : ∀ j, 0 < g' j) {H : ℝ} (hH : 0 ≤ H)
    (hlt : H < ∑ j : Fin m, g' j) : ∃ k : Fin m, prefCost g' k ≤ H ∧
      H < prefCost g' k + g' k ∧ ∀ j : Fin m, j < k → prefCost g' j + g' j ≤ H := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hlt; linarith
  let S : Finset (Fin m) := Finset.univ.filter (fun j ↦ H < prefCost g' j + g' j)
  let last : Fin m := ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos⟩
  have hlast : prefCost g' last + g' last = ∑ i : Fin m, g' i := by
    rw [prefCost, add_comm, ← Finset.sum_insert (by simp : last ∉ _)]
    exact Finset.sum_congr (by ext i; simp only [Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; exact (lt_or_eq_of_le
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt) : i ≤ last)).symm) fun _ _ ↦ rfl
  have hSne : S.Nonempty := ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast ▸ hlt⟩⟩
  let k := S.min' hSne
  have hlt_k : ∀ j, j < k → prefCost g' j + g' j ≤ H := fun j hj ↦ by
    by_contra hnot
    exact (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hnot⟩)).not_gt hj
  refine ⟨k, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, hlt_k⟩
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · rw [show k = ⟨0, Nat.pos_of_ne_zero hm0⟩ from Fin.ext hk0,
      show prefCost g' ⟨0, _⟩ = 0 from by simp [prefCost, Fin.lt_def]]; exact hH
  · let j : Fin m := ⟨k.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) k.isLt.le⟩
    have heq : prefCost g' k = prefCost g' j + g' j := by
      rw [prefCost, prefCost, add_comm, ← Finset.sum_insert (by simp : j ∉ _)]
      exact Finset.sum_congr (by ext i; simp only [Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.lt_def]; exact ⟨fun hi ↦ if he : i.1 = k.1 - 1 then
          Or.inl (Fin.ext he) else Or.inr (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) he),
          fun h ↦ h.elim (· ▸ Nat.sub_lt hkpos Nat.one_pos)
            (fun hi ↦ Nat.lt_trans hi (Nat.sub_lt hkpos Nat.one_pos))⟩) fun _ _ ↦ rfl
    exact heq ▸ hlt_k j (Fin.lt_def.mpr (Nat.sub_lt hkpos Nat.one_pos))
/-- Dantzig's greedy continuous-knapsack solver: sorts indices descending by `w_j / g_j`
via `Tuple.sortDesc` and assigns `1`, the fractional residual `(H - used) / g_j`, then `0`. -/
noncomputable def continuousKnapsackOpt (w g : Fin m → ℝ) (H : ℝ) : Fin m → ℝ :=
  let e := Tuple.sortDesc (fun j ↦ w j / g j)
  fun j ↦ continuousKnapsackSorted (g ∘ e) H (e.symm j)
theorem continuousKnapsackOpt_def (w g : Fin m → ℝ) (H : ℝ) :
    continuousKnapsackOpt w g H = let e := Tuple.sortDesc (fun j ↦ w j / g j)
      fun j ↦ continuousKnapsackSorted (g ∘ e) H (e.symm j) := rfl
private lemma continuousKnapsackSorted_isLPOptimal {w' g' : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w' j) (hg : ∀ j, 0 < g' j)
    (hanti : ∀ i j : Fin m, i ≤ j → w' j / g' j ≤ w' i / g' i)
    {H : ℝ} (hH : 0 ≤ H) : IsLPOptimal w' g' H (continuousKnapsackSorted g' H) := by
  by_cases hsum : ∑ j : Fin m, g' j ≤ H
  · have hx1 : ∀ k, continuousKnapsackSorted g' H k = 1 := fun k ↦ by
      have hle : ∑ i with i < k, g' i + g' k ≤ H := (prefCost_add_self_le_sum hg k).trans hsum
      simp only [continuousKnapsackSorted_def, hle, ↓reduceIte]
    refine ⟨⟨fun k ↦ continuousKnapsackSorted_mem_Icc hg k, by simpa [hx1] using hsum⟩,
      fun y hy ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [hx1 j, mul_one]; exact mul_le_of_le_one_right (hw j) (hy.1 j).2⟩
  · obtain ⟨k, hpref_le, hpref_lt, hlt_k⟩ := exists_break_index hg hH (not_le.mp hsum)
    have h1 : ∀ j < k, continuousKnapsackSorted g' H j = 1 := fun j hj ↦ by
      have hle : ∑ i with i < j, g' i + g' j ≤ H := hlt_k j hj
      simp only [continuousKnapsackSorted_def, hle, ↓reduceIte]
    have hk_mul : g' k * continuousKnapsackSorted g' H k = H - prefCost g' k := by
      simp only [continuousKnapsackSorted_def,
        (not_le_of_gt hpref_lt : ¬ (∑ i with i < k, g' i + g' k ≤ H)), ↓reduceIte]
      split_ifs with h2
      · exact mul_div_cancel₀ _ (hg k).ne'
      · rw [prefCost] at hpref_le; have heq := le_antisymm (not_lt.mp h2) hpref_le
        rw [heq, prefCost, sub_self, mul_zero]
    have hgt : ∀ j, k < j → continuousKnapsackSorted g' H j = 0 := fun j hj ↦ by
      have hle : H < prefCost g' j := hpref_lt.trans_le (prefCost_add_le_of_lt hg hj)
      have h1' : ¬ (∑ i with i < j, g' i + g' j ≤ H) := by rw [prefCost] at hle; linarith [hg j]
      simp only [continuousKnapsackSorted_def, h1',
        (not_lt_of_gt hle : ¬ (∑ i with i < j, g' i < H)), ↓reduceIte]
    have hsum_eq : ∑ j : Fin m, g' j * continuousKnapsackSorted g' H j = H := by
      let L := Finset.univ.filter (· < k); let R := Finset.univ.filter (k < ·)
      have hsplit : (Finset.univ : Finset (Fin m)) = insert k (L ∪ R) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff, L, R]
        exact (lt_trichotomy j k).elim (Or.inr ∘ Or.inl) (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr))
      rw [hsplit, Finset.sum_insert (by simp [L, R]), Finset.sum_union (Finset.disjoint_left.mpr
          fun j h1 h2 ↦ not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2),
        hk_mul, show ∑ j ∈ L, g' j * continuousKnapsackSorted g' H j = prefCost g' k from by
          rw [prefCost]; exact Finset.sum_congr rfl fun j hj ↦ by
            rw [h1 j (Finset.mem_filter.mp hj).2, mul_one],
        Finset.sum_eq_zero (fun j hj ↦ by rw [hgt j (Finset.mem_filter.mp hj).2, mul_zero])]; ring
    refine ⟨⟨fun j ↦ continuousKnapsackSorted_mem_Icc hg j, hsum_eq.le⟩, fun y hy ↦ ?_⟩
    let r : ℝ := w' k / g' k
    have hsum_nn : 0 ≤ ∑ j : Fin m, (w' j - r * g' j) *
        (continuousKnapsackSorted g' H j - y j) := Finset.sum_nonneg fun j _ ↦ by
      rcases lt_trichotomy j k with hjk | hjk | hkj
      · exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ (hg j)).mp (hanti j k hjk.le)))
          (sub_nonneg.mpr (by rw [h1 j hjk]; exact (hy.1 j).2))
      · subst hjk; simp [r, div_mul_cancel₀ _ (hg j).ne']
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (hg j)).mp
          (hanti k j hkj.le))) (sub_nonpos.mpr (by rw [hgt j hkj]; exact (hy.1 j).1))
    have hid : ∑ j : Fin m, (w' j - r * g' j) * (continuousKnapsackSorted g' H j - y j) =
        (lpObj w' (continuousKnapsackSorted g' H) - lpObj w' y) - r *
          (∑ j : Fin m, g' j * continuousKnapsackSorted g' H j - ∑ j : Fin m, g' j * y j) := by
      simp only [lpObj_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hid, hsum_eq] at hsum_nn
    linarith [mul_nonneg (div_nonneg (hw k) (hg k).le) (sub_nonneg.mpr hy.2)]
/-- Feasibility of `continuousKnapsackOpt` under `0 < g j` and `0 ≤ H`. -/
theorem continuousKnapsackOpt_isLPFeasible (w : Fin m → ℝ) {g : Fin m → ℝ}
    (hg : ∀ j, 0 < g j) {H : ℝ} (hH : 0 ≤ H) : IsLPFeasible g H (continuousKnapsackOpt w g H) := by
  rw [continuousKnapsackOpt_def]; dsimp only; set e := Tuple.sortDesc (fun j ↦ w j / g j)
  refine ⟨fun j ↦ continuousKnapsackSorted_mem_Icc (fun i ↦ hg (e i)) (e.symm j), ?_⟩
  rw [Fintype.sum_equiv e.symm _ (fun i ↦ (g ∘ e) i * continuousKnapsackSorted (g ∘ e) H i)
    fun j ↦ by simp]
  exact (continuousKnapsackSorted_isLPOptimal (w' := fun _ ↦ 0) (g' := g ∘ e)
    (fun _ ↦ le_rfl) (fun i ↦ hg (e i)) (fun _ _ _ ↦ by simp) hH).1.2
/-- **Exact LP optimality of Dantzig's greedy solver (`continuousKnapsackOpt`)** for
 under `0 ≤ w j`, `0 < g j`, `0 ≤ H`. -/
theorem continuousKnapsackOpt_isLPOptimal {w g : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hg : ∀ j, 0 < g j) {H : ℝ} (hH : 0 ≤ H) : IsLPOptimal w g H (continuousKnapsackOpt w g H) := by
  rw [continuousKnapsackOpt_def]; dsimp only; set e := Tuple.sortDesc (fun j ↦ w j / g j)
  have hopt := continuousKnapsackSorted_isLPOptimal (w' := w ∘ e) (g' := g ∘ e)
    (fun i ↦ hw (e i)) (fun i ↦ hg (e i))
    (fun _ _ hij ↦ Tuple.antitone_sortDesc (fun j ↦ w j / g j) hij) hH
  refine ⟨continuousKnapsackOpt_isLPFeasible w hg hH, fun y hy ↦ ?_⟩
  have hle := hopt.2 (y ∘ e) ⟨fun i ↦ hy.1 (e i), by
    rw [Fintype.sum_equiv e (fun i ↦ (g ∘ e) i * (y ∘ e) i) (fun j ↦ g j * y j) fun _ ↦ rfl]
    exact hy.2⟩
  rw [lpObj_def, lpObj_def] at hle
  rw [lpObj_def, lpObj_def, ← Fintype.sum_equiv e (fun i ↦ w (e i) * y (e i))
      (fun j ↦ w j * y j) fun _ ↦ rfl,
    Fintype.sum_equiv e.symm (fun j ↦ w j * continuousKnapsackSorted (g ∘ e) H (e.symm j))
      (fun i ↦ (w ∘ e) i * continuousKnapsackSorted (g ∘ e) H i) fun j ↦ by simp]; exact hle
/-- Optimal LP relaxation value `v_{\mathrm{LP}}^*` of . -/
noncomputable def ellisLPRelaxVal (t f g : Fin m → ℝ) (H : ℝ) : ℝ :=
  portfolioValLP t f (continuousKnapsackOpt (fun j ↦ f j * t j) g H)
theorem ellisLPRelaxVal_def (t f g : Fin m → ℝ) (H : ℝ) : ellisLPRelaxVal t f g H =
    portfolioValLP t f (continuousKnapsackOpt (fun j ↦ f j * t j) g H) := rfl
/-- Any LP-feasible vector has LP value at most `ellisLPRelaxVal`. -/
theorem portfolioValLP_le_ellisLPRelaxVal {t f g : Fin m → ℝ} {H : ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 < g j) (hH : 0 ≤ H) {x : Fin m → ℝ}
    (hx : IsLPFeasible g H x) : portfolioValLP t f x ≤ ellisLPRelaxVal t f g H :=
  (continuousKnapsackOpt_isLPOptimal (fun j ↦ mul_nonneg (hf j) (ht j)) hg hH).2 x hx
/-- Upper bound `portfolioVal 0 t f X ≤ ellisLPRelaxVal t f g H` for every feasible `X`. -/
theorem portfolioVal_le_ellisLPRelaxVal {t f g : Fin m → ℝ} {H : ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) (hH : 0 ≤ H) {X : Finset (Fin m)}
    (hX : IsFeasiblePortfolio g H X) : portfolioVal 0 t f X ≤ ellisLPRelaxVal t f g H := by
  let x : Fin m → ℝ := fun j ↦ if j ∈ X then 1 else 0
  have hx_feas : IsLPFeasible g H x := ⟨fun j ↦ by dsimp only [x]; split_ifs <;> norm_num,
    ((isFeasiblePortfolio_iff_isIntegerNLPFeasible g H X).mp hX).2⟩
  rw [← portfolioValVec_indicator_eq t f X]
  exact (portfolioValVec_le_lp ht hf hx_feas.1).trans
    (portfolioValLP_le_ellisLPRelaxVal ht (fun j ↦ (hf j).1) hg hH hx_feas)
end ContinuousKnapsack

/-! ### 3. Iterated Variable Elimination & Order Independence -/
section IteratedElimination
variable {m : ℕ}

/-- Conditional transformed utilities `\bar t` obtained by iteratively eliminating schools in `I`
(folded canonically over `I.sort (· ≤ ·)`). -/
noncomputable def elimSetUtility (t f : Fin m → ℝ) (I : Finset (Fin m)) : Fin m → ℝ :=
  (I.sort (· ≤ ·)).foldl (fun cur k j ↦ elimUtility (cur k) (f k) (cur j)) t
theorem elimSetUtility_def (t f : Fin m → ℝ) (I : Finset (Fin m)) : elimSetUtility t f I =
    (I.sort (· ≤ ·)).foldl (fun cur k j ↦ elimUtility (cur k) (f k) (cur j)) t := rfl
@[simp, grind =] theorem elimSetUtility_empty (t f : Fin m → ℝ) : elimSetUtility t f ∅ = t := by
  simp [elimSetUtility_def]
/-- Constant offset `\gamma = v(\mathcal{I})` accumulated by eliminating schools in `I`. -/
noncomputable def elimGamma (t f : Fin m → ℝ) (I : Finset (Fin m)) : ℝ := portfolioVal 0 t f I
theorem elimGamma_def (t f : Fin m → ℝ) (I : Finset (Fin m)) :
    elimGamma t f I = portfolioVal 0 t f I := rfl
@[simp, grind =] theorem elimGamma_empty (t f : Fin m → ℝ) : elimGamma t f ∅ = 0 := by
  simp [elimGamma_def]
theorem elimUtility_comm (t₁ t₂ f₁ f₂ x : ℝ) (hf₁ : f₁ ≤ 1) (hf₂ : f₂ ≤ 1) :
    elimUtility (elimUtility t₁ f₁ t₂) f₂ (elimUtility t₁ f₁ x) =
      elimUtility (elimUtility t₂ f₂ t₁) f₁ (elimUtility t₂ f₂ x) := by
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂ f₁ f₂
  · exact (this t₂ t₁ f₂ f₁ hf₂ hf₁ (le_of_not_ge h12)).symm
  have hE1 : elimUtility t₁ f₁ t₂ = t₂ - f₁ * t₁ := h12.eq_or_lt.elim
    (fun r ↦ by rw [r, elimUtility_of_le le_rfl]; ring) elimUtility_of_lt
  rw [hE1, elimUtility_of_le h12]
  by_cases hx1 : x ≤ t₁
  · have hlhs : (1 - f₁) * x ≤ t₂ - f₁ * t₁ := by
      linarith [mul_le_mul_of_nonneg_left hx1 (sub_nonneg.mpr hf₁)]
    rw [elimUtility_of_le hx1, elimUtility_of_le (hx1.trans h12), elimUtility_of_le hlhs,
      elimUtility_of_le (mul_le_mul_of_nonneg_left hx1 (sub_nonneg.mpr hf₂))]; ring
  · have ht1_x : t₁ < x := lt_of_not_ge hx1
    by_cases hx2 : x ≤ t₂
    · rw [elimUtility_of_lt ht1_x, elimUtility_of_le hx2,
        elimUtility_of_le (by linarith : x - f₁ * t₁ ≤ t₂ - f₁ * t₁)]
      rcases eq_or_lt_of_le hf₂ with rfl | hf2_lt
      · rw [elimUtility_of_le (by simp : (1 - (1 : ℝ)) * x ≤ (1 - 1) * t₁)]; ring
      · rw [elimUtility_of_lt (mul_lt_mul_of_pos_left ht1_x (sub_pos.mpr hf2_lt))]; ring
    · have hrhs : (1 - f₂) * t₁ < x - f₂ * t₂ := by
        linarith [mul_le_mul_of_nonneg_right hf₂ (sub_nonneg.mpr h12)]
      rw [elimUtility_of_lt ht1_x, elimUtility_of_lt (lt_of_not_ge hx2),
        elimUtility_of_lt (by linarith : t₂ - f₁ * t₁ < x - f₁ * t₁), elimUtility_of_lt hrhs]; ring
private lemma foldl_elimStep_perm {f : Fin m → ℝ} (hf : ∀ j, f j ≤ 1) {l₁ l₂ : List (Fin m)}
    (hperm : List.Perm l₁ l₂) (t : Fin m → ℝ) :
    l₁.foldl (fun cur k j ↦ elimUtility (cur k) (f k) (cur j)) t =
      l₂.foldl (fun cur k j ↦ elimUtility (cur k) (f k) (cur j)) t := by
  induction hperm generalizing t with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y _ =>
    simp only [List.foldl_cons]
    rw [show (fun j ↦ elimUtility (elimUtility (t y) (f y) (t x)) (f x)
        (elimUtility (t y) (f y) (t j))) = fun j ↦ elimUtility (elimUtility (t x) (f x) (t y))
        (f y) (elimUtility (t x) (f x) (t j)) from funext fun j ↦
          elimUtility_comm (t y) (t x) (f y) (f x) (t j) (hf y) (hf x)]
  | trans _ _ ih₁ ih₂ => exact (ih₁ t).trans (ih₂ t)
private lemma sort_insert_perm_cons {I : Finset (Fin m)} {k : Fin m} (hk : k ∉ I) :
    List.Perm ((insert k I).sort (· ≤ ·)) (k :: I.sort (· ≤ ·)) := by
  classical
  exact (List.perm_ext_iff_of_nodup ((insert k I).sort_nodup (· ≤ ·))
    (List.nodup_cons.mpr ⟨by simpa using hk, I.sort_nodup (· ≤ ·)⟩)).mpr fun a ↦ by simp
/-- Inserting `k ∉ I` updates `elimSetUtility` via one `elimUtility` step at `k`. -/
theorem elimSetUtility_insert (t : Fin m → ℝ) {f : Fin m → ℝ} (hf : ∀ i, f i ≤ 1)
    {k : Fin m} {I : Finset (Fin m)} (hk : k ∉ I) (j : Fin m) :
    elimSetUtility t f (insert k I) j =
      elimUtility (elimSetUtility t f I k) (f k) (elimSetUtility t f I j) := by
  have hperm := (sort_insert_perm_cons hk).trans (List.perm_append_comm (l₁ := [k]))
  simpa [elimSetUtility_def, List.foldl_append] using congrFun (foldl_elimStep_perm hf hperm t) j
/-- Order-independence form: inserting `k ∉ I` applies `elimUtility (t k) (f k)` first. -/
theorem elimSetUtility_insert_first (t : Fin m → ℝ) {f : Fin m → ℝ} (hf : ∀ i, f i ≤ 1)
    {k : Fin m} {I : Finset (Fin m)} (hk : k ∉ I) : elimSetUtility t f (insert k I) =
      elimSetUtility (fun j ↦ elimUtility (t k) (f k) (t j)) f I := by
  simpa [elimSetUtility_def, List.foldl_cons] using
    foldl_elimStep_perm hf (sort_insert_perm_cons hk) t
/-- Nonnegativity of `elimSetUtility` when `0 ≤ t j` and `f j ≤ 1` for all `j`. -/
theorem elimSetUtility_nonneg {t f : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j) (hf : ∀ j, f j ≤ 1)
    (I : Finset (Fin m)) (j : Fin m) : 0 ≤ elimSetUtility t f I j := by
  induction I using Finset.induction_on generalizing j with
  | empty => simp [ht j]
  | @insert k I hk ih =>
    rw [elimSetUtility_insert t hf hk j]; exact elimUtility_nonneg (ih j) (ih k) (hf k)
/-- Conditional utility elimination never increases a nonnegative utility
(`elimUtility tk fk tj ≤ tj`). -/
theorem elimUtility_le_self {tk fk tj : ℝ} (htk : 0 ≤ tk) (hfk : 0 ≤ fk) (htj : 0 ≤ tj) :
    elimUtility tk fk tj ≤ tj := by
  by_cases h : tj ≤ tk <;> [rw [elimUtility_of_le h]; rw [elimUtility_of_lt (lt_of_not_ge h)]] <;>
    nlinarith
/-- Monotonic contraction: `elimSetUtility t f I j ≤ t j` when `0 ≤ t` and `0 ≤ f ≤ 1`. -/
theorem elimSetUtility_le {t f : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (I : Finset (Fin m)) (j : Fin m) :
    elimSetUtility t f I j ≤ t j := by
  induction I using Finset.induction_on generalizing j with
  | empty => simp
  | @insert k I hk ih =>
    rw [elimSetUtility_insert t (fun a ↦ (hf a).2) hk j]
    exact (elimUtility_le_self (elimSetUtility_nonneg ht (fun a ↦ (hf a).2) I k)
      (hf k).1 (elimSetUtility_nonneg ht (fun a ↦ (hf a).2) I j)).trans (ih j)
/-- **Iterated variable elimination**: `v(I ∪ X; t) = v(I; t) + v(X; \bar t_I)`. -/
theorem portfolioVal_union_elimSetUtility (t : Fin m → ℝ) {f : Fin m → ℝ}
    (hf : ∀ j, f j ≤ 1) {I X : Finset (Fin m)} (hdisj : Disjoint I X) :
    portfolioVal 0 t f (I ∪ X) =
      portfolioVal 0 t f I + portfolioVal 0 (elimSetUtility t f I) f X := by
  induction I using Finset.induction_on generalizing t with
  | empty => simp
  | @insert k I hk ih =>
    rw [Finset.disjoint_insert_left] at hdisj
    have hnot : k ∉ I ∪ X := fun hm ↦ (Finset.mem_union.mp hm).elim hk hdisj.1
    rw [Finset.insert_union, portfolioVal_insert_elim t f hnot (hf k), ih _ hdisj.2,
      portfolioVal_insert_elim t f hk (hf k), elimSetUtility_insert_first t hf hk]; ring
/-- Inserting `k ∉ I` increments `elimGamma` by `f k * elimSetUtility t f I k`. -/
theorem elimGamma_insert (t : Fin m → ℝ) {f : Fin m → ℝ} (hf : ∀ j, f j ≤ 1)
    {k : Fin m} {I : Finset (Fin m)} (hk : k ∉ I) :
    elimGamma t f (insert k I) = elimGamma t f I + f k * elimSetUtility t f I k := by
  rw [elimGamma_def, elimGamma_def, ← Finset.union_singleton,
    portfolioVal_union_elimSetUtility t hf (Finset.disjoint_singleton_right.mpr hk),
    portfolioVal_singleton]; ring
end IteratedElimination

end Papers.arxiv_2205_01869
