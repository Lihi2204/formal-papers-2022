module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Underapproximation by
   Egyptian fractions", arXiv:2202.00191, https://arxiv.org/abs/2202.00191, DOI:
   https://doi.org/10.1016/j.jnt.2022.07.005. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00191.TwoTerm

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Best 2-Term Underapproximations for Small First Terms (`a₁ = 2` and `a₁ = 3`)

Formalization of Section 7 (`Best 2-term underapproximations for a₁ = 2 and a₁ = 3`,
lines 1157–1325) of Melvyn B. Nathanson, *Underapproximation by Egyptian fractions*
(`arXiv:2202.00191`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_00191.twoTerm_a1_eq_two_solutions`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_two_greedy`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_two_J6`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_two_J12`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_two_J30`
* `Papers.arxiv_2202_00191.isUniqueBest_twoTerm_a1_eq_two_of_not_mem`
* `Papers.arxiv_2202_00191.unique_best_twoTerm_a1_eq_two_of_not_mem`
* `Papers.arxiv_2202_00191.twoTerm_a1_eq_three_solutions`
* `Papers.arxiv_2202_00191.twoTerm_a1_eq_three_ineq_iff`
* `Papers.arxiv_2202_00191.a1_eq_three_equal_sum_identities`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_three_exceptional_four_five`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_three_exceptional_four_seven`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_three_greedy_iff`
* `Papers.arxiv_2202_00191.isBestUnderapproxSeq_greedySeqFin_two_a1_eq_three_iff`
* `Papers.arxiv_2202_00191.best_twoTerm_a1_eq_three_nonunique_iff`

## Source correspondence

* Theorem 6 (`Egyptian:theorem:underapproximation-a1=2`, lines 1162–1230):
  `best_twoTerm_a1_eq_two_greedy`, `best_twoTerm_a1_eq_two_J6`, `best_twoTerm_a1_eq_two_J12`,
  `best_twoTerm_a1_eq_two_J30`, `isUniqueBest_twoTerm_a1_eq_two_of_not_mem`,
  `unique_best_twoTerm_a1_eq_two_of_not_mem`, `twoTerm_a1_eq_two_solutions`.
* Theorem 7 (`Egyptian:theorem:underapproximation-a1=3`, lines 1238–1325):
  `twoTerm_a1_eq_three_solutions`, `twoTerm_a1_eq_three_ineq_iff`,
  `a1_eq_three_equal_sum_identities`, `best_twoTerm_a1_eq_three_exceptional_four_five`,
  `best_twoTerm_a1_eq_three_exceptional_four_seven`, `best_twoTerm_a1_eq_three_greedy_iff`,
  `isBestUnderapproxSeq_greedySeqFin_two_a1_eq_three_iff`,
  `best_twoTerm_a1_eq_three_nonunique_iff`.
-/

public section

namespace Papers.arxiv_2202_00191

/-! ### Candidate reduction helpers -/

private lemma twoTerm_candidate_a2_eq {a₁ a₂ x₁ x₂ : ℕ} (ha1 : 2 ≤ a₁)
    (ha2 : a₁ * (a₁ - 1) + 1 ≤ a₂) (hx1 : 2 ≤ x₁) (hx12 : x₁ ≤ x₂)
    (hne : (x₁, x₂) ≠ (a₁, a₂))
    (hineq : (1 : ℝ) / a₁ + 1 / a₂ ≤ 1 / x₁ + 1 / x₂ ∧
      (1 : ℝ) / x₁ + 1 / x₂ < 1 / a₁ + 1 / ((a₂ : ℝ) - 1)) :
    (x₁, x₂) ∈ twoTermCandidateSet a₁ ∧ a₂ = twoTermCandidateA2 a₁ x₁ x₂ := by
  have hb := twoTerm_candidate_bounds ha1 ha2 hx1 hx12 hne hineq
  have hmem : (x₁, x₂) ∈ twoTermCandidateSet a₁ :=
    mem_twoTermCandidateSet_iff.mpr ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
  obtain ⟨-, hb2, hlo, hhi, -, -⟩ := twoTerm_candidate_a2_properties ha1 hmem
  set b : ℕ := twoTermCandidateA2 a₁ x₁ x₂
  have ha2_ge3 : 3 ≤ a₂ := by
    have hmul : 2 * 1 ≤ a₁ * (a₁ - 1) := Nat.mul_le_mul ha1 (by omega)
    omega
  refine ⟨hmem, ?_⟩
  by_contra hne_b
  rcases lt_or_gt_of_ne hne_b with hlt | hgt
  · have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by positivity
    have hle_sub : (a₂ : ℝ) ≤ (b : ℝ) - 1 := by
      have hsub_nat : a₂ ≤ b - 1 := by omega
      have hcast : (a₂ : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hsub_nat
      rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
    have hinv := one_div_le_one_div_of_le ha2_pos hle_sub
    linarith [hineq.1, hhi]
  · have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hle_sub : (b : ℝ) ≤ (a₂ : ℝ) - 1 := by
      have hsub_nat : b ≤ a₂ - 1 := by omega
      have hcast : (b : ℝ) ≤ ((a₂ - 1 : ℕ) : ℝ) := by exact_mod_cast hsub_nat
      rwa [Nat.cast_sub (by omega : 1 ≤ a₂), Nat.cast_one] at hcast
    have hinv := one_div_le_one_div_of_le hb_pos hle_sub
    linarith [hineq.2, hlo]

private lemma competing_of_mem_harmonicSubinterval {a₁ a₂ : ℕ} {θ : ℝ} {x : Fin 2 → ℕ}
    (ha1 : 2 ≤ a₁) (ha2 : a₁ ^ 2 - a₁ + 1 ≤ a₂) (hθ : θ ∈ harmonicSubinterval a₁ a₂)
    (hx_mem : x ∈ underapproxSet 2 θ)
    (hle : (1 : ℝ) / a₁ + 1 / a₂ ≤ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ))
    (hne : x ≠ ![a₁, a₂]) :
    (x 0, x 1) ∈ twoTermCandidateSet a₁ ∧ a₂ = twoTermCandidateA2 a₁ (x 0) (x 1) := by
  have hx_eq : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [mem_underapproxSet_iff, hx_eq, isUnderapproxSeq_fin_two_iff] at hx_mem
  obtain ⟨hx0, hx01, hx_lt_θ⟩ := hx_mem
  have hθ_le : θ ≤ (1 : ℝ) / a₁ + 1 / ((a₂ : ℝ) - 1) := (mem_harmonicSubinterval_iff.mp hθ).2
  have hsum_x : ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) = (1 : ℝ) / (x 0 : ℝ) + 1 / (x 1 : ℝ) := by
    rw [Fin.sum_univ_two]
  have hne_pair : (x 0, x 1) ≠ (a₁, a₂) := fun hp ↦ hne (by
    obtain ⟨h0, h1⟩ := Prod.mk.inj hp
    rw [hx_eq, h0, h1])
  have ha2_mul : a₁ * (a₁ - 1) + 1 ≤ a₂ := by
    have : a₁ ^ 2 - a₁ = a₁ * (a₁ - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_two]
    omega
  exact twoTerm_candidate_a2_eq ha1 ha2_mul hx0 hx01 hne_pair
    ⟨by linarith, lt_of_lt_of_le hx_lt_θ hθ_le⟩

/-! ### Theorem 6: Best 2-term underapproximations for `a₁ = 2` -/

/-- Complete list of candidate pairs `(x₁, x₂) ∈ twoTermCandidateSet 2` and their associated
denominators `twoTermCandidateA2 2 x₁ x₂`. -/
theorem twoTerm_a1_eq_two_solutions :
    (∀ x₁ x₂ : ℕ, (x₁, x₂) ∈ twoTermCandidateSet 2 ↔
      (x₁, x₂) ∈ ({(3, 3), (3, 4), (3, 5)} : Finset (ℕ × ℕ))) ∧
    (twoTermCandidateA2 2 3 3 = 6 ∧ twoTermCandidateA2 2 3 4 = 12 ∧
      twoTermCandidateA2 2 3 5 = 30) := by
  refine ⟨fun x₁ x₂ ↦ ?_, ?_⟩
  · constructor
    · intro hp
      rw [mem_twoTermCandidateSet_iff] at hp
      obtain ⟨hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩ := hp
      have hx1 : x₁ = 3 := by omega
      subst hx1
      norm_num at hx2_hi
      have hx2_lt : x₂ < 6 := by exact_mod_cast hx2_hi
      interval_cases x₂ <;> simp
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rw [mem_twoTermCandidateSet_iff]; norm_num
  · refine ⟨?_, ?_, ?_⟩ <;>
      · rw [twoTermCandidateA2_def, Nat.ceil_eq_iff (by norm_num)]; norm_num

private lemma a1_eq_two_competing_eq {a₂ : ℕ} {θ : ℝ} {x : Fin 2 → ℕ} (ha2 : 3 ≤ a₂)
    (hθ : θ ∈ harmonicSubinterval 2 a₂) (hx : x ∈ underapproxSet 2 θ)
    (hle : (1 : ℝ) / 2 + 1 / a₂ ≤ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) (hne : x ≠ ![2, a₂]) :
    (a₂ = 6 ∧ x = ![3, 3]) ∨ (a₂ = 12 ∧ x = ![3, 4]) ∨ (a₂ = 30 ∧ x = ![3, 5]) := by
  obtain ⟨hmem, ha2_eq⟩ := competing_of_mem_harmonicSubinterval (by decide) ha2 hθ hx hle hne
  have hsol := (twoTerm_a1_eq_two_solutions.1 (x 0) (x 1)).mp hmem
  have hval := twoTerm_a1_eq_two_solutions.2
  have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hsol
  rcases hsol with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
  · left
    rw [hx0, hx1, hval.1] at ha2_eq
    exact ⟨ha2_eq, by rw [hx_eq, hx0, hx1]⟩
  · right; left
    rw [hx0, hx1, hval.2.1] at ha2_eq
    exact ⟨ha2_eq, by rw [hx_eq, hx0, hx1]⟩
  · right; right
    rw [hx0, hx1, hval.2.2] at ha2_eq
    exact ⟨ha2_eq, by rw [hx_eq, hx0, hx1]⟩

/-- Greedy optimality for `a₁ = 2`: for every `a₂ ≥ 3` and `θ ∈ harmonicSubinterval 2 a₂`,
`![2, a₂]` is both the `2`-term greedy underapproximation and a best `2`-term underapproximation of
`θ`. -/
theorem best_twoTerm_a1_eq_two_greedy {a₂ : ℕ} (ha2 : 3 ≤ a₂) {θ : ℝ}
    (hθ : θ ∈ harmonicSubinterval 2 a₂) :
    IsGreedySeq θ ![2, a₂] ∧ IsBestUnderapproxSeq θ ![2, a₂] := by
  have hgre := isGreedySeq_of_mem_harmonicSubinterval (by decide) ha2 hθ
  refine ⟨hgre, (isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hgre.mem_Ioc).mpr ⟨?_, ?_⟩⟩
  · rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by omega, (mem_harmonicSubinterval_iff.mp hθ).1⟩
  · intro x hx
    by_contra! hgt
    have hsum2 : ∑ i : Fin 2, (1 : ℝ) / ((![2, a₂] i : ℕ) : ℝ) = (1 : ℝ) / 2 + 1 / a₂ := by
      norm_num [Fin.sum_univ_two]
    rw [hsum2] at hgt
    have hne : x ≠ ![2, a₂] := fun heq ↦ by
      subst heq
      rw [hsum2] at hgt
      exact lt_irrefl _ hgt
    rcases a1_eq_two_competing_eq ha2 hθ hx hgt.le hne with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · norm_num [Fin.sum_univ_two] at hgt

private lemma best_twoTerm_a1_eq_two_tie_helper {a₂ x₁ x₂ : ℕ} (ha2 : 3 ≤ a₂)
    {θ : ℝ} (hθ : θ ∈ harmonicSubinterval 2 a₂) (hx1 : 2 ≤ x₁) (hx12 : x₁ ≤ x₂)
    (heq_sum : (1 : ℝ) / x₁ + 1 / x₂ = (1 : ℝ) / 2 + 1 / a₂)
    (honly : ∀ x : Fin 2 → ℕ, x ∈ underapproxSet 2 θ →
      ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) = (1 : ℝ) / 2 + 1 / a₂ → x ≠ ![2, a₂] →
      x = ![x₁, x₂]) :
    IsBestUnderapproxSeq θ ![2, a₂] ∧ IsBestUnderapproxSeq θ ![x₁, x₂] ∧
      ∀ x : Fin 2 → ℕ, IsBestUnderapproxSeq θ x ↔ (x = ![2, a₂] ∨ x = ![x₁, x₂]) := by
  have hbest_a := (best_twoTerm_a1_eq_two_greedy ha2 hθ).2
  have hθ_Ioc := (best_twoTerm_a1_eq_two_greedy ha2 hθ).1.mem_Ioc
  have hsum_a : ∑ i : Fin 2, (1 : ℝ) / ((![2, a₂] i : ℕ) : ℝ) = (1 : ℝ) / 2 + 1 / a₂ := by
    norm_num [Fin.sum_univ_two]
  have hbest_eq : bestUnderapprox 2 θ = (1 : ℝ) / 2 + 1 / a₂ := by
    rw [(isBestUnderapproxSeq_iff.mp hbest_a).2, hsum_a]
  have hx_mem : ![x₁, x₂] ∈ underapproxSet 2 θ := by
    rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨hx1, hx12, heq_sum ▸ (mem_harmonicSubinterval_iff.mp hθ).1⟩
  have hsum_x : ∑ i : Fin 2, (1 : ℝ) / ((![x₁, x₂] i : ℕ) : ℝ) = (1 : ℝ) / 2 + 1 / a₂ := by
    simpa [Fin.sum_univ_two] using heq_sum
  have hbest_x : IsBestUnderapproxSeq θ ![x₁, x₂] :=
    (isBestUnderapproxSeq_iff).mpr ⟨hx_mem, hbest_eq.trans hsum_x.symm⟩
  refine ⟨hbest_a, hbest_x, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · by_cases hxa : x = ![2, a₂]
    · exact Or.inl hxa
    · obtain ⟨hx_u, hx_sup⟩ := isBestUnderapproxSeq_iff.mp hx
      exact Or.inr (honly x hx_u (hx_sup.symm.trans hbest_eq) hxa)
  · rcases hx with rfl | rfl <;> assumption

/-- On `harmonicSubinterval 2 6 = Set.Ioc (2 / 3) (7 / 10)`, `![2, 6]` and `![3, 3]` are the only
best `2`-term underapproximations of `θ`. -/
theorem best_twoTerm_a1_eq_two_J6 {θ : ℝ} (hθ : θ ∈ harmonicSubinterval 2 6) :
    harmonicSubinterval 2 6 = Set.Ioc (2 / 3 : ℝ) (7 / 10) ∧
      IsBestUnderapproxSeq θ ![2, 6] ∧ IsBestUnderapproxSeq θ ![3, 3] ∧
      ∀ x : Fin 2 → ℕ, IsBestUnderapproxSeq θ x ↔ (x = ![2, 6] ∨ x = ![3, 3]) := by
  have hJ : harmonicSubinterval 2 6 = Set.Ioc (2 / 3 : ℝ) (7 / 10) := by
    rw [harmonicSubinterval_def]; congr 1 <;> norm_num
  refine ⟨hJ, best_twoTerm_a1_eq_two_tie_helper (by decide) hθ (by decide) (by decide)
    (by norm_num) fun x hx hsum hne ↦ ?_⟩
  rcases a1_eq_two_competing_eq (by decide) hθ hx hsum.ge hne with
    ⟨_, rfl⟩ | ⟨h12, _⟩ | ⟨h30, _⟩
  · rfl
  · omega
  · omega

/-- On `harmonicSubinterval 2 12 = Set.Ioc (7 / 12) (13 / 22)`, `![2, 12]` and `![3, 4]` are the
only best `2`-term underapproximations of `θ`. -/
theorem best_twoTerm_a1_eq_two_J12 {θ : ℝ} (hθ : θ ∈ harmonicSubinterval 2 12) :
    harmonicSubinterval 2 12 = Set.Ioc (7 / 12 : ℝ) (13 / 22) ∧
      IsBestUnderapproxSeq θ ![2, 12] ∧ IsBestUnderapproxSeq θ ![3, 4] ∧
      ∀ x : Fin 2 → ℕ, IsBestUnderapproxSeq θ x ↔ (x = ![2, 12] ∨ x = ![3, 4]) := by
  have hJ : harmonicSubinterval 2 12 = Set.Ioc (7 / 12 : ℝ) (13 / 22) := by
    rw [harmonicSubinterval_def]; congr 1 <;> norm_num
  refine ⟨hJ, best_twoTerm_a1_eq_two_tie_helper (by decide) hθ (by decide) (by decide)
    (by norm_num) fun x hx hsum hne ↦ ?_⟩
  rcases a1_eq_two_competing_eq (by decide) hθ hx hsum.ge hne with
    ⟨h6, _⟩ | ⟨_, rfl⟩ | ⟨h30, _⟩
  · omega
  · rfl
  · omega

/-- On `harmonicSubinterval 2 30 = Set.Ioc (8 / 15) (31 / 58)`, `![2, 30]` and `![3, 5]` are the
only best `2`-term underapproximations of `θ`. -/
theorem best_twoTerm_a1_eq_two_J30 {θ : ℝ} (hθ : θ ∈ harmonicSubinterval 2 30) :
    harmonicSubinterval 2 30 = Set.Ioc (8 / 15 : ℝ) (31 / 58) ∧
      IsBestUnderapproxSeq θ ![2, 30] ∧ IsBestUnderapproxSeq θ ![3, 5] ∧
      ∀ x : Fin 2 → ℕ, IsBestUnderapproxSeq θ x ↔ (x = ![2, 30] ∨ x = ![3, 5]) := by
  have hJ : harmonicSubinterval 2 30 = Set.Ioc (8 / 15 : ℝ) (31 / 58) := by
    rw [harmonicSubinterval_def]; congr 1 <;> norm_num
  refine ⟨hJ, best_twoTerm_a1_eq_two_tie_helper (by decide) hθ (by decide) (by decide)
    (by norm_num) fun x hx hsum hne ↦ ?_⟩
  rcases a1_eq_two_competing_eq (by decide) hθ hx hsum.ge hne with
    ⟨h6, _⟩ | ⟨h12, _⟩ | ⟨_, rfl⟩
  · omega
  · omega
  · rfl

/-- For any `θ ∉ harmonicSubinterval 2 6 ∪ harmonicSubinterval 2 12 ∪ harmonicSubinterval 2 30`
and `a₂ ≥ 3` with `θ ∈ harmonicSubinterval 2 a₂`, `![2, a₂]` is the unique best `2`-term
underapproximation of `θ`. -/
theorem isUniqueBest_twoTerm_a1_eq_two_of_not_mem {θ : ℝ}
    (hnot : θ ∉ harmonicSubinterval 2 6 ∪ harmonicSubinterval 2 12 ∪ harmonicSubinterval 2 30) :
    ∀ a₂ : ℕ, 3 ≤ a₂ → θ ∈ harmonicSubinterval 2 a₂ → IsUniqueBestUnderapproxSeq θ ![2, a₂] := by
  intro a₂ ha2 hθ
  have hθ_Ioc := (isGreedySeq_of_mem_harmonicSubinterval (by decide) ha2 hθ).mem_Ioc
  refine (isUniqueBestUnderapproxSeq_iff_forall_imp_eq (n := 2) (by decide) hθ_Ioc).mpr ⟨?_, ?_⟩
  · rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by omega, (mem_harmonicSubinterval_iff.mp hθ).1⟩
  · intro x hx hle
    by_contra hne
    have hsum2 : ∑ i : Fin 2, (1 : ℝ) / ((![2, a₂] i : ℕ) : ℝ) = (1 : ℝ) / 2 + 1 / a₂ := by
      norm_num [Fin.sum_univ_two]
    rw [hsum2] at hle
    rcases a1_eq_two_competing_eq ha2 hθ hx hle hne with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hnot (Or.inl (Or.inl hθ))
    · exact hnot (Or.inl (Or.inr hθ))
    · exact hnot (Or.inr hθ)

/-- For `θ ∈ harmonicInterval 2` outside
`harmonicSubinterval 2 6 ∪ harmonicSubinterval 2 12 ∪ harmonicSubinterval 2 30`, there exists
`a₂ ≥ 3` with `θ ∈ harmonicSubinterval 2 a₂` giving the unique best `2`-term underapproximation. -/
theorem unique_best_twoTerm_a1_eq_two_of_not_mem {θ : ℝ} (hθ : θ ∈ harmonicInterval 2)
    (hnot : θ ∉ harmonicSubinterval 2 6 ∪ harmonicSubinterval 2 12 ∪ harmonicSubinterval 2 30) :
    ∃ a₂ : ℕ, 3 ≤ a₂ ∧ θ ∈ harmonicSubinterval 2 a₂ ∧ IsUniqueBestUnderapproxSeq θ ![2, a₂] := by
  rw [← iUnion_harmonicSubinterval_eq_harmonicInterval (by decide : 2 ≤ 2)] at hθ
  obtain ⟨a₂, ha2, hmem⟩ := Set.mem_iUnion₂.mp hθ
  have ha2_ge : 3 ≤ a₂ := by simpa using ha2
  exact ⟨a₂, ha2_ge, hmem, isUniqueBest_twoTerm_a1_eq_two_of_not_mem hnot a₂ ha2_ge hmem⟩

/-! ### Theorem 7: Best 2-term underapproximations for `a₁ = 3` -/

/-- Complete 10-entry classification of `twoTermCandidateSet 3` and the corresponding values of
`twoTermCandidateA2 3 x₁ x₂`. -/
theorem twoTerm_a1_eq_three_solutions :
    (∀ x₁ x₂ : ℕ, (x₁, x₂) ∈ twoTermCandidateSet 3 ↔
      (x₁, x₂) ∈ ({(4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11),
        (5, 5), (5, 6), (5, 7)} : Finset (ℕ × ℕ))) ∧
    (twoTermCandidateA2 3 4 5 = 9 ∧ twoTermCandidateA2 3 4 6 = 12 ∧
      twoTermCandidateA2 3 4 7 = 17 ∧ twoTermCandidateA2 3 4 8 = 24 ∧
      twoTermCandidateA2 3 4 9 = 36 ∧ twoTermCandidateA2 3 4 10 = 60 ∧
      twoTermCandidateA2 3 4 11 = 132 ∧ twoTermCandidateA2 3 5 5 = 15 ∧
      twoTermCandidateA2 3 5 6 = 30 ∧ twoTermCandidateA2 3 5 7 = 105) := by
  refine ⟨fun x₁ x₂ ↦ ?_, ?_⟩
  · constructor
    · intro hp
      rw [mem_twoTermCandidateSet_iff] at hp
      obtain ⟨hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩ := hp
      interval_cases x₁
      · norm_num at hx2_hi
        have hx2_lt : x₂ < 12 := by exact_mod_cast hx2_hi
        interval_cases x₂ <;> simp
      · norm_num at hx2_hi
        have hx2_lt : x₂ < 8 := by exact_mod_cast (by linarith : (x₂ : ℝ) < 8)
        interval_cases x₂ <;> simp
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rw [mem_twoTermCandidateSet_iff]; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [twoTermCandidateA2_def, Nat.ceil_eq_iff (by norm_num)]; norm_num

/-- Complete classification of solutions `(x₁, x₂) ≠ (3, a₂)` with `a₂ ≥ 7` and `2 ≤ x₁ ≤ x₂` of
the Diophantine inequality `1 / 3 + 1 / a₂ ≤ 1 / x₁ + 1 / x₂ < 1 / 3 + 1 / (a₂ - 1)`. -/
theorem twoTerm_a1_eq_three_ineq_iff {a₂ x₁ x₂ : ℕ} (ha2 : 7 ≤ a₂) (hx1 : 2 ≤ x₁)
    (hx12 : x₁ ≤ x₂) (hne : (x₁, x₂) ≠ (3, a₂)) :
    ((1 : ℝ) / 3 + 1 / a₂ ≤ 1 / x₁ + 1 / x₂ ∧
      (1 : ℝ) / x₁ + 1 / x₂ < 1 / 3 + 1 / ((a₂ : ℝ) - 1)) ↔
      (x₁, x₂, a₂) ∈ ({(4, 5, 9), (4, 6, 12), (4, 7, 17), (4, 8, 24), (4, 9, 36),
        (4, 10, 60), (4, 11, 132), (5, 5, 15), (5, 6, 30), (5, 7, 105)} :
          Finset (ℕ × ℕ × ℕ)) := by
  constructor
  · intro hineq
    have ha2_mul : 3 * (3 - 1) + 1 ≤ a₂ := by omega
    obtain ⟨hmem, ha2_eq⟩ := twoTerm_candidate_a2_eq (by decide) ha2_mul hx1 hx12 hne hineq
    have hsol := (twoTerm_a1_eq_three_solutions.1 x₁ x₂).mp hmem
    have hval := twoTerm_a1_eq_three_solutions.2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hsol ⊢
    rcases hsol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp [hval] at ha2_eq; simp [ha2_eq]
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · norm_num

/-- All eight equal-sum rational identities with left summand `1 / 3`. -/
theorem a1_eq_three_equal_sum_identities :
    ((1 : ℚ) / 3 + 1 / 12 = 1 / 4 + 1 / 6 ∧ (1 : ℚ) / 4 + 1 / 6 = 5 / 12) ∧
    ((1 : ℚ) / 3 + 1 / 15 = 1 / 5 + 1 / 5 ∧ (1 : ℚ) / 5 + 1 / 5 = 2 / 5) ∧
    ((1 : ℚ) / 3 + 1 / 24 = 1 / 4 + 1 / 8 ∧ (1 : ℚ) / 4 + 1 / 8 = 3 / 8) ∧
    ((1 : ℚ) / 3 + 1 / 30 = 1 / 5 + 1 / 6 ∧ (1 : ℚ) / 5 + 1 / 6 = 11 / 30) ∧
    ((1 : ℚ) / 3 + 1 / 36 = 1 / 4 + 1 / 9 ∧ (1 : ℚ) / 4 + 1 / 9 = 13 / 36) ∧
    ((1 : ℚ) / 3 + 1 / 60 = 1 / 4 + 1 / 10 ∧ (1 : ℚ) / 4 + 1 / 10 = 7 / 20) ∧
    ((1 : ℚ) / 3 + 1 / 105 = 1 / 5 + 1 / 7 ∧ (1 : ℚ) / 5 + 1 / 7 = 12 / 35) ∧
    ((1 : ℚ) / 3 + 1 / 132 = 1 / 4 + 1 / 11 ∧ (1 : ℚ) / 4 + 1 / 11 = 15 / 44) := by
  norm_num

private lemma a1_eq_three_competing_case {a₂ : ℕ} {θ : ℝ} {x : Fin 2 → ℕ}
    (ha2 : 7 ≤ a₂) (hθ : θ ∈ harmonicSubinterval 3 a₂) (hx : x ∈ underapproxSet 2 θ)
    (hle : (1 : ℝ) / 3 + 1 / a₂ ≤ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ)) (hne : x ≠ ![3, a₂]) :
    (a₂ = 9 ∧ x = ![4, 5] ∧ (9 : ℝ) / 20 < θ) ∨
      (a₂ = 17 ∧ x = ![4, 7] ∧ (11 : ℝ) / 28 < θ) ∨
      (a₂ ∈ ({12, 15, 24, 30, 36, 60, 105, 132} : Finset ℕ) ∧
        ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) = (1 : ℝ) / 3 + 1 / a₂) := by
  have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hx_lt_θ : ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) < θ := (mem_underapproxSet_iff.mp hx).sum_lt
  have hmem_u := mem_underapproxSet_iff.mp hx
  rw [hx_eq, isUnderapproxSeq_fin_two_iff] at hmem_u
  have hineq : (1 : ℝ) / 3 + 1 / a₂ ≤ 1 / (x 0 : ℝ) + 1 / (x 1 : ℝ) ∧
      (1 : ℝ) / (x 0 : ℝ) + 1 / (x 1 : ℝ) < 1 / 3 + 1 / ((a₂ : ℝ) - 1) := by
    rw [Fin.sum_univ_two] at hle
    exact ⟨hle, lt_of_lt_of_le hmem_u.2.2 (mem_harmonicSubinterval_iff.mp hθ).2⟩
  have hne_pair : (x 0, x 1) ≠ (3, a₂) := fun hp ↦ hne (by
    obtain ⟨h0, h1⟩ := Prod.mk.inj hp
    rw [hx_eq, h0, h1])
  have htri := (twoTerm_a1_eq_three_ineq_iff ha2 hmem_u.1 hmem_u.2.1 hne_pair).mp hineq
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htri
  rcases htri with ⟨hx0, hx1, rfl⟩ | ⟨hx0, hx1, rfl⟩ | ⟨hx0, hx1, rfl⟩ | ⟨hx0, hx1, rfl⟩ |
    ⟨hx0, hx1, rfl⟩ | ⟨hx0, hx1, rfl⟩ | ⟨hx0, hx1, rfl⟩ | ⟨hx0, hx1, rfl⟩ |
    ⟨hx0, hx1, rfl⟩ | ⟨hx0, hx1, rfl⟩
  · left; refine ⟨rfl, by rw [hx_eq, hx0, hx1], ?_⟩
    rw [hx_eq, hx0, hx1] at hx_lt_θ; norm_num [Fin.sum_univ_two] at hx_lt_θ; exact hx_lt_θ
  · right; right; refine ⟨by decide, ?_⟩
    rw [hx_eq, hx0, hx1]; norm_num [Fin.sum_univ_two]
  · right; left; refine ⟨rfl, by rw [hx_eq, hx0, hx1], ?_⟩
    rw [hx_eq, hx0, hx1] at hx_lt_θ; norm_num [Fin.sum_univ_two] at hx_lt_θ; exact hx_lt_θ
  all_goals
    right; right; refine ⟨by decide, ?_⟩
    rw [hx_eq, hx0, hx1]; norm_num [Fin.sum_univ_two]

/-- On `(9 / 20, 11 / 24] ⊆ harmonicSubinterval 3 9`, `![4, 5]` is the unique best `2`-term
underapproximation of `θ`. -/
theorem best_twoTerm_a1_eq_three_exceptional_four_five
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (9 / 20 : ℝ) (11 / 24)) :
    θ ∈ harmonicSubinterval 3 9 ∧ IsUniqueBestUnderapproxSeq θ ![4, 5] := by
  have hsub : θ ∈ harmonicSubinterval 3 9 := by
    rw [mem_harmonicSubinterval_iff]
    norm_num at hθ ⊢
    exact ⟨by linarith, by linarith⟩
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨hsub, (isUniqueBestUnderapproxSeq_iff_forall_imp_eq (n := 2) (by decide) hθ_Ioc).mpr
    ⟨?_, ?_⟩⟩
  · rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by decide, by norm_num; exact hθ.1⟩
  · intro x hx hle
    by_contra hne
    have hsum45 : ∑ i : Fin 2, (1 : ℝ) / ((![4, 5] i : ℕ) : ℝ) = (9 : ℝ) / 20 := by
      norm_num [Fin.sum_univ_two]
    rw [hsum45] at hle
    have hne39 : x ≠ ![3, 9] := fun heq ↦ by
      subst heq
      norm_num [Fin.sum_univ_two] at hle
    have hge39 : (1 : ℝ) / 3 + 1 / 9 ≤ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) := by linarith
    rcases a1_eq_three_competing_case (by decide) hsub hx hge39 hne39 with
      ⟨_, hx_eq, _⟩ | ⟨h17, _⟩ | ⟨hmem8, _⟩
    · exact hne hx_eq
    · omega
    · simp at hmem8

/-- On `(11 / 28, 19 / 48] ⊆ harmonicSubinterval 3 17`, `![4, 7]` is the unique best `2`-term
underapproximation of `θ`. -/
theorem best_twoTerm_a1_eq_three_exceptional_four_seven
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (11 / 28 : ℝ) (19 / 48)) :
    θ ∈ harmonicSubinterval 3 17 ∧ IsUniqueBestUnderapproxSeq θ ![4, 7] := by
  have hsub : θ ∈ harmonicSubinterval 3 17 := by
    rw [mem_harmonicSubinterval_iff]
    norm_num at hθ ⊢
    exact ⟨by linarith, by linarith⟩
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨hsub, (isUniqueBestUnderapproxSeq_iff_forall_imp_eq (n := 2) (by decide) hθ_Ioc).mpr
    ⟨?_, ?_⟩⟩
  · rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by decide, by norm_num; exact hθ.1⟩
  · intro x hx hle
    by_contra hne
    have hsum47 : ∑ i : Fin 2, (1 : ℝ) / ((![4, 7] i : ℕ) : ℝ) = (11 : ℝ) / 28 := by
      norm_num [Fin.sum_univ_two]
    rw [hsum47] at hle
    have hne317 : x ≠ ![3, 17] := fun heq ↦ by
      subst heq
      norm_num [Fin.sum_univ_two] at hle
    have hge317 : (1 : ℝ) / 3 + 1 / 17 ≤ ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) := by linarith
    rcases a1_eq_three_competing_case (by decide) hsub hx hge317 hne317 with
      ⟨h9, _⟩ | ⟨_, hx_eq, _⟩ | ⟨hmem8, _⟩
    · omega
    · exact hne hx_eq
    · simp at hmem8

private lemma best_twoTerm_a1_eq_three_of_sub {a₂ : ℕ} {θ : ℝ} (ha2 : 7 ≤ a₂)
    (hθ : θ ∈ harmonicSubinterval 3 a₂)
    (hnot : θ ∉ Set.Ioc (9 / 20 : ℝ) (11 / 24) ∪ Set.Ioc (11 / 28 : ℝ) (19 / 48)) :
    IsBestUnderapproxSeq θ ![3, a₂] := by
  have hgre := isGreedySeq_of_mem_harmonicSubinterval (by decide) ha2 hθ
  refine (isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hgre.mem_Ioc).mpr ⟨?_, ?_⟩
  · rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨by decide, by omega, (mem_harmonicSubinterval_iff.mp hθ).1⟩
  · intro x hx
    by_contra! hgt
    have hsum3 : ∑ i : Fin 2, (1 : ℝ) / ((![3, a₂] i : ℕ) : ℝ) = (1 : ℝ) / 3 + 1 / a₂ := by
      norm_num [Fin.sum_univ_two]
    rw [hsum3] at hgt
    have hne : x ≠ ![3, a₂] := fun heq ↦ by
      subst heq
      rw [hsum3] at hgt
      exact lt_irrefl _ hgt
    rcases a1_eq_three_competing_case ha2 hθ hx hgt.le hne with
      ⟨rfl, _, h920⟩ | ⟨rfl, _, h1128⟩ | ⟨_, hsum_eq⟩
    · have hle := (mem_harmonicSubinterval_iff.mp hθ).2
      norm_num at hle
      exact hnot (Or.inl ⟨h920, hle⟩)
    · have hle := (mem_harmonicSubinterval_iff.mp hθ).2
      norm_num at hle
      exact hnot (Or.inr ⟨h1128, hle⟩)
    · linarith

private lemma not_best_twoTerm_a1_eq_three_of_exc {a₂ : ℕ} {θ : ℝ} (ha2 : 7 ≤ a₂)
    (hθ : θ ∈ harmonicSubinterval 3 a₂)
    (hexc : θ ∈ Set.Ioc (9 / 20 : ℝ) (11 / 24) ∪ Set.Ioc (11 / 28 : ℝ) (19 / 48)) :
    ¬ IsBestUnderapproxSeq θ ![3, a₂] := by
  intro hbest
  have hθ_Ioc := (isGreedySeq_of_mem_harmonicSubinterval (by decide) ha2 hθ).mem_Ioc
  rcases hexc with h45 | h47
  · obtain ⟨hsub9, huniq45⟩ := best_twoTerm_a1_eq_three_exceptional_four_five h45
    have h9 : a₂ = 9 := by
      by_contra hne
      exact (Set.disjoint_left.mp
        (disjoint_harmonicSubinterval (by decide) ha2 (by decide) (by decide)
          (fun h ↦ hne (Prod.mk.inj h).2)) hθ) hsub9
    subst h9
    have hle := ((isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hθ_Ioc).mp hbest).2
      ![4, 5] ((isBestUnderapproxSeq_iff.mp (isUniqueBestUnderapproxSeq_iff.mp huniq45).1).1)
    norm_num [Fin.sum_univ_two] at hle
  · obtain ⟨hsub17, huniq47⟩ := best_twoTerm_a1_eq_three_exceptional_four_seven h47
    have h17 : a₂ = 17 := by
      by_contra hne
      exact (Set.disjoint_left.mp
        (disjoint_harmonicSubinterval (by decide) ha2 (by decide) (by decide)
          (fun h ↦ hne (Prod.mk.inj h).2)) hθ) hsub17
    subst h17
    have hle := ((isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hθ_Ioc).mp hbest).2
      ![4, 7] ((isBestUnderapproxSeq_iff.mp (isUniqueBestUnderapproxSeq_iff.mp huniq47).1).1)
    norm_num [Fin.sum_univ_two] at hle

/-- For `θ ∈ harmonicInterval 3`, the `2`-term greedy underapproximation `![3, a₂]` (`a₂ ≥ 7`,
`θ ∈ harmonicSubinterval 3 a₂`) is a best `2`-term underapproximation iff
`θ ∉ Set.Ioc (9 / 20) (11 / 24) ∪ Set.Ioc (11 / 28) (19 / 48)`. -/
theorem best_twoTerm_a1_eq_three_greedy_iff {θ : ℝ} (hθ : θ ∈ harmonicInterval 3) :
    (∃ a₂ : ℕ, 7 ≤ a₂ ∧ θ ∈ harmonicSubinterval 3 a₂ ∧ IsBestUnderapproxSeq θ ![3, a₂]) ↔
      θ ∉ Set.Ioc (9 / 20 : ℝ) (11 / 24) ∪ Set.Ioc (11 / 28 : ℝ) (19 / 48) := by
  rw [← iUnion_harmonicSubinterval_eq_harmonicInterval (by decide : 2 ≤ 3)] at hθ
  obtain ⟨a₂, ha2, hmem⟩ := Set.mem_iUnion₂.mp hθ
  have ha2_ge : 7 ≤ a₂ := by simpa using ha2
  constructor
  · rintro ⟨b, hb, hmem_b, hbest_b⟩ hexc
    exact not_best_twoTerm_a1_eq_three_of_exc hb hmem_b hexc hbest_b
  · intro hnot
    exact ⟨a₂, ha2_ge, hmem, best_twoTerm_a1_eq_three_of_sub ha2_ge hmem hnot⟩

/-- For `θ ∈ harmonicInterval 3`, `greedySeqFin 2 θ` is a best `2`-term Egyptian
underapproximation of `θ` iff
`θ ∉ Set.Ioc (9 / 20) (11 / 24) ∪ Set.Ioc (11 / 28) (19 / 48)`. -/
theorem isBestUnderapproxSeq_greedySeqFin_two_a1_eq_three_iff {θ : ℝ}
    (hθ : θ ∈ harmonicInterval 3) :
    IsBestUnderapproxSeq θ (greedySeqFin 2 θ) ↔
      θ ∉ Set.Ioc (9 / 20 : ℝ) (11 / 24) ∪ Set.Ioc (11 / 28 : ℝ) (19 / 48) := by
  have hθ' := hθ
  rw [← iUnion_harmonicSubinterval_eq_harmonicInterval (by decide : 2 ≤ 3)] at hθ'
  obtain ⟨a₂, ha2, hmem⟩ := Set.mem_iUnion₂.mp hθ'
  have ha2_ge : 7 ≤ a₂ := by simpa using ha2
  have hgre := isGreedySeq_of_mem_harmonicSubinterval (by decide) ha2_ge hmem
  have heq : greedySeqFin 2 θ = ![3, a₂] := by ext i; rw [greedySeqFin_apply, hgre.apply i]
  rw [heq, ← best_twoTerm_a1_eq_three_greedy_iff hθ]
  constructor
  · intro hbest
    exact ⟨a₂, ha2_ge, hmem, hbest⟩
  · rintro ⟨b, hb, hmem_b, hbest_b⟩
    have hba : b = a₂ := by
      by_contra hne
      exact (Set.disjoint_left.mp
        (disjoint_harmonicSubinterval (by decide) hb (by decide) ha2_ge
          (fun h ↦ hne (Prod.mk.inj h).2)) hmem_b) hmem
    rwa [← hba]

private lemma a1_eq_three_tie_witness {a₂ : ℕ} (ha2 : a₂ ∈ ({12, 15, 24, 30, 36, 60, 105, 132} :
    Finset ℕ)) :
    ∃ x₁ x₂ : ℕ, 2 ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₁ ≠ 3 ∧
      (1 : ℝ) / x₁ + 1 / x₂ = (1 : ℝ) / 3 + 1 / a₂ := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
  rcases ha2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4, 6, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 5, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 8, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 6, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 9, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 10, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 7, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 11, by decide, by decide, by decide, by norm_num⟩

/-- For `θ ∈ harmonicInterval 3`, `greedySeqFin 2 θ` is a best `2`-term underapproximation but not
uniquely best iff `θ ∈ harmonicSubinterval 3 a₂` for some
`a₂ ∈ {12, 15, 24, 30, 36, 60, 105, 132}`. -/
theorem best_twoTerm_a1_eq_three_nonunique_iff {θ : ℝ} (hθ : θ ∈ harmonicInterval 3) :
    (IsBestUnderapproxSeq θ (greedySeqFin 2 θ) ∧
      ¬ IsUniqueBestUnderapproxSeq θ (greedySeqFin 2 θ)) ↔
      ∃ a₂ ∈ ({12, 15, 24, 30, 36, 60, 105, 132} : Finset ℕ), θ ∈ harmonicSubinterval 3 a₂ := by
  have hθ' := hθ
  rw [← iUnion_harmonicSubinterval_eq_harmonicInterval (by decide : 2 ≤ 3)] at hθ'
  obtain ⟨a₂, ha2, hmem⟩ := Set.mem_iUnion₂.mp hθ'
  have ha2_ge : 7 ≤ a₂ := by simpa using ha2
  have hgre := isGreedySeq_of_mem_harmonicSubinterval (by decide) ha2_ge hmem
  have heq : greedySeqFin 2 θ = ![3, a₂] := by ext i; rw [greedySeqFin_apply, hgre.apply i]
  rw [heq]
  constructor
  · rintro ⟨hbest, hnonuniq⟩
    have hnot_eq : ¬ ∀ x, IsBestUnderapproxSeq θ x → x = ![3, a₂] := fun hall ↦
      hnonuniq ((isUniqueBestUnderapproxSeq_iff).mpr ⟨hbest, hall⟩)
    push Not at hnot_eq
    obtain ⟨x, hx_best, hne⟩ := hnot_eq
    have hsum_a : ∑ i : Fin 2, (1 : ℝ) / ((![3, a₂] i : ℕ) : ℝ) = (1 : ℝ) / 3 + 1 / a₂ := by
      norm_num [Fin.sum_univ_two]
    have hsum_x : ∑ i : Fin 2, (1 : ℝ) / (x i : ℝ) = (1 : ℝ) / 3 + 1 / a₂ := by
      rw [← (isBestUnderapproxSeq_iff.mp hx_best).2, (isBestUnderapproxSeq_iff.mp hbest).2, hsum_a]
    rcases a1_eq_three_competing_case ha2_ge hmem (isBestUnderapproxSeq_iff.mp hx_best).1
      hsum_x.ge hne with ⟨rfl, hx45, _⟩ | ⟨rfl, hx47, _⟩ | ⟨hmem8, _⟩
    · subst hx45; norm_num [Fin.sum_univ_two] at hsum_x
    · subst hx47; norm_num [Fin.sum_univ_two] at hsum_x
    · exact ⟨a₂, hmem8, hmem⟩
  · rintro ⟨b, hb_mem, hmem_b⟩
    have hb_ge : 7 ≤ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
      rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hba : b = a₂ := by
      by_contra hne
      exact (Set.disjoint_left.mp
        (disjoint_harmonicSubinterval (by decide) hb_ge (by decide) ha2_ge
          (fun h ↦ hne (Prod.mk.inj h).2)) hmem_b) hmem
    subst hba
    have hnot_exc : θ ∉ Set.Ioc (9 / 20 : ℝ) (11 / 24) ∪ Set.Ioc (11 / 28 : ℝ) (19 / 48) := by
      rintro (h45 | h47)
      · have hne9 : b ≠ 9 := by
          intro h9; subst h9; simp at hb_mem
        exact (Set.disjoint_left.mp
          (disjoint_harmonicSubinterval (by decide) hb_ge (by decide) (by decide)
            (fun h ↦ hne9 (Prod.mk.inj h).2)) hmem_b)
          (best_twoTerm_a1_eq_three_exceptional_four_five h45).1
      · have hne17 : b ≠ 17 := by
          intro h17; subst h17; simp at hb_mem
        exact (Set.disjoint_left.mp
          (disjoint_harmonicSubinterval (by decide) hb_ge (by decide) (by decide)
            (fun h ↦ hne17 (Prod.mk.inj h).2)) hmem_b)
          (best_twoTerm_a1_eq_three_exceptional_four_seven h47).1
    have hbest := best_twoTerm_a1_eq_three_of_sub hb_ge hmem_b hnot_exc
    obtain ⟨x₁, x₂, hx1, hx12, hx1_ne, heq_sum⟩ := a1_eq_three_tie_witness hb_mem
    have hsum_x : ∑ i : Fin 2, (1 : ℝ) / ((![x₁, x₂] i : ℕ) : ℝ) =
        ∑ i : Fin 2, (1 : ℝ) / ((![3, b] i : ℕ) : ℝ) := by
      simpa [Fin.sum_univ_two] using heq_sum
    have hx_mem : ![x₁, x₂] ∈ underapproxSet 2 θ := by
      rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
      exact ⟨hx1, hx12, heq_sum ▸ (mem_harmonicSubinterval_iff.mp hmem_b).1⟩
    have hx_best : IsBestUnderapproxSeq θ ![x₁, x₂] :=
      (isBestUnderapproxSeq_iff).mpr
        ⟨hx_mem, (isBestUnderapproxSeq_iff.mp hbest).2.trans hsum_x.symm⟩
    refine ⟨hbest, fun huniq ↦ hx1_ne ?_⟩
    exact congr_fun ((isUniqueBestUnderapproxSeq_iff.mp huniq).2 ![x₁, x₂] hx_best) 0

end Papers.arxiv_2202_00191
