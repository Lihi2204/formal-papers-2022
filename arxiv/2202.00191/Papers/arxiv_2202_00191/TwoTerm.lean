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

public import Papers.arxiv_2202_00191.BestUnderapprox
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Best 2-Term Egyptian Underapproximations

Formalization of Section 6 (`Best 2-term Egyptian underapproximations`, lines 858–1155) of
Melvyn B. Nathanson, *Underapproximation by Egyptian fractions* (`arXiv:2202.00191`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_00191.harmonicInterval`
* `Papers.arxiv_2202_00191.harmonicSubinterval`
* `Papers.arxiv_2202_00191.isGreedySeq_of_mem_harmonicSubinterval`
* `Papers.arxiv_2202_00191.not_exists_isGreedySeq_fin_two_iff`
* `Papers.arxiv_2202_00191.not_isBestUnderapproxSeq_fin_two_iff`
* `Papers.arxiv_2202_00191.twoTerm_candidate_bounds`
* `Papers.arxiv_2202_00191.twoTermCandidateSet`
* `Papers.arxiv_2202_00191.twoTerm_x1_card`
* `Papers.arxiv_2202_00191.twoTerm_x2_card`
* `Papers.arxiv_2202_00191.twoTermCandidateA2`
* `Papers.arxiv_2202_00191.twoTerm_candidate_a2_properties`
* `Papers.arxiv_2202_00191.five_examples`

## Source correspondence

* Section 6 (lines 858–914): `harmonicInterval`, `harmonicSubinterval`,
  `isGreedySeq_of_mem_harmonicSubinterval`, `not_exists_isGreedySeq_fin_two_iff`,
  `not_isBestUnderapproxSeq_fin_two_iff`.
* Lemma 1 (`Egyptian:lemma:calculate-1`, lines 921–994): `twoTerm_candidate_bounds`.
* Lemma 2 (`Egyptian:lemma:calculate-2`, lines 997–1045): `twoTermCandidateSet`,
  `twoTerm_x1_card`, `twoTerm_x2_card`, `twoTermCandidateSet_nonempty`.
* Lemma 3 (`Egyptian:lemma:calculate-3`, lines 1049–1087): `twoTermCandidateA2`,
  `twoTerm_candidate_a2_properties`.
* Examples (`a₁ = 5`, lines 1097–1154): `five_examples`.

## Proof notes

For `a₁ ≥ 2` and `a₁ + 1 ≤ x₁ ≤ 2 * a₁ - 1`, `twoTerm_x2_card` counts the integers `x₂` in the
half-open interval `[2 * a₁ - 1, a₁ * x₁ / (x₁ - a₁))` as `⌈a₁ * x₁ / (x₁ - a₁)⌉ - 2 * a₁ + 1`,
and `harmonicInterval_eq_add_inv` establishes the identity
`1 / a₁ + 1 / (a₁ ^ 2 - a₁) = 1 / (a₁ - 1)` for the right endpoint of `harmonicInterval a₁`.
-/

public section

namespace Papers.arxiv_2202_00191

/-! ### Harmonic intervals and subintervals -/

private lemma nat_sub_one_pos_real {a : ℕ} (ha : 2 ≤ a) : (0 : ℝ) < (a : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  linarith

private lemma nat_lt_of_rec_step {a₁ a₂ : ℕ} (ha1 : 2 ≤ a₁) (ha2 : a₁ ^ 2 - a₁ + 1 ≤ a₂) :
    a₁ < a₂ := by
  have : 2 * a₁ ≤ a₁ ^ 2 := by nlinarith
  omega

/-- The harmonic interval `(1 / a₁, 1 / (a₁ - 1)]`. -/
noncomputable def harmonicInterval (a₁ : ℕ) : Set ℝ :=
  Set.Ioc ((1 : ℝ) / a₁) (1 / ((a₁ : ℝ) - 1))

/-- Definitional unfolding lemma for `harmonicInterval`. -/
theorem harmonicInterval_def (a₁ : ℕ) :
    harmonicInterval a₁ = Set.Ioc ((1 : ℝ) / a₁) (1 / ((a₁ : ℝ) - 1)) := by rfl

/-- Membership characterization of `harmonicInterval`. -/
@[simp, grind =] theorem mem_harmonicInterval_iff {a₁ : ℕ} {θ : ℝ} :
    θ ∈ harmonicInterval a₁ ↔ (1 : ℝ) / a₁ < θ ∧ θ ≤ 1 / ((a₁ : ℝ) - 1) := Iff.rfl

/-- Additive reciprocal representation `(1 / a₁, 1 / a₁ + 1 / (a₁^2 - a₁)]` for `a₁ ≥ 2`. -/
theorem harmonicInterval_eq_add_inv {a₁ : ℕ} (ha1 : 2 ≤ a₁) :
    harmonicInterval a₁ = Set.Ioc ((1 : ℝ) / a₁) ((1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) ^ 2 - a₁)) := by
  rw [harmonicInterval_def]
  congr 1
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have ha1_sub : (0 : ℝ) < (a₁ : ℝ) - 1 := nat_sub_one_pos_real ha1
  have hsq : (a₁ : ℝ) ^ 2 - (a₁ : ℝ) ≠ 0 := by
    rw [show (a₁ : ℝ) ^ 2 - (a₁ : ℝ) = (a₁ : ℝ) * ((a₁ : ℝ) - 1) by ring]
    exact mul_ne_zero ha1_pos.ne' ha1_sub.ne'
  field_simp
  ring

private lemma harmonicInterval_subset_Ioc {a₁ : ℕ} (ha1 : 2 ≤ a₁) :
    harmonicInterval a₁ ⊆ Set.Ioc (0 : ℝ) 1 := by
  intro θ hθ
  rw [mem_harmonicInterval_iff] at hθ
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have ha1_ge2 : (2 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha1
  exact ⟨lt_trans (one_div_pos.mpr ha1_pos) hθ.1,
    le_trans hθ.2 (div_le_one_of_le₀ (by linarith) (by linarith))⟩

/-- The harmonic intervals `harmonicInterval a₁` for `a₁ ≥ 2` are pairwise disjoint. -/
theorem pairwise_disjoint_harmonicInterval :
    Set.PairwiseDisjoint (Set.Ici (2 : ℕ)) harmonicInterval := by
  intro a₁ ha₁ b₁ hb₁ hne
  dsimp [Function.onFun]
  rw [Set.disjoint_left]
  intro θ hθa hθb
  rw [mem_harmonicInterval_iff] at hθa hθb
  have ha : greedyDenom θ = a₁ := greedyDenom_unique ha₁ hθa.1 hθa.2
  have hb : greedyDenom θ = b₁ := greedyDenom_unique hb₁ hθb.1 hθb.2
  exact hne (ha.symm.trans hb)

/-- The union of `harmonicInterval a₁` over `a₁ ≥ 2` equals `(0, 1]`. -/
theorem iUnion_harmonicInterval_eq_Ioc :
    (⋃ a₁ ∈ Set.Ici (2 : ℕ), harmonicInterval a₁) = Set.Ioc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.iUnion₂_subset fun _ ha₁ ↦ harmonicInterval_subset_Ioc ha₁
  · intro θ hθ
    refine Set.mem_iUnion₂.mpr ⟨greedyDenom θ, greedyDenom_ge_two hθ, ?_⟩
    exact mem_harmonicInterval_iff.mpr ⟨inv_greedyDenom_lt hθ, le_inv_greedyDenom_sub_one hθ⟩

/-- The harmonic subinterval `(1 / a₁ + 1 / a₂, 1 / a₁ + 1 / (a₂ - 1)]`. -/
noncomputable def harmonicSubinterval (a₁ a₂ : ℕ) : Set ℝ :=
  Set.Ioc ((1 : ℝ) / a₁ + 1 / a₂) (1 / a₁ + 1 / ((a₂ : ℝ) - 1))

/-- Definitional unfolding lemma for `harmonicSubinterval`. -/
theorem harmonicSubinterval_def (a₁ a₂ : ℕ) :
    harmonicSubinterval a₁ a₂ = Set.Ioc ((1 : ℝ) / a₁ + 1 / a₂) (1 / a₁ + 1 / ((a₂ : ℝ) - 1)) := by
  rfl

/-- Membership characterization of `harmonicSubinterval`. -/
@[simp, grind =] theorem mem_harmonicSubinterval_iff {a₁ a₂ : ℕ} {θ : ℝ} :
    θ ∈ harmonicSubinterval a₁ a₂ ↔
      (1 : ℝ) / a₁ + 1 / a₂ < θ ∧ θ ≤ 1 / a₁ + 1 / ((a₂ : ℝ) - 1) := Iff.rfl

/-- Inclusion `harmonicSubinterval a₁ a₂ ⊆ harmonicInterval a₁` for `a₁ ≥ 2` and
`a₂ ≥ a₁^2 - a₁ + 1`. -/
theorem harmonicSubinterval_subset_harmonicInterval {a₁ a₂ : ℕ} (ha1 : 2 ≤ a₁)
    (ha2 : a₁ ^ 2 - a₁ + 1 ≤ a₂) : harmonicSubinterval a₁ a₂ ⊆ harmonicInterval a₁ := by
  intro θ hθ
  rw [mem_harmonicSubinterval_iff] at hθ
  rw [harmonicInterval_eq_add_inv ha1, Set.mem_Ioc]
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have ha1_sub : (0 : ℝ) < (a₁ : ℝ) - 1 := nat_sub_one_pos_real ha1
  have ha2_ge : 3 ≤ a₂ := by have := nat_lt_of_rec_step ha1 ha2; omega
  have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by positivity
  have hlow : (1 : ℝ) / a₁ < θ := lt_trans (lt_add_of_pos_right _ (one_div_pos.mpr ha2_pos)) hθ.1
  have hle_real : (a₁ : ℝ) ^ 2 - (a₁ : ℝ) ≤ (a₂ : ℝ) - 1 := by
    have hcast : ((a₁ ^ 2 - a₁ + 1 : ℕ) : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha2
    rw [Nat.cast_add, Nat.cast_sub (by nlinarith : a₁ ≤ a₁ ^ 2), Nat.cast_pow,
      Nat.cast_one] at hcast
    linarith
  have hsq_pos : (0 : ℝ) < (a₁ : ℝ) ^ 2 - (a₁ : ℝ) := by
    rw [show (a₁ : ℝ) ^ 2 - (a₁ : ℝ) = (a₁ : ℝ) * ((a₁ : ℝ) - 1) by ring]
    exact mul_pos ha1_pos ha1_sub
  have hinv := one_div_le_one_div_of_le hsq_pos hle_real
  exact ⟨hlow, le_trans hθ.2 (by linarith)⟩

/-- Every `θ ∈ harmonicSubinterval a₁ a₂` has `![a₁, a₂]` as its `2`-term greedy sequence. -/
theorem isGreedySeq_of_mem_harmonicSubinterval {a₁ a₂ : ℕ} {θ : ℝ} (ha1 : 2 ≤ a₁)
    (ha2 : a₁ ^ 2 - a₁ + 1 ≤ a₂) (hθ : θ ∈ harmonicSubinterval a₁ a₂) :
    IsGreedySeq θ ![a₁, a₂] := by
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 :=
    harmonicInterval_subset_Ioc ha1 (harmonicSubinterval_subset_harmonicInterval ha1 ha2 hθ)
  have ha12 : a₁ ≤ a₂ := (nat_lt_of_rec_step ha1 ha2).le
  rw [mem_harmonicSubinterval_iff] at hθ
  exact (isGreedySeq_fin_two_iff hθ_Ioc ha1 ha12).mpr ⟨ha2, hθ.1, hθ.2⟩

/-- Distinct valid pairs `(a₁, a₂) ≠ (b₁, b₂)` have disjoint harmonic subintervals. -/
theorem disjoint_harmonicSubinterval {a₁ a₂ b₁ b₂ : ℕ} (ha1 : 2 ≤ a₁)
    (ha2 : a₁ ^ 2 - a₁ + 1 ≤ a₂) (hb1 : 2 ≤ b₁) (hb2 : b₁ ^ 2 - b₁ + 1 ≤ b₂)
    (hne : (a₁, a₂) ≠ (b₁, b₂)) :
    Disjoint (harmonicSubinterval a₁ a₂) (harmonicSubinterval b₁ b₂) := by
  rw [Set.disjoint_left]
  intro θ hθa hθb
  have hga := isGreedySeq_of_mem_harmonicSubinterval ha1 ha2 hθa
  have hgb := isGreedySeq_of_mem_harmonicSubinterval hb1 hb2 hθb
  have h1 : a₁ = b₁ := (hga.apply 0).trans (hgb.apply 0).symm
  have h2 : a₂ = b₂ := (hga.apply 1).trans (hgb.apply 1).symm
  exact hne (Prod.ext h1 h2)

/-- The harmonic subintervals over valid pairs `(a₁, a₂)` are pairwise disjoint. -/
theorem pairwise_disjoint_harmonicSubinterval :
    Set.PairwiseDisjoint {p : ℕ × ℕ | 2 ≤ p.1 ∧ p.1 ^ 2 - p.1 + 1 ≤ p.2}
      (fun p ↦ harmonicSubinterval p.1 p.2) :=
  fun _ hp _ hq hpq ↦ disjoint_harmonicSubinterval hp.1 hp.2 hq.1 hq.2 hpq

/-- For `a₁ ≥ 2`, the union of `harmonicSubinterval a₁ a₂` over `a₂ ≥ a₁^2 - a₁ + 1` equals
`harmonicInterval a₁`. -/
theorem iUnion_harmonicSubinterval_eq_harmonicInterval {a₁ : ℕ} (ha1 : 2 ≤ a₁) :
    (⋃ a₂ ∈ Set.Ici (a₁ ^ 2 - a₁ + 1), harmonicSubinterval a₁ a₂) = harmonicInterval a₁ := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.iUnion₂_subset fun _ ha2 ↦ harmonicSubinterval_subset_harmonicInterval ha1 ha2
  · intro θ hθ
    have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := harmonicInterval_subset_Ioc ha1 hθ
    rw [mem_harmonicInterval_iff] at hθ
    have hg0 : greedySeq θ 0 = a₁ := by
      rw [greedySeq_zero]
      exact greedyDenom_unique ha1 hθ.1 hθ.2
    have hg01 : a₁ ≤ greedySeq θ 1 := by
      rw [← hg0]
      exact (strictMono_greedySeq hθ_Ioc (by decide : 0 < 1)).le
    have hgre : IsGreedySeq θ ![a₁, greedySeq θ 1] := by
      rw [isGreedySeq_iff]
      refine ⟨hθ_Ioc, fun i ↦ ?_⟩
      fin_cases i
      · exact hg0.symm
      · rfl
    obtain ⟨ha2, hlt, hle⟩ := (isGreedySeq_fin_two_iff hθ_Ioc ha1 hg01).mp hgre
    exact Set.mem_iUnion₂.mpr ⟨greedySeq θ 1, ha2, mem_harmonicSubinterval_iff.mpr ⟨hlt, hle⟩⟩

/-- The double union of `harmonicSubinterval a₁ a₂` over `a₁ ≥ 2` and `a₂ ≥ a₁^2 - a₁ + 1` equals
`(0, 1]`. -/
theorem biUnion_harmonicSubinterval_eq_Ioc :
    (⋃ a₁ ∈ Set.Ici (2 : ℕ), ⋃ a₂ ∈ Set.Ici (a₁ ^ 2 - a₁ + 1), harmonicSubinterval a₁ a₂) =
      Set.Ioc (0 : ℝ) 1 := by
  calc
    (⋃ a₁ ∈ Set.Ici (2 : ℕ), ⋃ a₂ ∈ Set.Ici (a₁ ^ 2 - a₁ + 1), harmonicSubinterval a₁ a₂)
        = ⋃ a₁ ∈ Set.Ici (2 : ℕ), harmonicInterval a₁ := by
      refine Set.iUnion₂_congr fun a₁ ha1 ↦ ?_
      exact iUnion_harmonicSubinterval_eq_harmonicInterval ha1
    _ = Set.Ioc (0 : ℝ) 1 := iUnion_harmonicInterval_eq_Ioc

/-! ### Section 6 characterizations of greedy and best 2-term sequences -/

/-- A pair `(x₁, x₂)` with `2 ≤ x₁ ≤ x₂` is not the `2`-term greedy sequence of any `θ ∈ (0, 1]`
iff `x₂ ≤ x₁ ^ 2 - x₁`. -/
theorem not_exists_isGreedySeq_fin_two_iff {x₁ x₂ : ℕ} (hx1 : 2 ≤ x₁) (hx12 : x₁ ≤ x₂) :
    (¬ ∃ θ : ℝ, IsGreedySeq θ ![x₁, x₂]) ↔ x₂ ≤ x₁ ^ 2 - x₁ := by
  constructor
  · intro hnot
    by_contra! hgt
    have hstep : x₁ ^ 2 - x₁ + 1 ≤ x₂ := hgt
    have hx2 : 3 ≤ x₂ := by have := nat_lt_of_rec_step hx1 hstep; omega
    have hx2_sub : (0 : ℝ) < (x₂ : ℝ) - 1 := nat_sub_one_pos_real (by omega)
    let θ : ℝ := (1 : ℝ) / x₁ + 1 / ((x₂ : ℝ) - 1)
    have hmem : θ ∈ harmonicSubinterval x₁ x₂ := by
      rw [mem_harmonicSubinterval_iff]
      refine ⟨?_, le_rfl⟩
      have hlt : (1 : ℝ) / x₂ < 1 / ((x₂ : ℝ) - 1) :=
        one_div_lt_one_div_of_lt hx2_sub (by linarith)
      linarith
    exact hnot ⟨θ, isGreedySeq_of_mem_harmonicSubinterval hx1 hstep hmem⟩
  · intro hle ⟨θ, hgre⟩
    have hstep := ((isGreedySeq_fin_two_iff hgre.mem_Ioc hx1 hx12).mp hgre).1
    omega

/-- For `a₁ ≥ 2`, `a₂ ≥ a₁^2 - a₁ + 1`, and `θ ∈ harmonicSubinterval a₁ a₂`, `![a₁, a₂]` is not a
best `2`-term underapproximation of `θ` iff there exists `2 ≤ x₁ ≤ x₂` with
`1 / a₁ + 1 / a₂ < 1 / x₁ + 1 / x₂ < θ`. -/
theorem not_isBestUnderapproxSeq_fin_two_iff {a₁ a₂ : ℕ} {θ : ℝ} (ha1 : 2 ≤ a₁)
    (ha2 : a₁ ^ 2 - a₁ + 1 ≤ a₂) (hθ : θ ∈ harmonicSubinterval a₁ a₂) :
    ¬ IsBestUnderapproxSeq θ ![a₁, a₂] ↔
      ∃ x₁ x₂ : ℕ, 2 ≤ x₁ ∧ x₁ ≤ x₂ ∧
        (1 : ℝ) / a₁ + 1 / a₂ < 1 / x₁ + 1 / x₂ ∧ (1 : ℝ) / x₁ + 1 / x₂ < θ := by
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 :=
    harmonicInterval_subset_Ioc ha1 (harmonicSubinterval_subset_harmonicInterval ha1 ha2 hθ)
  have ha12 : a₁ ≤ a₂ := (nat_lt_of_rec_step ha1 ha2).le
  have hmem_sub := mem_harmonicSubinterval_iff.mp hθ
  have ha_mem : ![a₁, a₂] ∈ underapproxSet 2 θ := by
    rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
    exact ⟨ha1, ha12, hmem_sub.1⟩
  rw [isBestUnderapproxSeq_iff_forall_le (n := 2) (by decide) hθ_Ioc]
  push Not
  constructor
  · intro himp
    obtain ⟨x, hx_mem, hx_lt⟩ := himp ha_mem
    rw [mem_underapproxSet_iff] at hx_mem
    have hx_eq : x = ![x 0, x 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hx_eq, isUnderapproxSeq_fin_two_iff] at hx_mem
    rw [hx_eq, Fin.sum_univ_two, Fin.sum_univ_two] at hx_lt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx_lt
    exact ⟨x 0, x 1, hx_mem.1, hx_mem.2.1, hx_lt, hx_mem.2.2⟩
  · rintro ⟨x₁, x₂, hx1, hx12, hlt_a, hlt_θ⟩ _
    refine ⟨![x₁, x₂], ?_, ?_⟩
    · rw [mem_underapproxSet_iff, isUnderapproxSeq_fin_two_iff]
      exact ⟨hx1, hx12, hlt_θ⟩
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simpa using hlt_a

/-! ### Lemma 1: Candidate bounds for competing 2-term approximations -/

/-- Bounds on a competing pair `(x₁, x₂) ≠ (a₁, a₂)` whose reciprocal sum lies in
`[1 / a₁ + 1 / a₂, 1 / a₁ + 1 / (a₂ - 1))`. -/
theorem twoTerm_candidate_bounds {a₁ a₂ x₁ x₂ : ℕ} (ha1 : 2 ≤ a₁)
    (ha2 : a₁ * (a₁ - 1) + 1 ≤ a₂) (hx1 : 2 ≤ x₁) (hx12 : x₁ ≤ x₂)
    (hne : (x₁, x₂) ≠ (a₁, a₂))
    (hineq : (1 : ℝ) / a₁ + 1 / a₂ ≤ 1 / x₁ + 1 / x₂ ∧
      (1 : ℝ) / x₁ + 1 / x₂ < 1 / a₁ + 1 / ((a₂ : ℝ) - 1)) :
    a₁ + 1 ≤ x₁ ∧ x₁ ≤ 2 * a₁ - 1 ∧ 2 * a₁ - 1 ≤ x₂ ∧
      (x₂ : ℝ) < ((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁) ∧ x₂ ≤ a₂ - 1 := by
  obtain ⟨hlo, hhi⟩ := hineq
  have ha2_sq : a₁ ^ 2 - a₁ + 1 ≤ a₂ := by
    have : a₁ ^ 2 - a₁ = a₁ * (a₁ - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_two]
    omega
  have ha2_ge3 : 3 ≤ a₂ := by have := nat_lt_of_rec_step ha1 ha2_sq; omega
  have hx2_ge2 : 2 ≤ x₂ := le_trans hx1 hx12
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have ha1_sub : (0 : ℝ) < (a₁ : ℝ) - 1 := nat_sub_one_pos_real ha1
  have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by positivity
  have ha2_sub : (0 : ℝ) < (a₂ : ℝ) - 1 := nat_sub_one_pos_real (by omega)
  have hx1_pos : (0 : ℝ) < (x₁ : ℝ) := by positivity
  have hx2_pos : (0 : ℝ) < (x₂ : ℝ) := by positivity
  have hstep_le : (1 : ℝ) / a₁ + 1 / ((a₂ : ℝ) - 1) ≤ 1 / ((a₁ : ℝ) - 1) := by
    have hcast : ((a₁ * (a₁ - 1) + 1 : ℕ) : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a₁), Nat.cast_one] at hcast
    have hinv := one_div_le_one_div_of_le (mul_pos ha1_pos ha1_sub) (by linarith :
      (a₁ : ℝ) * ((a₁ : ℝ) - 1) ≤ (a₂ : ℝ) - 1)
    have hid : (1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) * ((a₁ : ℝ) - 1)) = 1 / ((a₁ : ℝ) - 1) := by
      field_simp; ring
    linarith
  have h2x2_lt : (2 : ℝ) / x₂ < 1 / ((a₁ : ℝ) - 1) := by
    have hinv_le : (1 : ℝ) / x₂ ≤ 1 / x₁ :=
      one_div_le_one_div_of_le hx1_pos (by exact_mod_cast hx12)
    rw [show (2 : ℝ) / x₂ = 1 / x₂ + 1 / x₂ by ring]
    linarith
  have hx2_ge : 2 * a₁ - 1 ≤ x₂ := by
    have hmul : 2 * ((a₁ : ℝ) - 1) < (x₂ : ℝ) := by
      have := (div_lt_div_iff₀ hx2_pos ha1_sub).mp h2x2_lt
      linarith
    have : 2 * a₁ - 2 < x₂ := by
      have hcast : ((2 * a₁ - 2 : ℕ) : ℝ) < (x₂ : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * a₁), Nat.cast_mul, Nat.cast_ofNat]
        linarith
      exact_mod_cast hcast
    omega
  have ha1_le_x1 : a₁ ≤ x₁ := by
    have h1x1_lt : (1 : ℝ) / x₁ < 1 / ((a₁ : ℝ) - 1) := by
      linarith [one_div_pos.mpr hx2_pos]
    have hmul := (one_div_lt_one_div hx1_pos ha1_sub).mp h1x1_lt
    have : a₁ - 1 < x₁ := by
      have hcast : ((a₁ - 1 : ℕ) : ℝ) < (x₁ : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ a₁), Nat.cast_one]; exact hmul
      exact_mod_cast hcast
    omega
  have hx1_ne_a1 : x₁ ≠ a₁ := by
    intro heq
    subst heq
    have hx2_le_a2 : (x₂ : ℝ) ≤ (a₂ : ℝ) := (one_div_le_one_div ha2_pos hx2_pos).mp (by linarith)
    have ha2_sub_lt_x2 : (a₂ : ℝ) - 1 < (x₂ : ℝ) :=
      (one_div_lt_one_div hx2_pos ha2_sub).mp (by linarith)
    have hx2_le : x₂ ≤ a₂ := by exact_mod_cast hx2_le_a2
    have ha2_lt : a₂ - 1 < x₂ := by
      have hcast : ((a₂ - 1 : ℕ) : ℝ) < (x₂ : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ a₂), Nat.cast_one]; exact ha2_sub_lt_x2
      exact_mod_cast hcast
    exact hne (Prod.ext rfl (by omega))
  have hx1_lo : a₁ + 1 ≤ x₁ := by omega
  have hx1_hi : x₁ ≤ 2 * a₁ - 1 := by
    by_contra! hgt
    have h2a1_le : (2 * a₁ : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast (by omega : 2 * a₁ ≤ x₁)
    have h1x_le : (1 : ℝ) / x₁ + 1 / x₂ ≤ 1 / a₁ := by
      have hinv1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * (a₁ : ℝ)) h2a1_le
      have hinv2 := one_div_le_one_div_of_le hx1_pos (by exact_mod_cast hx12 : (x₁ : ℝ) ≤ x₂)
      have hid : (1 : ℝ) / (2 * (a₁ : ℝ)) + 1 / (2 * (a₁ : ℝ)) = 1 / a₁ := by field_simp; ring
      linarith
    linarith [one_div_pos.mpr ha2_pos]
  have hx1_sub_pos : (0 : ℝ) < (x₁ : ℝ) - a₁ := by
    have : ((a₁ + 1 : ℕ) : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx1_lo
    push_cast at this; linarith
  have hx2_upper : (x₂ : ℝ) < ((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁) := by
    have h1_lt : (1 : ℝ) / a₁ - 1 / x₁ < 1 / x₂ := by linarith [one_div_pos.mpr ha2_pos]
    have hdiff : (1 : ℝ) / a₁ - 1 / x₁ = ((x₁ : ℝ) - a₁) / ((a₁ : ℝ) * x₁) := by
      field_simp
    rw [hdiff] at h1_lt
    have hmul := (div_lt_div_iff₀ (mul_pos ha1_pos hx1_pos) hx2_pos).mp h1_lt
    exact (lt_div_iff₀ hx1_sub_pos).mpr (by linarith)
  have hx2_le_a2_sub : x₂ ≤ a₂ - 1 := by
    have h1x1_lt_1a1 : (1 : ℝ) / x₁ < 1 / a₁ :=
      one_div_lt_one_div_of_lt ha1_pos (by exact_mod_cast (by omega : a₁ < x₁))
    have h1a2_lt_1x2 : (1 : ℝ) / a₂ < 1 / x₂ := by linarith
    have hx2_lt_a2 : (x₂ : ℝ) < (a₂ : ℝ) := (one_div_lt_one_div ha2_pos hx2_pos).mp h1a2_lt_1x2
    have : x₂ < a₂ := by exact_mod_cast hx2_lt_a2
    omega
  exact ⟨hx1_lo, hx1_hi, hx2_ge, hx2_upper, hx2_le_a2_sub⟩

/-! ### Candidate set `X(a₁)` and Lemma 2 (repaired cardinality) -/

/-- The finite candidate set of pairs `(x₁, x₂)` satisfying `a₁ + 1 ≤ x₁ ≤ 2 * a₁ - 1 ≤ x₂` and
`x₂ < a₁ * x₁ / (x₁ - a₁)`. -/
def twoTermCandidateSet (a₁ : ℕ) : Set (ℕ × ℕ) :=
  {p | a₁ + 1 ≤ p.1 ∧ p.1 ≤ 2 * a₁ - 1 ∧ 2 * a₁ - 1 ≤ p.2 ∧
    (p.2 : ℝ) < ((a₁ : ℝ) * p.1) / ((p.1 : ℝ) - a₁)}

/-- Definitional unfolding lemma for `twoTermCandidateSet`. -/
theorem twoTermCandidateSet_def (a₁ : ℕ) :
    twoTermCandidateSet a₁ =
      {p | a₁ + 1 ≤ p.1 ∧ p.1 ≤ 2 * a₁ - 1 ∧ 2 * a₁ - 1 ≤ p.2 ∧
        (p.2 : ℝ) < ((a₁ : ℝ) * p.1) / ((p.1 : ℝ) - a₁)} := by rfl

/-- Membership characterization of `twoTermCandidateSet`. -/
@[simp, grind =] theorem mem_twoTermCandidateSet_iff {a₁ : ℕ} {p : ℕ × ℕ} :
    p ∈ twoTermCandidateSet a₁ ↔
      a₁ + 1 ≤ p.1 ∧ p.1 ≤ 2 * a₁ - 1 ∧ 2 * a₁ - 1 ≤ p.2 ∧
        (p.2 : ℝ) < ((a₁ : ℝ) * p.1) / ((p.1 : ℝ) - a₁) := Iff.rfl

/-- For `a₁ ≥ 2`, there are `a₁ - 1` integers `x₁` with `a₁ + 1 ≤ x₁ ≤ 2 * a₁ - 1`. -/
theorem twoTerm_x1_card {a₁ : ℕ} (ha1 : 2 ≤ a₁) :
    (Finset.Icc (a₁ + 1) (2 * a₁ - 1)).card = a₁ - 1 := by
  rw [Nat.card_Icc]
  omega

/-- Exact count and interval characterization of `x₂` for each `x₁ ∈ [a₁ + 1, 2a₁ - 1]`. -/
theorem twoTerm_x2_card {a₁ x₁ : ℕ} (ha1 : 2 ≤ a₁) (hx1_lo : a₁ + 1 ≤ x₁)
    (hx1_hi : x₁ ≤ 2 * a₁ - 1) :
    (Finset.Ico (2 * a₁ - 1) (Nat.ceil (((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)))).card =
        Nat.ceil (((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)) - 2 * a₁ + 1 ∧
      1 ≤ Nat.ceil (((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)) - 2 * a₁ + 1 ∧
      ∀ x₂ : ℕ,
        (2 * a₁ - 1 ≤ x₂ ∧ (x₂ : ℝ) < ((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)) ↔
          x₂ ∈ Finset.Ico (2 * a₁ - 1) (Nat.ceil (((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁))) := by
  set R : ℝ := ((a₁ : ℝ) * x₁) / ((x₁ : ℝ) - a₁)
  have hx1_sub_pos : (0 : ℝ) < (x₁ : ℝ) - a₁ := by
    have : ((a₁ + 1 : ℕ) : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx1_lo
    push_cast at this; linarith
  have h2a1_sub_lt : ((2 * a₁ - 1 : ℕ) : ℝ) < R := by
    have hx1_le_nat : (a₁ - 1) * x₁ ≤ (a₁ - 1) * (2 * a₁ - 1) :=
      Nat.mul_le_mul_left _ hx1_hi
    have hlt_nat : (a₁ - 1) * (2 * a₁ - 1) < a₁ * (2 * a₁ - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hcomb : (a₁ - 1) * x₁ < a₁ * (2 * a₁ - 1) := lt_of_le_of_lt hx1_le_nat hlt_nat
    have hcast : (((2 * a₁ - 1 : ℕ) : ℝ)) * ((x₁ : ℝ) - a₁) < (a₁ : ℝ) * x₁ := by
      have hcast0 : (((a₁ - 1) * x₁ : ℕ) : ℝ) < ((a₁ * (2 * a₁ - 1) : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a₁), Nat.cast_one,
        Nat.cast_sub (by omega : 1 ≤ 2 * a₁), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast0
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * a₁), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    exact (lt_div_iff₀ hx1_sub_pos).mpr hcast
  have hlt_ceil : 2 * a₁ - 1 < Nat.ceil R := Nat.lt_ceil.mpr h2a1_sub_lt
  refine ⟨?_, by omega, fun x₂ ↦ ?_⟩
  · rw [Nat.card_Ico]; omega
  · rw [Finset.mem_Ico, Nat.lt_ceil]

/-- For `a₁ ≥ 2`, the candidate set `twoTermCandidateSet a₁` is nonempty. -/
theorem twoTermCandidateSet_nonempty {a₁ : ℕ} (ha1 : 2 ≤ a₁) :
    (twoTermCandidateSet a₁).Nonempty := by
  have hx1_lo : a₁ + 1 ≤ 2 * a₁ - 1 := by omega
  have hcard := twoTerm_x2_card ha1 hx1_lo le_rfl
  have hcard_pos : 0 <
      (Finset.Ico (2 * a₁ - 1) (Nat.ceil (((a₁ : ℝ) * (2 * a₁ - 1 : ℕ)) /
        (((2 * a₁ - 1 : ℕ) : ℝ) - a₁)))).card := by
    linarith [hcard.1, hcard.2.1]
  have hmem_ico : 2 * a₁ - 1 ∈
      Finset.Ico (2 * a₁ - 1) (Nat.ceil (((a₁ : ℝ) * (2 * a₁ - 1 : ℕ)) /
        (((2 * a₁ - 1 : ℕ) : ℝ) - a₁))) := by
    rw [Nat.card_Ico] at hcard_pos
    rw [Finset.mem_Ico]
    omega
  have hx2_spec := (hcard.2.2 (2 * a₁ - 1)).mpr hmem_ico
  exact ⟨(2 * a₁ - 1, 2 * a₁ - 1), mem_twoTermCandidateSet_iff.mpr
    ⟨hx1_lo, le_rfl, hx2_spec.1, hx2_spec.2⟩⟩

/-! ### Lemma 3: Computing `a₂` from a candidate pair `(x₁, x₂)` -/

/-- The candidate denominator `a₂ = ⌈(1 / x₁ + 1 / x₂ - 1 / a₁)⁻¹⌉`. -/
noncomputable def twoTermCandidateA2 (a₁ x₁ x₂ : ℕ) : ℕ :=
  Nat.ceil (((1 : ℝ) / x₁ + 1 / x₂ - 1 / a₁)⁻¹)

/-- Definitional unfolding lemma for `twoTermCandidateA2`. -/
theorem twoTermCandidateA2_def (a₁ x₁ x₂ : ℕ) :
    twoTermCandidateA2 a₁ x₁ x₂ = Nat.ceil (((1 : ℝ) / x₁ + 1 / x₂ - 1 / a₁)⁻¹) := by rfl

/-- Properties of `a₂ = twoTermCandidateA2 a₁ x₁ x₂` for `(x₁, x₂) ∈ twoTermCandidateSet a₁`. -/
theorem twoTerm_candidate_a2_properties {a₁ x₁ x₂ : ℕ} (ha1 : 2 ≤ a₁)
    (hp : (x₁, x₂) ∈ twoTermCandidateSet a₁) :
    let a₂ := twoTermCandidateA2 a₁ x₁ x₂
    a₁ < a₂ ∧ 2 ≤ a₂ ∧
      (1 : ℝ) / a₁ + 1 / a₂ ≤ 1 / x₁ + 1 / x₂ ∧
      (1 : ℝ) / x₁ + 1 / x₂ < 1 / a₁ + 1 / ((a₂ : ℝ) - 1) ∧
      (∀ θ : ℝ, θ ∈ Set.Ioc ((1 : ℝ) / x₁ + 1 / x₂) ((1 : ℝ) / a₁ + 1 / ((a₂ : ℝ) - 1)) →
        θ ∈ Set.Ioc 0 1 ∧ IsUnderapproxSeq θ ![a₁, a₂] ∧ IsUnderapproxSeq θ ![x₁, x₂]) ∧
      (((1 : ℝ) / a₁ + 1 / a₂ = 1 / x₁ + 1 / x₂) ↔
        (a₂ : ℝ) = ((1 : ℝ) / x₁ + 1 / x₂ - 1 / a₁)⁻¹) := by
  rw [mem_twoTermCandidateSet_iff] at hp
  obtain ⟨hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩ := hp
  have hx12 : x₁ ≤ x₂ := le_trans hx1_hi hx2_lo
  have hx1_ge2 : 2 ≤ x₁ := by omega
  have hx2_ge2 : 2 ≤ x₂ := le_trans hx1_ge2 hx12
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have hx1_pos : (0 : ℝ) < (x₁ : ℝ) := by positivity
  have hx2_pos : (0 : ℝ) < (x₂ : ℝ) := by positivity
  have hx1_sub_pos : (0 : ℝ) < (x₁ : ℝ) - a₁ := by
    have : ((a₁ + 1 : ℕ) : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx1_lo
    push_cast at this; linarith
  set d : ℝ := (1 : ℝ) / x₁ + 1 / x₂ - 1 / a₁
  have hd_pos : 0 < d := by
    have hmul : (x₂ : ℝ) * ((x₁ : ℝ) - a₁) < (a₁ : ℝ) * x₁ := (lt_div_iff₀ hx1_sub_pos).mp hx2_hi
    have hlt_inv : ((x₁ : ℝ) - a₁) / ((a₁ : ℝ) * x₁) < 1 / x₂ :=
      (div_lt_div_iff₀ (mul_pos ha1_pos hx1_pos) hx2_pos).mpr (by linarith)
    have hid : (1 : ℝ) / a₁ - 1 / x₁ = ((x₁ : ℝ) - a₁) / ((a₁ : ℝ) * x₁) := by field_simp
    dsimp [d]
    linarith
  have hd_lt_inv_a1 : d < (1 : ℝ) / a₁ := by
    have h1 : (1 : ℝ) / x₁ < 1 / a₁ :=
      one_div_lt_one_div_of_lt ha1_pos (by exact_mod_cast (by omega : a₁ < x₁))
    have h2 : (1 : ℝ) / x₂ < 1 / a₁ :=
      one_div_lt_one_div_of_lt ha1_pos (by exact_mod_cast (by omega : a₁ < x₂))
    dsimp [d]
    linarith
  have ha1_lt_inv_d : (a₁ : ℝ) < d⁻¹ := by
    rw [one_div] at hd_lt_inv_a1
    exact lt_inv_of_lt_inv₀ hd_pos hd_lt_inv_a1
  set a₂ : ℕ := twoTermCandidateA2 a₁ x₁ x₂
  have ha2_def : a₂ = Nat.ceil d⁻¹ := twoTermCandidateA2_def a₁ x₁ x₂
  have hinv_d_le : d⁻¹ ≤ (a₂ : ℝ) := by rw [ha2_def]; exact Nat.le_ceil d⁻¹
  have ha1_lt_a2 : a₁ < a₂ := by
    have : (a₁ : ℝ) < (a₂ : ℝ) := lt_of_lt_of_le ha1_lt_inv_d hinv_d_le
    exact_mod_cast this
  have ha2_ge2 : 2 ≤ a₂ := by omega
  have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by positivity
  have ha2_sub_pos : (0 : ℝ) < (a₂ : ℝ) - 1 := nat_sub_one_pos_real ha2_ge2
  have ha2_sub_lt : (a₂ : ℝ) - 1 < d⁻¹ := by
    rw [ha2_def]
    linarith [Nat.ceil_lt_add_one (inv_nonneg.mpr hd_pos.le)]
  have hinv_a2_le_d : (1 : ℝ) / a₂ ≤ d := by
    rw [one_div]
    exact inv_le_of_inv_le₀ hd_pos hinv_d_le
  have hd_lt_inv_a2_sub : d < (1 : ℝ) / ((a₂ : ℝ) - 1) := by
    rw [one_div]
    exact lt_inv_of_lt_inv₀ ha2_sub_pos ha2_sub_lt
  have hsum_lo : (1 : ℝ) / a₁ + 1 / a₂ ≤ 1 / x₁ + 1 / x₂ := by dsimp [d] at hinv_a2_le_d; linarith
  have hsum_hi : (1 : ℝ) / x₁ + 1 / x₂ < 1 / a₁ + 1 / ((a₂ : ℝ) - 1) := by
    dsimp [d] at hd_lt_inv_a2_sub; linarith
  refine ⟨ha1_lt_a2, ha2_ge2, hsum_lo, hsum_hi, fun θ hθ ↦ ?_, ?_⟩
  · have hθ_lo : (1 : ℝ) / x₁ + 1 / x₂ < θ := hθ.1
    have hθ_hi : θ ≤ 1 / a₁ + 1 / ((a₂ : ℝ) - 1) := hθ.2
    have hθ_pos : 0 < θ := lt_trans (add_pos (one_div_pos.mpr hx1_pos)
      (one_div_pos.mpr hx2_pos)) hθ_lo
    have hθ_le_one : θ ≤ 1 := by
      have ha1_ge2_r : (2 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha1
      have ha2_ge3_r : (3 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ a₂)
      have h1a1 : (1 : ℝ) / a₁ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ha1_ge2_r
      have h1a2 : (1 : ℝ) / ((a₂ : ℝ) - 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    refine ⟨⟨hθ_pos, hθ_le_one⟩, ?_, ?_⟩
    · rw [isUnderapproxSeq_fin_two_iff]
      exact ⟨ha1, ha1_lt_a2.le, lt_of_le_of_lt hsum_lo hθ_lo⟩
    · rw [isUnderapproxSeq_fin_two_iff]
      exact ⟨hx1_ge2, hx12, hθ_lo⟩
  · constructor
    · intro heq
      have hinv : (1 : ℝ) / a₂ = d := by dsimp [d]; linarith
      rw [one_div, inv_eq_iff_eq_inv] at hinv
      exact hinv
    · intro heq
      have hinv : (1 : ℝ) / a₂ = d := by rw [one_div, heq, inv_inv]
      dsimp [d] at hinv
      linarith

/-! ### Explicit examples for `a₁ = 5` -/

/-- The three `a₁ = 5` examples illustrating strict improvement `(7, 10)`, equality `(9, 11)`,
and non-greedy generated pair `(6, 9)`. -/
theorem five_examples :
    ((7, 10) ∈ twoTermCandidateSet 5 ∧
      twoTermCandidateA2 5 7 10 = 24 ∧
      5 ^ 2 - 5 + 1 ≤ 24 ∧
      Set.Ioc ((17 : ℝ) / 70) (28 / 115) ⊆ harmonicSubinterval 5 24 ∧
      (∀ θ ∈ Set.Ioc ((17 : ℝ) / 70) (28 / 115),
        IsGreedySeq θ ![5, 24] ∧ IsUnderapproxSeq θ ![7, 10] ∧
          (1 : ℝ) / 5 + 1 / 24 < (1 : ℝ) / 7 + 1 / 10 ∧
          ¬ IsBestUnderapproxSeq θ ![5, 24])) ∧
    ((9, 11) ∈ twoTermCandidateSet 5 ∧
      twoTermCandidateA2 5 9 11 = 495 ∧
      5 ^ 2 - 5 + 1 ≤ 495 ∧
      harmonicSubinterval 5 495 = Set.Ioc ((20 : ℝ) / 99) (499 / 2470) ∧
      (∀ θ ∈ Set.Ioc ((20 : ℝ) / 99) (499 / 2470),
        IsGreedySeq θ ![5, 495] ∧ IsUnderapproxSeq θ ![9, 11] ∧
          (1 : ℝ) / 5 + 1 / 495 = (1 : ℝ) / 9 + 1 / 11)) ∧
    ((6, 9) ∈ twoTermCandidateSet 5 ∧
      twoTermCandidateA2 5 6 9 = 13 ∧
      13 < 5 ^ 2 - 5 + 1 ∧
      ¬ ∃ θ : ℝ, IsGreedySeq θ ![5, 13]) := by
  have hc710 : (7, 10) ∈ twoTermCandidateSet 5 := by
    rw [mem_twoTermCandidateSet_iff]; norm_num
  have ha710 : twoTermCandidateA2 5 7 10 = 24 := by
    rw [twoTermCandidateA2_def, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hsub710 : Set.Ioc ((17 : ℝ) / 70) (28 / 115) ⊆ harmonicSubinterval 5 24 := by
    intro θ hθ
    rw [mem_harmonicSubinterval_iff]
    norm_num at hθ ⊢
    exact ⟨by linarith, by linarith⟩
  have hc911 : (9, 11) ∈ twoTermCandidateSet 5 := by
    rw [mem_twoTermCandidateSet_iff]; norm_num
  have ha911 : twoTermCandidateA2 5 9 11 = 495 := by
    rw [twoTermCandidateA2_def, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have heq911 : harmonicSubinterval 5 495 = Set.Ioc ((20 : ℝ) / 99) (499 / 2470) := by
    rw [harmonicSubinterval_def]
    congr 1 <;> norm_num
  have hc69 : (6, 9) ∈ twoTermCandidateSet 5 := by
    rw [mem_twoTermCandidateSet_iff]; norm_num
  have ha69 : twoTermCandidateA2 5 6 9 = 13 := by
    rw [twoTermCandidateA2_def, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨⟨hc710, ha710, by decide, hsub710, fun θ hθ ↦ ?_⟩,
    ⟨hc911, ha911, by decide, heq911, fun θ hθ ↦ ?_⟩,
    ⟨hc69, ha69, by decide, ?_⟩⟩
  · have hmem24 : θ ∈ harmonicSubinterval 5 24 := hsub710 hθ
    have hgre := isGreedySeq_of_mem_harmonicSubinterval (by decide) (by decide) hmem24
    have hlt_θ : (1 : ℝ) / 7 + 1 / 10 < θ := by norm_num at hθ ⊢; exact hθ.1
    have hund : IsUnderapproxSeq θ ![7, 10] :=
      (isUnderapproxSeq_fin_two_iff θ 7 10).mpr ⟨by decide, by decide, hlt_θ⟩
    have hnot : ¬ IsBestUnderapproxSeq θ ![5, 24] :=
      (not_isBestUnderapproxSeq_fin_two_iff (by decide) (by decide) hmem24).mpr
        ⟨7, 10, by decide, by decide, by norm_num, hlt_θ⟩
    exact ⟨hgre, hund, by norm_num, hnot⟩
  · have hmem495 : θ ∈ harmonicSubinterval 5 495 := by rw [heq911]; exact hθ
    have hgre := isGreedySeq_of_mem_harmonicSubinterval (by decide) (by decide) hmem495
    have hlt_θ : (1 : ℝ) / 9 + 1 / 11 < θ := by norm_num at hθ ⊢; exact hθ.1
    have hund : IsUnderapproxSeq θ ![9, 11] :=
      (isUnderapproxSeq_fin_two_iff θ 9 11).mpr ⟨by decide, by decide, hlt_θ⟩
    exact ⟨hgre, hund, by norm_num⟩
  · exact (not_exists_isGreedySeq_fin_two_iff (by decide) (by decide)).mpr (by decide)

end Papers.arxiv_2202_00191
