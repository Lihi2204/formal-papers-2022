module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Hyman, Nicolaus Tideman, "A New
   Perspective on Impartial and Unbiased Apportionment", arXiv:2201.11787 (v1),
   https://arxiv.org/abs/2201.11787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11787.Families
public import Papers.arxiv_2201_11787.SlideRule
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paradoxes for Impartial Family Apportionment

Formalizes Sections 6–7 of Ross Hyman and
Nicolaus Tideman, *A New Perspective on Impartial and Unbiased Apportionment*
(`arXiv:2201.11787v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `Papers.arxiv_2201_11787.familyQuota_boundary_jump`: Boundary-crossing jump of family quotas
  $Q_f$ and $Q_{f+1}$ when a state crosses the integer quota $f + 1$.
* `Papers.arxiv_2201_11787.webster_shift_integer`: Integer shift invariance of Webster rounding.
* `Papers.arxiv_2201_11787.websterFamilyMethod_immune_to_alabama`,
  `Papers.arxiv_2201_11787.websterFamilyMethod_no_multiple_solutions`: Immunity of Webster for
  families to the Alabama paradox and uniqueness of solutions for a fixed house size.
* `Papers.arxiv_2201_11787.huntingtonHill_two_state_counterexample`,
  `Papers.arxiv_2201_11787.huntingtonHill_not_immune_to_alabama`,
  `Papers.arxiv_2201_11787.huntingtonHill_multiple_solution_paradox`,
  `Papers.arxiv_2201_11787.huntingtonHill_four_state_alabama_counterexample`: Two-, three-, and
  four-state counterexamples showing that Huntington–Hill for families exhibits the Alabama and
  multiple-solution paradoxes.
* `Papers.arxiv_2201_11787.familyOfFamiliesWebsterMethod`,
  `Papers.arxiv_2201_11787.familyOfFamilies_webster_alabama_counterexample`: Two-level
  family-of-families Webster method and its three-state Alabama paradox counterexample.
* `Papers.arxiv_2201_11787.websterFamilyMethod_new_states_counterexample`,
  `Papers.arxiv_2201_11787.websterFamilyMethod_not_immune_to_new_states`,
  `Papers.arxiv_2201_11787.impartial_not_immune_to_new_states`: New States paradox
  counterexample for Webster for families and general impossibility of combining impartiality
  with immunity to the New States paradox.

## Source correspondence
* `main.tex`, Section 6 (, lines 155–166) and
  Section 7 (, lines 168–172).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_11787

open Finset

/-! ### Section 6: Boundary Jumps, Webster Immunity, and Huntington–Hill Paradoxes -/

/-- **Family-quota boundary jump (Section 6, line 158)**: When a state `c_star ∉ S'` has quota
$v_{c^*} / D = f + 1$ at the boundary between the $f$-family and $(f + 1)$-family, adding
`c_star` leaves $Q_f$ unchanged and increases $Q_{f+1}$ by $f + 1$. -/
theorem familyQuota_boundary_jump {ι : Type*} [DecidableEq ι] {S' : Finset ι} {v : ι → ℝ} {D : ℝ}
    {f : ℕ} {c_star : ι} (hc_not_mem : c_star ∉ S') (_hD : 0 < D)
    (hq : v c_star / D = (f + 1 : ℝ)) :
    familyQuota (insert c_star S') v D f = familyQuota S' v D f ∧
    familyQuota (insert c_star S') v D (f + 1) = familyQuota S' v D (f + 1) + (f + 1 : ℝ) := by
  have hq_star : quota (v c_star) D = ((f + 1 : ℕ) : ℝ) := by
    rw [quota_def, hq]
    push_cast
    ring
  have hfl_star : ⌊quota (v c_star) D⌋₊ = f + 1 := by
    rw [hq_star, Nat.floor_natCast]
  have hfam_f : familyOf (insert c_star S') v D f = familyOf S' v D f := by
    ext c
    simp only [mem_familyOf, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hcS, hfl⟩
      · omega
      · exact ⟨hcS, hfl⟩
    · rintro ⟨hcS, hfl⟩
      exact ⟨Or.inr hcS, hfl⟩
  have hfam_f1 :
      familyOf (insert c_star S') v D (f + 1) = insert c_star (familyOf S' v D (f + 1)) := by
    ext c
    simp only [mem_familyOf, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hcS, hfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hcS, hfl⟩
    · rintro (rfl | ⟨hcS, hfl⟩)
      · exact ⟨Or.inl rfl, hfl_star⟩
      · exact ⟨Or.inr hcS, hfl⟩
  have hc_not_fam : c_star ∉ familyOf S' v D (f + 1) := fun h ↦
    hc_not_mem (familyOf_subset S' v D (f + 1) h)
  refine ⟨?_, ?_⟩
  · rw [familyQuota_def, hfam_f, familyQuota_def]
  · rw [familyQuota_def, hfam_f1, Finset.sum_insert hc_not_fam, familyQuota_def, quota_def, hq]
    ring

private lemma floor_add_natCast {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ⌊x + (k : ℝ)⌋₊ = ⌊x⌋₊ + k := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- **Integer shift invariance of Webster rounding (Section 6, line 164)**:
For every $Q \ge 0$ and $k \in \mathbb{N}$, `slideRuleSeats websterRule (Q + k)` equals
`slideRuleSeats websterRule Q + k`. -/
theorem webster_shift_integer {Q : ℝ} (hQ : 0 ≤ Q) (k : ℕ) :
    slideRuleSeats websterRule (Q + (k : ℝ)) = slideRuleSeats websterRule Q + k := by
  rw [slideRuleSeats_webster_eq_floor (by positivity), slideRuleSeats_webster_eq_floor hQ]
  have h : Q + (k : ℝ) + 1 / 2 = (Q + 1 / 2) + (k : ℝ) := by ring
  rw [h, floor_add_natCast (by positivity)]

private lemma slideRuleSeats_webster_zero : slideRuleSeats websterRule 0 = 0 := by
  rw [slideRuleSeats_webster_eq_floor le_rfl, Nat.floor_eq_zero]
  norm_num

private lemma webster_familySeats_eq_slideRule {ι : Type*}
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (k : ℕ) :
    familySeats (slideRuleSeats websterRule) S v D k =
      slideRuleSeats websterRule (familyQuota S v D k) := by
  by_cases hne : (familyOf S v D k).Nonempty
  · exact familySeats_eq_of_nonempty _ hne
  · have hempty : familyOf S v D k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [familySeats_eq_zero_of_empty _ hempty, familyQuota_def, hempty, Finset.sum_empty,
      slideRuleSeats_webster_zero]

private lemma floor_quota_step_of_no_crit {ι : Type*} {S : Finset ι} {v : ι → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : ∀ c ∈ S, 0 < v c)
    (hnocrit : ∀ c ∈ S, ∀ k : ℕ, v c / ((k : ℝ) + 1) ∉ Set.Ioo a b)
    {c : ι} (hc : c ∈ S) :
    (⌊quota (v c) a⌋₊ = ⌊quota (v c) b⌋₊ ∧ quota (v c) a ≠ (⌊quota (v c) b⌋₊ : ℝ) + 1) ∨
    (⌊quota (v c) a⌋₊ = ⌊quota (v c) b⌋₊ + 1 ∧ quota (v c) a = (⌊quota (v c) b⌋₊ : ℝ) + 1) := by
  have hb : 0 < b := lt_trans ha hab
  have hvc : 0 < v c := hv c hc
  set f := ⌊quota (v c) b⌋₊
  have hfb_le : (f : ℝ) ≤ quota (v c) b := Nat.floor_le (quota_nonneg hvc.le hb.le)
  have hfb_lt : quota (v c) b < (f : ℝ) + 1 := Nat.lt_floor_add_one (quota (v c) b)
  have hqa_gt : quota (v c) b < quota (v c) a := by
    rw [quota_def, quota_def]
    exact div_lt_div_of_pos_left hvc ha hab
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by positivity
  have hcrit_lt_b : v c / ((f : ℝ) + 1) < b := by
    rw [div_lt_iff₀ hf1_pos]
    rw [quota_def, div_lt_iff₀ hb] at hfb_lt
    linarith
  have hqa_le_f1 : quota (v c) a ≤ (f : ℝ) + 1 := by
    by_contra hgt
    push Not at hgt
    have ha_lt_crit : a < v c / ((f : ℝ) + 1) := by
      rw [lt_div_iff₀ hf1_pos]
      rw [quota_def, lt_div_iff₀ ha] at hgt
      linarith
    exact hnocrit c hc f ⟨ha_lt_crit, hcrit_lt_b⟩
  rcases lt_or_eq_of_le hqa_le_f1 with hlt | heq
  · left
    have hfl : ⌊quota (v c) a⌋₊ = f := by
      rw [Nat.floor_eq_iff (quota_nonneg hvc.le ha.le)]
      exact ⟨le_trans hfb_le hqa_gt.le, hlt⟩
    exact ⟨hfl, ne_of_lt hlt⟩
  · right
    have heq' : quota (v c) a = ((f + 1 : ℕ) : ℝ) := by
      rw [heq]; push_cast; ring
    have hfl : ⌊quota (v c) a⌋₊ = f + 1 := by
      rw [heq', Nat.floor_natCast]
    exact ⟨hfl, heq⟩

private lemma websterFamilyMethod_step_of_no_crit {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : ∀ c ∈ S, 0 < v c)
    (hnocrit : ∀ c ∈ S, ∀ k : ℕ, v c / ((k : ℝ) + 1) ∉ Set.Ioo a b) :
    ∀ c ∈ S, websterFamilyMethod S v b c ≤ websterFamilyMethod S v a c := by
  classical
  have hb : 0 < b := lt_trans ha hab
  let B : ℕ → Finset ι := fun k ↦
    @Finset.filter ι (fun c ↦ quota (v c) a = (k : ℝ)) (Classical.decPred _) S
  have hB_mem : ∀ (k : ℕ) (c : ι), c ∈ B k ↔ c ∈ S ∧ quota (v c) a = (k : ℝ) := fun k c ↦
    @Finset.mem_filter ι _ (Classical.decPred _) S c
  have hB_zero : B 0 = ∅ := by
    ext c
    simp only [hB_mem, Nat.cast_zero, Finset.notMem_empty, iff_false, not_and]
    intro hcS hq0
    have hpos : 0 < quota (v c) a := quota_pos (hv c hcS) ha
    linarith
  have hB_sub_A : ∀ k : ℕ, B (k + 1) ⊆ familyOf S v b k := by
    intro k c hcB
    obtain ⟨hcS, hqa⟩ := (hB_mem (k + 1) c).mp hcB
    rw [mem_familyOf]
    refine ⟨hcS, ?_⟩
    rcases floor_quota_step_of_no_crit ha hab hv hnocrit hcS with ⟨hfl_eq, _⟩ | ⟨_, heq⟩
    · have hqa' : quota (v c) a = ((k + 1 : ℕ) : ℝ) := hqa
      rw [hqa', Nat.floor_natCast] at hfl_eq
      have hlt : quota (v c) b < quota (v c) a := by
        rw [quota_def, quota_def]
        exact div_lt_div_of_pos_left (hv c hcS) ha hab
      have hlt_fl : ⌊quota (v c) b⌋₊ < k + 1 := by
        rw [Nat.floor_lt (quota_nonneg (hv c hcS).le hb.le), ← hqa']
        exact hlt
      omega
    · have hqa' : quota (v c) a = ((k + 1 : ℕ) : ℝ) := hqa
      rw [hqa'] at heq
      push_cast at heq
      have hcast : (⌊quota (v c) b⌋₊ : ℝ) = (k : ℝ) := by linarith
      exact Nat.cast_injective hcast
  have hfam_a_eq : ∀ k : ℕ,
      familyOf S v a k = (familyOf S v b k \ B (k + 1)) ∪ B k := by
    intro k
    ext c
    simp only [mem_familyOf, Finset.mem_union, Finset.mem_sdiff, hB_mem]
    constructor
    · rintro ⟨hcS, hfl_a⟩
      rcases floor_quota_step_of_no_crit ha hab hv hnocrit hcS with ⟨hfl_eq, hne⟩ | ⟨hfl_succ, heq⟩
      · left
        refine ⟨⟨hcS, hfl_eq.symm.trans hfl_a⟩, ?_⟩
        rintro ⟨_, hqa⟩
        rw [hfl_eq.symm.trans hfl_a] at hne
        exact hne (by push_cast at hqa; exact hqa)
      · right
        have hk_eq : k = ⌊quota (v c) b⌋₊ + 1 := hfl_a.symm.trans hfl_succ
        refine ⟨hcS, ?_⟩
        rw [hk_eq, heq]
        push_cast
        ring
    · rintro (⟨⟨hcS, hfl_b⟩, hnotB⟩ | ⟨hcS, hqa⟩)
      · refine ⟨hcS, ?_⟩
        rcases floor_quota_step_of_no_crit ha hab hv hnocrit hcS with ⟨hfl_eq, _⟩ | ⟨_, heq⟩
        · exact hfl_eq.trans hfl_b
        · exfalso
          apply hnotB
          refine ⟨hcS, ?_⟩
          rw [heq, hfl_b]
          push_cast
          ring
      · refine ⟨hcS, ?_⟩
        rw [hqa, Nat.floor_natCast]
  have hdisj_a : ∀ k : ℕ, Disjoint (familyOf S v b k \ B (k + 1)) (B k) := by
    intro k
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨hcA, _⟩ := Finset.mem_sdiff.mp hc1
    obtain ⟨_, hqa⟩ := (hB_mem k c).mp hc2
    have hfb : (k : ℝ) ≤ quota (v c) b :=
      (quota_mem_Ico_of_mem_familyOf hb (fun x hx ↦ (hv x hx).le) hcA).1
    have hlt : quota (v c) b < quota (v c) a := by
      rw [quota_def, quota_def]
      exact div_lt_div_of_pos_left (hv c (familyOf_subset S v b k hcA)) ha hab
    linarith
  have hrank_rel : ∀ (k : ℕ) {c : ι}, c ∈ familyOf S v b k \ B (k + 1) →
      rankAboveInFamily S v b c = rankAboveInFamily S v a c + (B (k + 1)).card := by
    intro k c hcR
    obtain ⟨hcAb, hc_not_B1⟩ := Finset.mem_sdiff.mp hcR
    have hcAa : c ∈ familyOf S v a k := by
      rw [hfam_a_eq k]
      exact Finset.mem_union_left _ hcR
    have hfb : ⌊quota (v c) b⌋₊ = k := (mem_familyOf.mp hcAb).2
    have hfa : ⌊quota (v c) a⌋₊ = k := (mem_familyOf.mp hcAa).2
    rw [rankAboveInFamily_def, rankAboveInFamily_def, hfb, hfa]
    let pred : ι → Prop := fun d ↦ v c < v d ∨ (v c = v d ∧ c < d)
    have hAb_split : familyOf S v b k = (familyOf S v b k \ B (k + 1)) ∪ B (k + 1) :=
      (Finset.sdiff_union_of_subset (hB_sub_A k)).symm
    have hdisj_b : Disjoint (familyOf S v b k \ B (k + 1)) (B (k + 1)) :=
      Finset.sdiff_disjoint
    have hfilt_b :
        @Finset.filter ι pred (Classical.decPred _) (familyOf S v b k) =
          @Finset.filter ι pred (Classical.decPred _) (familyOf S v b k \ B (k + 1)) ∪
            B (k + 1) := by
      nth_rw 1 [hAb_split]
      rw [@Finset.filter_union ι pred (Classical.decPred _)]
      congr 1
      ext d
      rw [@Finset.mem_filter ι pred (Classical.decPred _), and_iff_left_iff_imp]
      intro hdB1
      left
      obtain ⟨_, hqa_d⟩ := (hB_mem (k + 1) d).mp hdB1
      have hqa_c : quota (v c) a < (k : ℝ) + 1 :=
        (quota_mem_Ico_of_mem_familyOf ha (fun x hx ↦ (hv x hx).le) hcAa).2
      rw [quota_def, div_lt_iff₀ ha] at hqa_c
      rw [quota_def, div_eq_iff ha.ne'] at hqa_d
      push_cast at hqa_d
      linarith
    have hfilt_a :
        @Finset.filter ι pred (Classical.decPred _) (familyOf S v a k) =
          @Finset.filter ι pred (Classical.decPred _) (familyOf S v b k \ B (k + 1)) := by
      rw [hfam_a_eq k, @Finset.filter_union ι pred (Classical.decPred _)]
      have hemp : @Finset.filter ι pred (Classical.decPred _) (B k) = ∅ := by
        ext d
        simp only [@Finset.mem_filter ι pred (Classical.decPred _), Finset.notMem_empty,
          iff_false, not_and]
        intro hdBk hpred
        obtain ⟨_, hqa_d⟩ := (hB_mem k d).mp hdBk
        have hqa_c : (k : ℝ) ≤ quota (v c) a :=
          (quota_mem_Ico_of_mem_familyOf ha (fun x hx ↦ (hv x hx).le) hcAa).1
        rw [quota_def, le_div_iff₀ ha] at hqa_c
        rw [quota_def, div_eq_iff ha.ne'] at hqa_d
        rcases hpred with hlt | ⟨heq, _⟩
        · linarith
        · have hcS : c ∈ S := familyOf_subset S v a k hcAa
          have hqb_c : (k : ℝ) ≤ quota (v c) b :=
            (quota_mem_Ico_of_mem_familyOf hb (fun x hx ↦ (hv x hx).le) hcAb).1
          have hq_lt : quota (v c) b < quota (v c) a := by
            rw [quota_def, quota_def]
            exact div_lt_div_of_pos_left (hv c hcS) ha hab
          have hqa_c_eq : quota (v c) a = (k : ℝ) := by
            rw [quota_def, heq, div_eq_iff ha.ne']
            exact hqa_d
          linarith
      rw [hemp, Finset.union_empty]
    have hdisj_f : Disjoint
        (@Finset.filter ι pred (Classical.decPred _) (familyOf S v b k \ B (k + 1)))
        (B (k + 1)) :=
      Finset.disjoint_of_subset_left
        (fun d hd ↦ (@Finset.mem_filter ι pred (Classical.decPred _) _ d).mp hd |>.1) hdisj_b
    rw [hfilt_b, hfilt_a, Finset.card_union_of_disjoint hdisj_f]
  have hupper_rel : ∀ k : ℕ,
      upperSeatCount (slideRuleSeats websterRule) S v b k ≤
        upperSeatCount (slideRuleSeats websterRule) S v a k + (B (k + 1)).card := by
    intro k
    set R := familyOf S v b k \ B (k + 1)
    have hAb_split : familyOf S v b k = R ∪ B (k + 1) :=
      (Finset.sdiff_union_of_subset (hB_sub_A k)).symm
    have hNb : familyCount S v b k = R.card + (B (k + 1)).card := by
      rw [familyCount_def, hAb_split, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
    have hNa : familyCount S v a k = R.card + (B k).card := by
      rw [familyCount_def, hfam_a_eq k, Finset.card_union_of_disjoint (hdisj_a k)]
    have hQb : familyQuota S v b k =
        (∑ d ∈ R, quota (v d) b) + ∑ d ∈ B (k + 1), quota (v d) b := by
      rw [familyQuota_def, hAb_split, Finset.sum_union Finset.sdiff_disjoint]
    have hQa : familyQuota S v a k =
        (∑ d ∈ R, quota (v d) a) + ∑ d ∈ B k, quota (v d) a := by
      rw [familyQuota_def, hfam_a_eq k, Finset.sum_union (hdisj_a k)]
    have hsumR : ∑ d ∈ R, quota (v d) b ≤ ∑ d ∈ R, quota (v d) a := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hdS : d ∈ S := familyOf_subset S v b k (Finset.mem_sdiff.mp hd).1
      rw [quota_def, quota_def]
      exact div_le_div_of_nonneg_left (hv d hdS).le ha hab.le
    have hsumB1 : ∑ d ∈ B (k + 1), quota (v d) b ≤ (((k + 1) * (B (k + 1)).card : ℕ) : ℝ) := by
      calc
        ∑ d ∈ B (k + 1), quota (v d) b ≤ ∑ _ ∈ B (k + 1), ((k + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hdS : d ∈ S := (hB_mem (k + 1) d).mp hd |>.1
          have hqa : quota (v d) a = ((k + 1 : ℕ) : ℝ) := (hB_mem (k + 1) d).mp hd |>.2
          have hlt : quota (v d) b < quota (v d) a := by
            rw [quota_def, quota_def]
            exact div_lt_div_of_pos_left (hv d hdS) ha hab
          linarith
        _ = (((k + 1) * (B (k + 1)).card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          push_cast
          ring
    have hsumBk : ∑ d ∈ B k, quota (v d) a = ((k * (B k).card : ℕ) : ℝ) := by
      calc
        ∑ d ∈ B k, quota (v d) a = ∑ _ ∈ B k, (k : ℝ) :=
          Finset.sum_congr rfl fun d hd ↦ (hB_mem k d).mp hd |>.2
        _ = ((k * (B k).card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          push_cast
          ring
    have hQ_ineq :
        familyQuota S v b k + ((k * (B k).card : ℕ) : ℝ) ≤
          familyQuota S v a k + (((k + 1) * (B (k + 1)).card : ℕ) : ℝ) := by
      rw [hQb, hQa, hsumBk]
      linarith [hsumR, hsumB1]
    have hS_ineq :
        familySeats (slideRuleSeats websterRule) S v b k + k * (B k).card ≤
          familySeats (slideRuleSeats websterRule) S v a k + (k + 1) * (B (k + 1)).card := by
      rw [webster_familySeats_eq_slideRule S v b k, webster_familySeats_eq_slideRule S v a k,
        ← webster_shift_integer (familyQuota_nonneg k hb.le fun x hx ↦ (hv x hx).le)
          (k * (B k).card),
        ← webster_shift_integer (familyQuota_nonneg k ha.le fun x hx ↦ (hv x hx).le)
          ((k + 1) * (B (k + 1)).card)]
      exact slideRuleSeats_mono_quota isValidRoundingRule_webster
        (add_nonneg (familyQuota_nonneg k hb.le fun x hx ↦ (hv x hx).le) (Nat.cast_nonneg _))
        hQ_ineq
    have hlo_b := (webster_familySeats_bounds hb (fun x hx ↦ (hv x hx).le) k).1
    have hlo_a := (webster_familySeats_bounds ha (fun x hx ↦ (hv x hx).le) k).1
    rw [upperSeatCount_def, upperSeatCount_def, hNb, hNa]
    rw [hNb] at hlo_b
    rw [hNa] at hlo_a
    have hmul_b : k * (R.card + (B (k + 1)).card) = k * R.card + k * (B (k + 1)).card := by ring
    have hmul_a : k * (R.card + (B k).card) = k * R.card + k * (B k).card := by ring
    have hexp : (k + 1) * (B (k + 1)).card = k * (B (k + 1)).card + (B (k + 1)).card := by ring
    rw [hmul_b] at hlo_b ⊢
    rw [hmul_a] at hlo_a ⊢
    omega
  intro c hcS
  set k := ⌊quota (v c) b⌋₊
  have hfb : ⌊quota (v c) b⌋₊ = k := rfl
  have hcAb : c ∈ familyOf S v b k := mem_familyOf.mpr ⟨hcS, rfl⟩
  by_cases hcB1 : c ∈ B (k + 1)
  · obtain ⟨_, hqa⟩ := (hB_mem (k + 1) c).mp hcB1
    have hfa : ⌊quota (v c) a⌋₊ = k + 1 := by
      have hqa' : quota (v c) a = ((k + 1 : ℕ) : ℝ) := hqa
      rw [hqa', Nat.floor_natCast]
    rw [websterFamilyMethod_def, websterFamilyMethod_def, familyMethod_def, familyMethod_def,
      hfb, hfa]
    split_ifs <;> omega
  · have hcR : c ∈ familyOf S v b k \ B (k + 1) := Finset.mem_sdiff.mpr ⟨hcAb, hcB1⟩
    have hcAa : c ∈ familyOf S v a k := by
      rw [hfam_a_eq k]
      exact Finset.mem_union_left _ hcR
    have hfa : ⌊quota (v c) a⌋₊ = k := (mem_familyOf.mp hcAa).2
    have hrk := hrank_rel k hcR
    have hup := hupper_rel k
    rw [websterFamilyMethod_def, websterFamilyMethod_def, familyMethod_def, familyMethod_def,
      hfb, hfa]
    split_ifs <;> omega

/-- **Webster for families is immune to the Alabama paradox (Section 6, line 164)**:
Decreasing the divisor $D$ (`0 < D₁ ≤ D₂`) never decreases the number of seats allotted to any
state or the total number of seats. -/
theorem websterFamilyMethod_immune_to_alabama {ι : Type*} [LinearOrder ι] :
    ImmuneToAlabamaParadox (websterFamilyMethod (ι := ι)) := by
  classical
  rw [immuneToAlabamaParadox_iff]
  intro S v D₁ D₂ hD₁ hD hv
  have hstate : ∀ c ∈ S, websterFamilyMethod S v D₂ c ≤ websterFamilyMethod S v D₁ c := by
    rcases eq_or_lt_of_le hD with rfl | hlt
    · intro c _; exact le_rfl
    · let M : ℕ := ∑ c ∈ S, (⌊v c / D₁⌋₊ + 1)
      let cand : Finset ℝ :=
        (S ×ˢ Finset.range M).image (fun p ↦ v p.1 / ((p.2 : ℝ) + 1))
      let critSet : Finset ℝ :=
        @Finset.filter ℝ (fun x ↦ D₁ < x ∧ x < D₂) (Classical.decPred _) cand
      let pts : List ℝ := critSet.sort (· ≤ ·)
      have hpts_mem : ∀ x, x ∈ pts ↔ x ∈ critSet := fun x ↦ Finset.mem_sort (· ≤ ·)
      have hcrit_mem : ∀ x, x ∈ critSet ↔ x ∈ cand ∧ D₁ < x ∧ x < D₂ := fun x ↦
        @Finset.mem_filter ℝ _ (Classical.decPred _) cand x
      have hcover : ∀ c ∈ S, ∀ k : ℕ,
          v c / ((k : ℝ) + 1) ∈ Set.Ioo D₁ D₂ → v c / ((k : ℝ) + 1) ∈ pts := by
        intro c hcS k hIoo
        rw [hpts_mem, hcrit_mem]
        refine ⟨Finset.mem_image.mpr ⟨(c, k), Finset.mem_product.mpr ⟨hcS, ?_⟩, rfl⟩, hIoo⟩
        rw [Finset.mem_range]
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hlt_quot : (k : ℝ) + 1 < v c / D₁ := by
          rw [lt_div_iff₀ hD₁]
          have h1 := hIoo.1
          rw [lt_div_iff₀ hk1_pos] at h1
          linarith
        have hk_lt : k < ⌊v c / D₁⌋₊ + 1 := by
          have hk_le : k ≤ ⌊v c / D₁⌋₊ := Nat.le_floor (by linarith)
          omega
        have hle_M : ⌊v c / D₁⌋₊ + 1 ≤ M :=
          Finset.single_le_sum (f := fun x ↦ ⌊v x / D₁⌋₊ + 1) (fun _ _ ↦ Nat.zero_le _) hcS
        omega
      have hind : ∀ (l : List ℝ) (a : ℝ),
          0 < a → a ≤ D₂ → l.Pairwise (· ≤ ·) → (∀ x ∈ l, a ≤ x ∧ x < D₂) →
          (∀ c ∈ S, ∀ k : ℕ, v c / ((k : ℝ) + 1) ∈ Set.Ioo a D₂ →
            v c / ((k : ℝ) + 1) ∈ l) →
          ∀ c ∈ S, websterFamilyMethod S v D₂ c ≤ websterFamilyMethod S v a c := by
        intro l
        induction l with
        | nil =>
          intro a ha haD₂ _ _ hcov c hcS
          rcases eq_or_lt_of_le haD₂ with rfl | ha_lt
          · exact le_rfl
          · exact websterFamilyMethod_step_of_no_crit S v ha ha_lt hv
              (fun d hdS k hIoo ↦ List.not_mem_nil (hcov d hdS k hIoo)) c hcS
        | cons x xs ih =>
          intro a ha _ hpw hbounds hcov c hcS
          obtain ⟨hax, hxD₂⟩ := hbounds x (List.mem_cons_self ..)
          have hxs_pw : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
          have hx_le_xs : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hpw).1
          have hstep1 : websterFamilyMethod S v x c ≤ websterFamilyMethod S v a c := by
            rcases eq_or_lt_of_le hax with rfl | hax_lt
            · exact le_rfl
            · refine websterFamilyMethod_step_of_no_crit S v ha hax_lt hv (fun d hdS k hIoo ↦ ?_)
                c hcS
              have hmem := hcov d hdS k ⟨hIoo.1, lt_trans hIoo.2 hxD₂⟩
              rcases List.mem_cons.mp hmem with heq | hmem_xs
              · linarith [hIoo.2]
              · linarith [hIoo.2, hx_le_xs _ hmem_xs]
          have hstep2 : websterFamilyMethod S v D₂ c ≤ websterFamilyMethod S v x c := by
            refine ih x (lt_of_lt_of_le ha hax) hxD₂.le hxs_pw
              (fun y hy ↦ ⟨hx_le_xs y hy, (hbounds y (List.mem_cons_of_mem x hy)).2⟩)
              (fun d hdS k hIoo ↦ ?_) c hcS
            have hmem := hcov d hdS k ⟨lt_of_le_of_lt hax hIoo.1, hIoo.2⟩
            rcases List.mem_cons.mp hmem with heq | hmem_xs
            · linarith [hIoo.1]
            · exact hmem_xs
          exact le_trans hstep2 hstep1
      exact hind pts D₁ hD₁ hlt.le (Finset.pairwise_sort critSet (· ≤ ·))
        (fun x hx ↦ let h := (hcrit_mem x).mp ((hpts_mem x).mp hx); ⟨h.2.1.le, h.2.2⟩)
        hcover
  exact ⟨hstate, Finset.sum_le_sum hstate⟩

/-- **No multiple solutions for Webster for families (Section 6, line 164)**:
If two positive divisors $D_1, D_2 > 0$ yield the same total number of seats for positive
populations, they yield the exact same apportionment for every state. -/
theorem websterFamilyMethod_no_multiple_solutions {ι : Type*} [LinearOrder ι]
    {S : Finset ι} {v : ι → ℝ} {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hv : ∀ c ∈ S, 0 < v c)
    (hsum : ∑ c ∈ S, websterFamilyMethod S v D₁ c = ∑ c ∈ S, websterFamilyMethod S v D₂ c) :
    ∀ c ∈ S, websterFamilyMethod S v D₁ c = websterFamilyMethod S v D₂ c := by
  rcases le_total D₁ D₂ with hle | hle
  · have hmono :=
      ((immuneToAlabamaParadox_iff _).mp
        (websterFamilyMethod_immune_to_alabama (ι := ι)) S v D₁ D₂ hD₁ hle hv).1
    exact fun c hc ↦ ((Finset.sum_eq_sum_iff_of_le hmono).mp hsum.symm c hc).symm
  · have hmono :=
      ((immuneToAlabamaParadox_iff _).mp
        (websterFamilyMethod_immune_to_alabama (ι := ι)) S v D₂ D₁ hD₂ hle hv).1
    exact fun c hc ↦ (Finset.sum_eq_sum_iff_of_le hmono).mp hsum c hc

/-! ### Section 6: Huntington–Hill Counterexamples -/

private lemma floor_quota_eq_of_Ico {x D : ℝ} {f : ℕ}
    (h1 : (f : ℝ) ≤ x / D) (h2 : x / D < (f : ℝ) + 1) :
    ⌊quota x D⌋₊ = f := by
  rw [quota_def, Nat.floor_eq_iff (le_trans (Nat.cast_nonneg f) h1)]
  exact ⟨h1, h2⟩

private lemma slideRuleSeats_hh_of_lt {q : ℝ} {f : ℕ}
    (hq1 : (f : ℝ) ≤ q) (hq2 : q < (f : ℝ) + 1)
    (hlt : q < Real.sqrt ((f : ℝ) * ((f : ℝ) + 1))) :
    slideRuleSeats huntingtonHillRule q = f := by
  rw [slideRuleSeats_eq_of_mem_Ico hq1 hq2, huntingtonHillRule_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h

private lemma slideRuleSeats_hh_of_ge {q : ℝ} {f : ℕ}
    (hq1 : (f : ℝ) ≤ q) (hq2 : q < (f : ℝ) + 1)
    (hge : Real.sqrt ((f : ℝ) * ((f : ℝ) + 1)) ≤ q) :
    slideRuleSeats huntingtonHillRule q = f + 1 := by
  rw [slideRuleSeats_eq_of_mem_Ico hq1 hq2, huntingtonHillRule_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge)

private lemma hh_pair_D2 {ι : Type*} [LinearOrder ι]
    {S : Finset ι} {v : ι → ℝ} {c₀ c₁ : ι}
    (hv0 : v c₀ = 0.999) (hv1 : v c₁ = 1.43)
    (hfam0 : familyOf S v 1 0 = {c₀}) (hfam1 : familyOf S v 1 1 = {c₁}) :
    huntingtonHillFamilyMethod S v 1 c₀ = 1 ∧ huntingtonHillFamilyMethod S v 1 c₁ = 2 := by
  refine ⟨?_, ?_⟩
  · rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam0]
    refine slideRuleSeats_hh_of_ge (f := 0) ?_ ?_ ?_
    · rw [quota_def, hv0]; norm_num
    · rw [quota_def, hv0]; norm_num
    · rw [quota_def, hv0]; norm_num
  · rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam1]
    refine slideRuleSeats_hh_of_ge (f := 1) ?_ ?_ ?_
    · rw [quota_def, hv1]; norm_num
    · rw [quota_def, hv1]; norm_num
    · rw [quota_def, hv1]
      have hsq : Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) + 1)) ≤ 1.43 / 1 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      exact hsq

private lemma hh_pair_D1 {ι : Type*} [LinearOrder ι]
    {S : Finset ι} {v : ι → ℝ} {c₀ c₁ : ι}
    (hv0 : v c₀ = 0.999) (hv1 : v c₁ = 1.43)
    (hfam1 : familyOf S v (999 / 1001) 1 = {c₀, c₁}) (hne : c₀ ≠ c₁) :
    huntingtonHillFamilyMethod S v (999 / 1001) c₀ = 1 ∧
      huntingtonHillFamilyMethod S v (999 / 1001) c₁ = 1 := by
  have hc₀_mem : c₀ ∈ familyOf S v (999 / 1001) 1 := by
    rw [hfam1]; exact Finset.mem_insert_self c₀ {c₁}
  have hc₁_mem : c₁ ∈ familyOf S v (999 / 1001) 1 := by
    rw [hfam1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c₁)
  have hf₀ : ⌊quota (v c₀) (999 / 1001)⌋₊ = 1 := (mem_familyOf.mp hc₀_mem).2
  have hf₁ : ⌊quota (v c₁) (999 / 1001)⌋₊ = 1 := (mem_familyOf.mp hc₁_mem).2
  have hQ : familyQuota S v (999 / 1001) 1 = 0.999 / (999 / 1001) + 1.43 / (999 / 1001) := by
    rw [familyQuota_def, hfam1, Finset.sum_pair hne, quota_def, quota_def, hv0, hv1]
  have hS_seats : familySeats (slideRuleSeats huntingtonHillRule) S v (999 / 1001) 1 = 2 := by
    rw [familySeats_eq_of_nonempty _ ⟨c₀, hc₀_mem⟩, hQ]
    refine slideRuleSeats_hh_of_lt (f := 2) (by norm_num) (by norm_num) ?_
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hN : familyCount S v (999 / 1001) 1 = 2 := by
    rw [familyCount_def, hfam1, Finset.card_pair hne]
  have hup : upperSeatCount (slideRuleSeats huntingtonHillRule) S v (999 / 1001) 1 = 0 := by
    rw [upperSeatCount_def, hS_seats, hN]
  refine ⟨?_, ?_⟩
  · rw [huntingtonHillFamilyMethod_def, familyMethod_def, hf₀, hup]
    simp
  · rw [huntingtonHillFamilyMethod_def, familyMethod_def, hf₁, hup]
    simp

/-- **Two-state Huntington–Hill counterexample (Section 6, line 160)**:
With populations $(0.999, 1.43)$, Huntington–Hill for families assigns $(1, 2)$ seats (total $3$) at
$D_2 = 1$, and $(1, 1)$ seats (total $2$) at $D_1 = 999 / 1001$. -/
theorem huntingtonHill_two_state_counterexample :
    let v : Fin 2 → ℝ := ![0.999, 1.43]
    let D₂ : ℝ := 1
    let D₁ : ℝ := 999 / 1001
    huntingtonHillFamilyMethod Finset.univ v D₂ 0 = 1 ∧
    huntingtonHillFamilyMethod Finset.univ v D₂ 1 = 2 ∧
    (∑ i : Fin 2, huntingtonHillFamilyMethod Finset.univ v D₂ i) = 3 ∧
    huntingtonHillFamilyMethod Finset.univ v D₁ 0 = 1 ∧
    huntingtonHillFamilyMethod Finset.univ v D₁ 1 = 1 ∧
    (∑ i : Fin 2, huntingtonHillFamilyMethod Finset.univ v D₁ i) = 2 := by
  dsimp only
  set v : Fin 2 → ℝ := ![0.999, 1.43]
  have hq0_2 : ⌊quota (v 0) 1⌋₊ = 0 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_2 : ⌊quota (v 1) 1⌋₊ = 1 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq0_1 : ⌊quota (v 0) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_1 : ⌊quota (v 1) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hfam0_D2 : familyOf Finset.univ v 1 0 = {0} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2]
  have hfam1_D2 : familyOf Finset.univ v 1 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2]
  have hfam1_D1 : familyOf Finset.univ v (999 / 1001) 1 = {0, 1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1]
  obtain ⟨h0_2, h1_2⟩ := hh_pair_D2 (by simp [v]) (by simp [v]) hfam0_D2 hfam1_D2
  obtain ⟨h0_1, h1_1⟩ := hh_pair_D1 (by simp [v]) (by simp [v]) hfam1_D1 (by decide)
  refine ⟨h0_2, h1_2, ?_, h0_1, h1_1, ?_⟩
  · simp [Fin.sum_univ_two, h0_2, h1_2]
  · simp [Fin.sum_univ_two, h0_1, h1_1]

/-- **Huntington–Hill for families is susceptible to the Alabama paradox (Section 6, line 160)**:
Adding a third state with population $999$ yields total seats increasing from $1002$ at $D_2 = 1$
to $1003$ at $D_1 = 999 / 1001$, while state $1$ drops from $2$ seats to $1$ seat. -/
theorem huntingtonHill_not_immune_to_alabama :
    ¬ ImmuneToAlabamaParadox (huntingtonHillFamilyMethod (ι := Fin 3)) := by
  intro himm
  set v : Fin 3 → ℝ := ![0.999, 1.43, 999]
  have hv_pos : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 < v i := by
    intro i _; fin_cases i <;> norm_num [v]
  have hq0_2 : ⌊quota (v 0) 1⌋₊ = 0 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_2 : ⌊quota (v 1) 1⌋₊ = 1 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_2 : ⌊quota (v 2) 1⌋₊ = 999 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq0_1 : ⌊quota (v 0) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_1 : ⌊quota (v 1) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_1 : ⌊quota (v 2) (999 / 1001)⌋₊ = 1001 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hfam0_D2 : familyOf Finset.univ v 1 0 = {0} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hfam1_D2 : familyOf Finset.univ v 1 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hfam1_D1 : familyOf Finset.univ v (999 / 1001) 1 = {0, 1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1]
  obtain ⟨_, h1_2⟩ := hh_pair_D2 (by simp [v]) (by simp [v]) hfam0_D2 hfam1_D2
  obtain ⟨_, h1_1⟩ := hh_pair_D1 (by simp [v]) (by simp [v]) hfam1_D1 (by decide)
  have hle :=
    ((immuneToAlabamaParadox_iff _).mp himm Finset.univ v (999 / 1001) 1
      (by norm_num) (by norm_num) hv_pos).1 1 (Finset.mem_univ 1)
  omega

/-- **Multiple-solution paradox for Huntington–Hill for families (Section 6, line 162)**:
For populations $(0.999, 1.43, 62.4375)$, both $D_2 = 1$ and $D_1 = 999 / 1001$ yield a total of
$65$ seats, with distinct seat allocations $(1, 2, 62)$ and $(1, 1, 63)$. -/
theorem huntingtonHill_multiple_solution_paradox :
    let v : Fin 3 → ℝ := ![0.999, 1.43, 62.4375]
    let D₂ : ℝ := 1
    let D₁ : ℝ := 999 / 1001
    (∑ i : Fin 3, huntingtonHillFamilyMethod Finset.univ v D₂ i) = 65 ∧
    (∑ i : Fin 3, huntingtonHillFamilyMethod Finset.univ v D₁ i) = 65 ∧
    huntingtonHillFamilyMethod Finset.univ v D₂ 0 = 1 ∧
    huntingtonHillFamilyMethod Finset.univ v D₂ 1 = 2 ∧
    huntingtonHillFamilyMethod Finset.univ v D₂ 2 = 62 ∧
    huntingtonHillFamilyMethod Finset.univ v D₁ 0 = 1 ∧
    huntingtonHillFamilyMethod Finset.univ v D₁ 1 = 1 ∧
    huntingtonHillFamilyMethod Finset.univ v D₁ 2 = 63 := by
  dsimp only
  set v : Fin 3 → ℝ := ![0.999, 1.43, 62.4375]
  have hq0_2 : ⌊quota (v 0) 1⌋₊ = 0 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_2 : ⌊quota (v 1) 1⌋₊ = 1 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_2 : ⌊quota (v 2) 1⌋₊ = 62 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq0_1 : ⌊quota (v 0) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_1 : ⌊quota (v 1) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_1 : ⌊quota (v 2) (999 / 1001)⌋₊ = 62 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hfam0_D2 : familyOf Finset.univ v 1 0 = {0} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hfam1_D2 : familyOf Finset.univ v 1 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hfam62_D2 : familyOf Finset.univ v 1 62 = {2} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hfam1_D1 : familyOf Finset.univ v (999 / 1001) 1 = {0, 1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1]
  have hfam62_D1 : familyOf Finset.univ v (999 / 1001) 62 = {2} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1]
  obtain ⟨h0_2, h1_2⟩ := hh_pair_D2 (by simp [v]) (by simp [v]) hfam0_D2 hfam1_D2
  obtain ⟨h0_1, h1_1⟩ := hh_pair_D1 (by simp [v]) (by simp [v]) hfam1_D1 (by decide)
  have h2_2 : huntingtonHillFamilyMethod Finset.univ v 1 2 = 62 := by
    rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam62_D2]
    refine slideRuleSeats_hh_of_lt (f := 62) (by norm_num [quota_def, v])
      (by norm_num [quota_def, v]) ?_
    rw [quota_def, Real.lt_sqrt (by norm_num [v])]
    norm_num [v]
  have h2_1 : huntingtonHillFamilyMethod Finset.univ v (999 / 1001) 2 = 63 := by
    rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam62_D1]
    refine slideRuleSeats_hh_of_ge (f := 62) (by norm_num [quota_def, v])
      (by norm_num [quota_def, v]) ?_
    rw [quota_def, Real.sqrt_le_left (by norm_num [v])]
    norm_num [v]
  refine ⟨?_, ?_, h0_2, h1_2, h2_2, h0_1, h1_1, h2_1⟩
  · simp [Fin.sum_univ_three, h0_2, h1_2, h2_2]
  · simp [Fin.sum_univ_three, h0_1, h1_1, h2_1]

/-- **Four-state Huntington–Hill Alabama counterexample (Section 6, line 162)**:
With populations $(0.999, 1.43, 62.4375, 999)$, total seats increase from $1064$ at $D_2 = 1$ to
$1066$ at $D_1 = 999 / 1001$, while state $1$ drops from $2$ seats to $1$ seat. -/
theorem huntingtonHill_four_state_alabama_counterexample :
    let v : Fin 4 → ℝ := ![0.999, 1.43, 62.4375, 999]
    let D₂ : ℝ := 1
    let D₁ : ℝ := 999 / 1001
    (∑ i : Fin 4, huntingtonHillFamilyMethod Finset.univ v D₂ i) = 1064 ∧
    (∑ i : Fin 4, huntingtonHillFamilyMethod Finset.univ v D₁ i) = 1066 ∧
    huntingtonHillFamilyMethod Finset.univ v D₂ 1 = 2 ∧
    huntingtonHillFamilyMethod Finset.univ v D₁ 1 = 1 := by
  dsimp only
  set v : Fin 4 → ℝ := ![0.999, 1.43, 62.4375, 999]
  have hq0_2 : ⌊quota (v 0) 1⌋₊ = 0 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_2 : ⌊quota (v 1) 1⌋₊ = 1 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_2 : ⌊quota (v 2) 1⌋₊ = 62 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq3_2 : ⌊quota (v 3) 1⌋₊ = 999 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq0_1 : ⌊quota (v 0) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_1 : ⌊quota (v 1) (999 / 1001)⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_1 : ⌊quota (v 2) (999 / 1001)⌋₊ = 62 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq3_1 : ⌊quota (v 3) (999 / 1001)⌋₊ = 1001 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hfam0_D2 : familyOf Finset.univ v 1 0 = {0} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2, hq3_2]
  have hfam1_D2 : familyOf Finset.univ v 1 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2, hq3_2]
  have hfam62_D2 : familyOf Finset.univ v 1 62 = {2} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2, hq3_2]
  have hfam999_D2 : familyOf Finset.univ v 1 999 = {3} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2, hq3_2]
  have hfam1_D1 : familyOf Finset.univ v (999 / 1001) 1 = {0, 1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1, hq3_1]
  have hfam62_D1 : familyOf Finset.univ v (999 / 1001) 62 = {2} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1, hq3_1]
  have hfam1001_D1 : familyOf Finset.univ v (999 / 1001) 1001 = {3} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1, hq3_1]
  obtain ⟨h0_2, h1_2⟩ := hh_pair_D2 (by simp [v]) (by simp [v]) hfam0_D2 hfam1_D2
  obtain ⟨h0_1, h1_1⟩ := hh_pair_D1 (by simp [v]) (by simp [v]) hfam1_D1 (by decide)
  have h2_2 : huntingtonHillFamilyMethod Finset.univ v 1 2 = 62 := by
    rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam62_D2]
    refine slideRuleSeats_hh_of_lt (f := 62) (by norm_num [quota_def, v])
      (by norm_num [quota_def, v]) ?_
    rw [quota_def, Real.lt_sqrt (by norm_num [v])]
    norm_num [v]
  have h3_2 : huntingtonHillFamilyMethod Finset.univ v 1 3 = 999 := by
    rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam999_D2]
    refine slideRuleSeats_hh_of_lt (f := 999) (by norm_num [quota_def, v])
      (by norm_num [quota_def, v]) ?_
    rw [quota_def, Real.lt_sqrt (by norm_num [v])]
    norm_num [v]
  have h2_1 : huntingtonHillFamilyMethod Finset.univ v (999 / 1001) 2 = 63 := by
    rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam62_D1]
    refine slideRuleSeats_hh_of_ge (f := 62) (by norm_num [quota_def, v])
      (by norm_num [quota_def, v]) ?_
    rw [quota_def, Real.sqrt_le_left (by norm_num [v])]
    norm_num [v]
  have h3_1 : huntingtonHillFamilyMethod Finset.univ v (999 / 1001) 3 = 1001 := by
    rw [huntingtonHillFamilyMethod_def,
      familyMethod_singleton_eq_slideRule huntingtonHillRule hfam1001_D1]
    refine slideRuleSeats_hh_of_lt (f := 1001) (by norm_num [quota_def, v])
      (by norm_num [quota_def, v]) ?_
    rw [quota_def, Real.lt_sqrt (by norm_num [v])]
    norm_num [v]
  refine ⟨?_, ?_, h1_2, h1_1⟩
  · simp [Fin.sum_univ_four, h0_2, h1_2, h2_2, h3_2]
  · simp [Fin.sum_univ_four, h0_1, h1_1, h2_1, h3_1]

/-! ### Section 6: Iterated Family-of-Families Counterexample -/

/-- Two-level family-of-families Webster apportionment method (Section 6, line 166):
nonempty $f$-families with the same integer part $g = \lfloor Q_f \rfloor_+$ are grouped into
super-families, each super-family's total quota is rounded with Webster's rule and distributed
monotonically among its member families by $Q_f$ (with tie-break on $f$), and each family's
allotted seats are distributed monotonically among its member states. -/
noncomputable def familyOfFamiliesWebsterMethod {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) : ℕ :=
  let f := ⌊quota (v c) D⌋₊
  let activeF := S.image (fun d ↦ ⌊quota (v d) D⌋₊)
  let famSeats := familyMethod (slideRuleSeats websterRule) activeF
    (fun k ↦ familyQuota S v D k) 1 f
  if rankAboveInFamily S v D c < famSeats - f * familyCount S v D f then
    f + 1
  else
    f

lemma familyOfFamiliesWebsterMethod_def {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) :
    familyOfFamiliesWebsterMethod S v D c =
      let f := ⌊quota (v c) D⌋₊
      let activeF := S.image (fun d ↦ ⌊quota (v d) D⌋₊)
      let famSeats := familyMethod (slideRuleSeats websterRule) activeF
        (fun k ↦ familyQuota S v D k) 1 f
      if rankAboveInFamily S v D c < famSeats - f * familyCount S v D f then
        f + 1
      else
        f := by
  rfl

private lemma slideRuleSeats_webster_of_Ico_local {Q : ℝ} {k : ℕ}
    (hQ : 0 ≤ Q) (h1 : (k : ℝ) - 1 / 2 ≤ Q) (h2 : Q < (k : ℝ) + 1 / 2) :
    slideRuleSeats websterRule Q = k := by
  rw [slideRuleSeats_webster_eq_floor hQ, Nat.floor_eq_iff (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- **Iterated family-of-families Alabama paradox counterexample (Section 6, line 166)**:
With populations $(0.99999, 1.7, 2.6)$, the two-level family-of-families Webster method assigns
$(1, 2, 3)$ seats (total $6$) at $D_2 = 1$, and $(1, 2, 2)$ seats (total $5$) at $D_1 = 0.99999$,
so state $2$ loses a seat when $D$ decreases. -/
theorem familyOfFamilies_webster_alabama_counterexample :
    let v : Fin 3 → ℝ := ![0.99999, 1.7, 2.6]
    let D₂ : ℝ := 1
    let D₁ : ℝ := 0.99999
    familyOfFamiliesWebsterMethod Finset.univ v D₂ 0 = 1 ∧
    familyOfFamiliesWebsterMethod Finset.univ v D₂ 1 = 2 ∧
    familyOfFamiliesWebsterMethod Finset.univ v D₂ 2 = 3 ∧
    (∑ i : Fin 3, familyOfFamiliesWebsterMethod Finset.univ v D₂ i) = 6 ∧
    familyOfFamiliesWebsterMethod Finset.univ v D₁ 0 = 1 ∧
    familyOfFamiliesWebsterMethod Finset.univ v D₁ 1 = 2 ∧
    familyOfFamiliesWebsterMethod Finset.univ v D₁ 2 = 2 ∧
    (∑ i : Fin 3, familyOfFamiliesWebsterMethod Finset.univ v D₁ i) = 5 := by
  dsimp only
  set v : Fin 3 → ℝ := ![0.99999, 1.7, 2.6]
  have hq0_2 : ⌊quota (v 0) 1⌋₊ = 0 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_2 : ⌊quota (v 1) 1⌋₊ = 1 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_2 : ⌊quota (v 2) 1⌋₊ = 2 := floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hfam0_2 : familyOf Finset.univ v 1 0 = {0} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hfam1_2 : familyOf Finset.univ v 1 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hfam2_2 : familyOf Finset.univ v 1 2 = {2} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_2, hq1_2, hq2_2]
  have hact_2 : (Finset.univ : Finset (Fin 3)).image (fun d ↦ ⌊quota (v d) 1⌋₊) = {0, 1, 2} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [hq0_2, hq1_2, hq2_2]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hq0_2⟩
      · exact ⟨1, hq1_2⟩
      · exact ⟨2, hq2_2⟩
  have hQ0_2 : familyQuota Finset.univ v 1 0 = 0.99999 := by
    rw [familyQuota_def, hfam0_2, Finset.sum_singleton, quota_def]; norm_num [v]
  have hQ1_2 : familyQuota Finset.univ v 1 1 = 1.7 := by
    rw [familyQuota_def, hfam1_2, Finset.sum_singleton, quota_def]; norm_num [v]
  have hQ2_2 : familyQuota Finset.univ v 1 2 = 2.6 := by
    rw [familyQuota_def, hfam2_2, Finset.sum_singleton, quota_def]; norm_num [v]
  have hflQ0_2 : ⌊quota (familyQuota Finset.univ v 1 0) 1⌋₊ = 0 :=
    floor_quota_eq_of_Ico (by norm_num [hQ0_2]) (by norm_num [hQ0_2])
  have hflQ1_2 : ⌊quota (familyQuota Finset.univ v 1 1) 1⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [hQ1_2]) (by norm_num [hQ1_2])
  have hflQ2_2 : ⌊quota (familyQuota Finset.univ v 1 2) 1⌋₊ = 2 :=
    floor_quota_eq_of_Ico (by norm_num [hQ2_2]) (by norm_num [hQ2_2])
  have hsf0_2 :
      familyOf ({0, 1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 1 k) 1 0 = {0} := by
    ext k
    simp only [mem_familyOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hfl⟩ <;> simp [hflQ0_2, hflQ1_2, hflQ2_2] at hfl ⊢
    · rintro rfl; exact ⟨Or.inl rfl, hflQ0_2⟩
  have hsf1_2 :
      familyOf ({0, 1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 1 k) 1 1 = {1} := by
    ext k
    simp only [mem_familyOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hfl⟩ <;> simp [hflQ0_2, hflQ1_2, hflQ2_2] at hfl ⊢
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hflQ1_2⟩
  have hsf2_2 :
      familyOf ({0, 1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 1 k) 1 2 = {2} := by
    ext k
    simp only [mem_familyOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hfl⟩ <;> simp [hflQ0_2, hflQ1_2, hflQ2_2] at hfl ⊢
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hflQ2_2⟩
  have hfs0_2 : familyMethod (slideRuleSeats websterRule) ({0, 1, 2} : Finset ℕ)
      (fun k ↦ familyQuota Finset.univ v 1 k) 1 0 = 1 := by
    rw [familyMethod_singleton_eq_slideRule websterRule hsf0_2, quota_def, hQ0_2]
    exact slideRuleSeats_webster_of_Ico_local (k := 1) (by norm_num) (by norm_num) (by norm_num)
  have hfs1_2 : familyMethod (slideRuleSeats websterRule) ({0, 1, 2} : Finset ℕ)
      (fun k ↦ familyQuota Finset.univ v 1 k) 1 1 = 2 := by
    rw [familyMethod_singleton_eq_slideRule websterRule hsf1_2, quota_def, hQ1_2]
    exact slideRuleSeats_webster_of_Ico_local (k := 2) (by norm_num) (by norm_num) (by norm_num)
  have hfs2_2 : familyMethod (slideRuleSeats websterRule) ({0, 1, 2} : Finset ℕ)
      (fun k ↦ familyQuota Finset.univ v 1 k) 1 2 = 3 := by
    rw [familyMethod_singleton_eq_slideRule websterRule hsf2_2, quota_def, hQ2_2]
    exact slideRuleSeats_webster_of_Ico_local (k := 3) (by norm_num) (by norm_num) (by norm_num)
  have hs0_2 : familyOfFamiliesWebsterMethod Finset.univ v 1 0 = 1 := by
    rw [familyOfFamiliesWebsterMethod_def]
    dsimp only
    rw [hq0_2, hact_2, hfs0_2]
    have hrk : rankAboveInFamily Finset.univ v 1 0 < 1 :=
      lt_of_lt_of_le (rankAboveInFamily_lt_familyCount (by rw [hfam0_2]; simp))
        (by rw [familyCount_def, hfam0_2]; simp)
    simp [hrk]
  have hs1_2 : familyOfFamiliesWebsterMethod Finset.univ v 1 1 = 2 := by
    rw [familyOfFamiliesWebsterMethod_def]
    dsimp only
    rw [hq1_2, hact_2, hfs1_2]
    have hN : familyCount Finset.univ v 1 1 = 1 := by rw [familyCount_def, hfam1_2]; simp
    have hrk : rankAboveInFamily Finset.univ v 1 1 < 1 :=
      lt_of_lt_of_le (rankAboveInFamily_lt_familyCount (by rw [hfam1_2]; simp)) (by omega)
    rw [hN]; simp [hrk]
  have hs2_2 : familyOfFamiliesWebsterMethod Finset.univ v 1 2 = 3 := by
    rw [familyOfFamiliesWebsterMethod_def]
    dsimp only
    rw [hq2_2, hact_2, hfs2_2]
    have hN : familyCount Finset.univ v 1 2 = 1 := by rw [familyCount_def, hfam2_2]; simp
    have hrk : rankAboveInFamily Finset.univ v 1 2 < 1 :=
      lt_of_lt_of_le (rankAboveInFamily_lt_familyCount (by rw [hfam2_2]; simp)) (by omega)
    rw [hN]; simp [hrk]
  have hq0_1 : ⌊quota (v 0) 0.99999⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq1_1 : ⌊quota (v 1) 0.99999⌋₊ = 1 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hq2_1 : ⌊quota (v 2) 0.99999⌋₊ = 2 :=
    floor_quota_eq_of_Ico (by norm_num [v]) (by norm_num [v])
  have hfam1_1 : familyOf Finset.univ v 0.99999 1 = {0, 1} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1]
  have hfam2_1 : familyOf Finset.univ v 0.99999 2 = {2} := by
    ext i; fin_cases i <;> simp [mem_familyOf, hq0_1, hq1_1, hq2_1]
  have hact_1 :
      (Finset.univ : Finset (Fin 3)).image (fun d ↦ ⌊quota (v d) 0.99999⌋₊) = {1, 2} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [hq0_1, hq1_1, hq2_1]
    · rintro (rfl | rfl)
      · exact ⟨0, hq0_1⟩
      · exact ⟨2, hq2_1⟩
  have hQ1_1 : familyQuota Finset.univ v 0.99999 1 = 0.99999 / 0.99999 + 1.7 / 0.99999 := by
    rw [familyQuota_def, hfam1_1, Finset.sum_pair (by decide), quota_def, quota_def]; norm_num [v]
  have hQ2_1 : familyQuota Finset.univ v 0.99999 2 = 2.6 / 0.99999 := by
    rw [familyQuota_def, hfam2_1, Finset.sum_singleton, quota_def]; norm_num [v]
  have hflQ1 : ⌊quota (familyQuota Finset.univ v 0.99999 1) 1⌋₊ = 2 := by
    rw [quota_def, hQ1_1, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hflQ2 : ⌊quota (familyQuota Finset.univ v 0.99999 2) 1⌋₊ = 2 := by
    rw [quota_def, hQ2_1, Nat.floor_eq_iff (by norm_num)]; norm_num
  have hsf2_1 :
      familyOf ({1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 2 = {1, 2} := by
    ext k
    simp only [mem_familyOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hflQ1⟩
      · exact ⟨Or.inr rfl, hflQ2⟩
  have hsfQ :
      familyQuota ({1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 2 =
        (0.99999 / 0.99999 + 1.7 / 0.99999) / 1 + (2.6 / 0.99999) / 1 := by
    rw [familyQuota_def, hsf2_1, Finset.sum_pair (by decide), quota_def, quota_def, hQ1_1, hQ2_1]
  have hsfS :
      familySeats (slideRuleSeats websterRule) ({1, 2} : Finset ℕ)
        (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 2 = 5 := by
    rw [familySeats_eq_of_nonempty _ ⟨1, by rw [hsf2_1]; simp⟩, hsfQ]
    exact slideRuleSeats_webster_of_Ico_local (k := 5) (by norm_num) (by norm_num) (by norm_num)
  have hsfN :
      familyCount ({1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 2 = 2 := by
    rw [familyCount_def, hsf2_1, Finset.card_pair (by decide)]
  have hsfUp :
      upperSeatCount (slideRuleSeats websterRule) ({1, 2} : Finset ℕ)
        (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 2 = 1 := by
    rw [upperSeatCount_def, hsfS, hsfN]
  have hrkF1 :
      rankAboveInFamily ({1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 1 =
        0 := by
    rw [rankAboveInFamily_def, hflQ1, hsf2_1]
    have hemp : @Finset.filter ℕ
        (fun d ↦ familyQuota Finset.univ v 0.99999 1 < familyQuota Finset.univ v 0.99999 d ∨
          (familyQuota Finset.univ v 0.99999 1 = familyQuota Finset.univ v 0.99999 d ∧ 1 < d))
        (Classical.decPred _) {1, 2} = ∅ := by
      ext d
      rw [@Finset.mem_filter ℕ _ (Classical.decPred _)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) (hlt | ⟨heq, hlt⟩)
      · exact lt_irrefl _ hlt
      · omega
      · rw [hQ1_1, hQ2_1] at hlt; norm_num at hlt
      · rw [hQ1_1, hQ2_1] at heq; norm_num at heq
    rw [hemp, Finset.card_empty]
  have hrkF2 :
      rankAboveInFamily ({1, 2} : Finset ℕ) (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 2 =
        1 := by
    rw [rankAboveInFamily_def, hflQ2, hsf2_1]
    have hsing : @Finset.filter ℕ
        (fun d ↦ familyQuota Finset.univ v 0.99999 2 < familyQuota Finset.univ v 0.99999 d ∨
          (familyQuota Finset.univ v 0.99999 2 = familyQuota Finset.univ v 0.99999 d ∧ 2 < d))
        (Classical.decPred _) {1, 2} = {1} := by
      ext d
      rw [@Finset.mem_filter ℕ _ (Classical.decPred _)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · rcases h with hlt | ⟨_, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · omega
      · rintro rfl
        refine ⟨Or.inl rfl, Or.inl ?_⟩
        rw [hQ1_1, hQ2_1]
        norm_num
    rw [hsing, Finset.card_singleton]
  have hfs1_1 : familyMethod (slideRuleSeats websterRule) ({1, 2} : Finset ℕ)
      (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 1 = 3 := by
    rw [familyMethod_def, hflQ1, hsfUp, hrkF1]; simp
  have hfs2_1 : familyMethod (slideRuleSeats websterRule) ({1, 2} : Finset ℕ)
      (fun k ↦ familyQuota Finset.univ v 0.99999 k) 1 2 = 2 := by
    rw [familyMethod_def, hflQ2, hsfUp, hrkF2]; simp
  have hN1_1 : familyCount Finset.univ v 0.99999 1 = 2 := by
    rw [familyCount_def, hfam1_1, Finset.card_pair (by decide)]
  have hN2_1 : familyCount Finset.univ v 0.99999 2 = 1 := by
    rw [familyCount_def, hfam2_1, Finset.card_singleton]
  have hrk0_1 : rankAboveInFamily Finset.univ v 0.99999 0 = 1 := by
    rw [rankAboveInFamily_def, hq0_1, hfam1_1]
    have hsing : @Finset.filter (Fin 3) (fun d ↦ v 0 < v d ∨ (v 0 = v d ∧ 0 < d))
        (Classical.decPred _) {0, 1} = {1} := by
      ext d
      rw [@Finset.mem_filter (Fin 3) _ (Classical.decPred _)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rcases h with hlt | ⟨_, hlt⟩ <;> [norm_num [v] at hlt; exact absurd hlt (lt_irrefl _)]
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, Or.inl ?_⟩
        norm_num [v]
    rw [hsing, Finset.card_singleton]
  have hrk1_1 : rankAboveInFamily Finset.univ v 0.99999 1 = 0 := by
    rw [rankAboveInFamily_def, hq1_1, hfam1_1]
    have hemp : @Finset.filter (Fin 3) (fun d ↦ v 1 < v d ∨ (v 1 = v d ∧ 1 < d))
        (Classical.decPred _) {0, 1} = ∅ := by
      ext d
      rw [@Finset.mem_filter (Fin 3) _ (Classical.decPred _)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) (hlt | ⟨_, hlt⟩)
      · norm_num [v] at hlt
      · revert hlt; decide
      · exact lt_irrefl _ hlt
      · exact lt_irrefl _ hlt
    rw [hemp, Finset.card_empty]
  have hs0_1 : familyOfFamiliesWebsterMethod Finset.univ v 0.99999 0 = 1 := by
    rw [familyOfFamiliesWebsterMethod_def]; dsimp only
    rw [hq0_1, hact_1, hfs1_1, hN1_1, hrk0_1]; simp
  have hs1_1 : familyOfFamiliesWebsterMethod Finset.univ v 0.99999 1 = 2 := by
    rw [familyOfFamiliesWebsterMethod_def]; dsimp only
    rw [hq1_1, hact_1, hfs1_1, hN1_1, hrk1_1]; simp
  have hs2_1 : familyOfFamiliesWebsterMethod Finset.univ v 0.99999 2 = 2 := by
    rw [familyOfFamiliesWebsterMethod_def]; dsimp only
    rw [hq2_1, hact_1, hfs2_1, hN2_1]; simp
  refine ⟨hs0_2, hs1_2, hs2_2, ?_, hs0_1, hs1_1, hs2_1, ?_⟩
  · simp [Fin.sum_univ_three, hs0_2, hs1_2, hs2_2]
  · simp [Fin.sum_univ_three, hs0_1, hs1_1, hs2_1]

/-! ### Section 7: The New States Paradox and Impartial Apportionment -/

/-- **New States paradox counterexample for Webster for families (Section 7, line 171)**:
At $D = 1$ with populations $(2.6, 5.3, 2.7)$, on $S_1 = \{0, 1\}$ the seat allocation is $(3, 5)$,
whereas adding state $2$ ($S_2 = \{0, 1, 2\}$) reduces state $0$'s allotment from $3$ to $2$
(yielding $(2, 5, 3)$). -/
theorem websterFamilyMethod_new_states_counterexample :
    let v : Fin 3 → ℝ := ![2.6, 5.3, 2.7]
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₂ : Finset (Fin 3) := {0, 1, 2}
    websterFamilyMethod S₁ v 1 0 = 3 ∧
    websterFamilyMethod S₁ v 1 1 = 5 ∧
    websterFamilyMethod S₂ v 1 0 = 2 ∧
    websterFamilyMethod S₂ v 1 1 = 5 ∧
    websterFamilyMethod S₂ v 1 2 = 3 := by
  dsimp only
  set v : Fin 3 → ℝ := ![2.6, 5.3, 2.7]
  set S₁ : Finset (Fin 3) := {0, 1}
  set S₂ : Finset (Fin 3) := {0, 1, 2}
  have hq0 : ⌊quota (v 0) 1⌋₊ = 2 := by
    rw [quota_def, Nat.floor_eq_iff (by norm_num [v])]; norm_num [v]
  have hq1 : ⌊quota (v 1) 1⌋₊ = 5 := by
    rw [quota_def, Nat.floor_eq_iff (by norm_num [v])]; norm_num [v]
  have hq2 : ⌊quota (v 2) 1⌋₊ = 2 := by
    rw [quota_def, Nat.floor_eq_iff (by norm_num [v])]; norm_num [v]
  have hS1_f2 : familyOf S₁ v 1 2 = {0} := by
    ext i; fin_cases i <;> simp [S₁, mem_familyOf, hq0, hq1, hq2]
  have hS1_f5 : familyOf S₁ v 1 5 = {1} := by
    ext i; fin_cases i <;> simp [S₁, mem_familyOf, hq0, hq1, hq2]
  have hS2_f2 : familyOf S₂ v 1 2 = {0, 2} := by
    ext i; fin_cases i <;> simp [S₂, mem_familyOf, hq0, hq1, hq2]
  have hS2_f5 : familyOf S₂ v 1 5 = {1} := by
    ext i; fin_cases i <;> simp [S₂, mem_familyOf, hq0, hq1, hq2]
  have hs1_0 : websterFamilyMethod S₁ v 1 0 = 3 := by
    rw [websterFamilyMethod_def, familyMethod_singleton_eq_slideRule websterRule hS1_f2,
      quota_def]
    exact slideRuleSeats_webster_of_Ico_local (k := 3) (by norm_num [v])
      (by norm_num [v]) (by norm_num [v])
  have hs1_1 : websterFamilyMethod S₁ v 1 1 = 5 := by
    rw [websterFamilyMethod_def, familyMethod_singleton_eq_slideRule websterRule hS1_f5,
      quota_def]
    exact slideRuleSeats_webster_of_Ico_local (k := 5) (by norm_num [v])
      (by norm_num [v]) (by norm_num [v])
  have hs2_1 : websterFamilyMethod S₂ v 1 1 = 5 := by
    rw [websterFamilyMethod_def, familyMethod_singleton_eq_slideRule websterRule hS2_f5,
      quota_def]
    exact slideRuleSeats_webster_of_Ico_local (k := 5) (by norm_num [v])
      (by norm_num [v]) (by norm_num [v])
  have hQ2_S2 : familyQuota S₂ v 1 2 = 5.3 := by
    rw [familyQuota_def, hS2_f2, Finset.sum_pair (by decide), quota_def, quota_def]
    norm_num [v]
  have hSeats2_S2 : familySeats (slideRuleSeats websterRule) S₂ v 1 2 = 5 := by
    rw [familySeats_eq_of_nonempty _ ⟨0, by rw [hS2_f2]; simp⟩, hQ2_S2]
    exact slideRuleSeats_webster_of_Ico_local (k := 5) (by norm_num) (by norm_num) (by norm_num)
  have hN2_S2 : familyCount S₂ v 1 2 = 2 := by
    rw [familyCount_def, hS2_f2, Finset.card_pair (by decide)]
  have hup2_S2 : upperSeatCount (slideRuleSeats websterRule) S₂ v 1 2 = 1 := by
    rw [upperSeatCount_def, hSeats2_S2, hN2_S2]
  have hrk0_S2 : rankAboveInFamily S₂ v 1 0 = 1 := by
    rw [rankAboveInFamily_def, hq0, hS2_f2]
    have hsing : @Finset.filter (Fin 3) (fun d ↦ v 0 < v d ∨ (v 0 = v d ∧ 0 < d))
        (Classical.decPred _) {0, 2} = {2} := by
      ext d
      rw [@Finset.mem_filter (Fin 3) _ (Classical.decPred _)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rcases h with hlt | ⟨_, hlt⟩ <;> [norm_num [v] at hlt; exact absurd hlt (lt_irrefl _)]
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, Or.inl ?_⟩
        norm_num [v]
    rw [hsing, Finset.card_singleton]
  have hrk2_S2 : rankAboveInFamily S₂ v 1 2 = 0 := by
    rw [rankAboveInFamily_def, hq2, hS2_f2]
    have hemp : @Finset.filter (Fin 3) (fun d ↦ v 2 < v d ∨ (v 2 = v d ∧ 2 < d))
        (Classical.decPred _) {0, 2} = ∅ := by
      ext d
      rw [@Finset.mem_filter (Fin 3) _ (Classical.decPred _)]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) (hlt | ⟨_, hlt⟩)
      · norm_num [v] at hlt
      · revert hlt; decide
      · exact lt_irrefl _ hlt
      · exact lt_irrefl _ hlt
    rw [hemp, Finset.card_empty]
  have hs2_0 : websterFamilyMethod S₂ v 1 0 = 2 := by
    rw [websterFamilyMethod_def, familyMethod_def, hq0, hup2_S2, hrk0_S2]; simp
  have hs2_2 : websterFamilyMethod S₂ v 1 2 = 3 := by
    rw [websterFamilyMethod_def, familyMethod_def, hq2, hup2_S2, hrk2_S2]; simp
  exact ⟨hs1_0, hs1_1, hs2_0, hs2_1, hs2_2⟩

/-- **Webster for families is susceptible to the New States paradox (Section 7, line 171)**. -/
theorem websterFamilyMethod_not_immune_to_new_states :
    ¬ ImmuneToNewStatesParadox (websterFamilyMethod (ι := Fin 3)) := by
  intro hns
  have hex := websterFamilyMethod_new_states_counterexample
  dsimp only at hex
  obtain ⟨hs1_0, _, hs2_0, _, _⟩ := hex
  have heq := (immuneToNewStatesParadox_iff _).mp hns {0, 1} {0, 1, 2}
    ![2.6, 5.3, 2.7] ![2.6, 5.3, 2.7] 1 0
    zero_lt_one (by simp) (by simp) (fun _ _ _ ↦ rfl)
  omega

/-- **General impossibility of impartial apportionment immune to the New States paradox
(Section 7, line 171)**: On any domain with at least three states, no apportionment method
satisfying the quota rule can be both impartial across families and immune to the New States
paradox. -/
theorem impartial_not_immune_to_new_states {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι)
    (seats : Finset ι → (ι → ℝ) → ℝ → ι → ℕ)
    (hquota : ∀ S v D c, 0 < D → c ∈ S → 0 ≤ v c →
      seats S v D c = ⌊quota (v c) D⌋₊ ∨ seats S v D c = ⌊quota (v c) D⌋₊ + 1)
    (himp : IsImpartialFamilyMethod seats)
    (hns : ImmuneToNewStatesParadox seats) : False := by
  classical
  have himp' := (isImpartialFamilyMethod_def seats).mp himp
  have hns' := (immuneToNewStatesParadox_iff seats).mp hns
  have hpos1 : (Finset.univ : Finset ι).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨c₀, _⟩ := hpos1
  let s₁ := (Finset.univ : Finset ι).erase c₀
  have hpos2 : s₁.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]; omega)
  obtain ⟨c₁, hc₁_s₁⟩ := hpos2
  have hc₁₀ : c₁ ≠ c₀ := (Finset.mem_erase.mp hc₁_s₁).1
  let s₂ := s₁.erase c₁
  have hpos3 : s₂.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hc₁_s₁, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ]
    omega)
  obtain ⟨c₂, hc₂_s₂⟩ := hpos3
  have hc₂₁ : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_s₂).1
  have hc₂₀ : c₂ ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂_s₂).2).1
  let v₁ : ι → ℝ := fun c ↦ if c = c₀ then 0.25 else if c = c₁ then 0.25 else 0.5
  let v₂ : ι → ℝ := fun c ↦ if c = c₁ then 0.5 else if c = c₂ then 0.5 else 1
  let v₃ : ι → ℝ := fun _ ↦ 1
  have hv₁_pos : ∀ c ∈ ({c₀, c₁, c₂} : Finset ι), 0 < v₁ c := by
    intro c _; dsimp [v₁]; split_ifs <;> norm_num
  have hv₂_pos : ∀ c ∈ ({c₁, c₂} : Finset ι), 0 < v₂ c := by
    intro c _; dsimp [v₂]; split_ifs <;> norm_num
  have hv₃_pos : ∀ c ∈ ({c₁} : Finset ι), 0 < v₃ c := by
    intro c _; dsimp [v₃]; norm_num
  have hfl_v₁_0 : ⌊quota (v₁ c₀) 1⌋₊ = 0 := by
    rw [quota_def, Nat.floor_eq_iff (by dsimp [v₁]; split_ifs <;> norm_num)]
    dsimp [v₁]; simp; norm_num
  have hfl_v₁_1 : ⌊quota (v₁ c₁) 1⌋₊ = 0 := by
    rw [quota_def, Nat.floor_eq_iff (by dsimp [v₁]; split_ifs <;> norm_num)]
    dsimp [v₁]; simp [hc₁₀]; norm_num
  have hfl_v₁_2 : ⌊quota (v₁ c₂) 1⌋₊ = 0 := by
    rw [quota_def, Nat.floor_eq_iff (by dsimp [v₁]; split_ifs <;> norm_num)]
    dsimp [v₁]; simp [hc₂₀, hc₂₁]; norm_num
  have hfl_v₂_1 : ⌊quota (v₂ c₁) 1⌋₊ = 0 := by
    rw [quota_def, Nat.floor_eq_iff (by dsimp [v₂]; split_ifs <;> norm_num)]
    dsimp [v₂]; simp; norm_num
  have hfl_v₂_2 : ⌊quota (v₂ c₂) 1⌋₊ = 0 := by
    rw [quota_def, Nat.floor_eq_iff (by dsimp [v₂]; split_ifs <;> norm_num)]
    dsimp [v₂]; simp [hc₂₁]; norm_num
  have hfl_v₃_1 : ⌊quota (v₃ c₁) 1⌋₊ = 1 := by
    rw [quota_def, Nat.floor_eq_iff (by dsimp [v₃]; norm_num)]
    dsimp [v₃]; norm_num
  have hfam_T0 : familyOf ({c₀} : Finset ι) v₁ 1 0 = {c₀} := by
    ext c; simp only [mem_familyOf, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfl_v₁_0⟩⟩
  have hfam_T1 : familyOf ({c₁} : Finset ι) v₁ 1 0 = {c₁} := by
    ext c; simp only [mem_familyOf, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfl_v₁_1⟩⟩
  have hfam_T2 : familyOf ({c₂} : Finset ι) v₁ 1 0 = {c₂} := by
    ext c; simp only [mem_familyOf, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfl_v₁_2⟩⟩
  have hfam_T01 : familyOf ({c₀, c₁} : Finset ι) v₁ 1 0 = {c₀, c₁} := by
    ext c; simp only [mem_familyOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hfl_v₁_0⟩
      · exact ⟨Or.inr rfl, hfl_v₁_1⟩
  have hfam_T1' : familyOf ({c₁} : Finset ι) v₂ 1 0 = {c₁} := by
    ext c; simp only [mem_familyOf, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfl_v₂_1⟩⟩
  have hfam_T2' : familyOf ({c₂} : Finset ι) v₂ 1 0 = {c₂} := by
    ext c; simp only [mem_familyOf, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfl_v₂_2⟩⟩
  have hfam_T12' : familyOf ({c₁, c₂} : Finset ι) v₂ 1 0 = {c₁, c₂} := by
    ext c; simp only [mem_familyOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hfl_v₂_1⟩
      · exact ⟨Or.inr rfl, hfl_v₂_2⟩
  have hfam_T1'' : familyOf ({c₁} : Finset ι) v₃ 1 1 = {c₁} := by
    ext c; simp only [mem_familyOf, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hfl_v₃_1⟩⟩
  have h_s0_eq_s1 : seats {c₀} v₁ 1 c₀ = seats {c₁} v₁ 1 c₁ := by
    have h := himp' {c₀} {c₁} v₁ v₁ 1 0 0 zero_lt_one
      (fun c hc ↦ hv₁_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (fun c hc ↦ hv₁_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (by
        rw [hfam_T0, hfam_T1, Finset.sum_singleton, Finset.sum_singleton]
        dsimp [v₁]; simp [hc₁₀])
    rw [hfam_T0, hfam_T1, Finset.sum_singleton, Finset.sum_singleton] at h
    exact h
  have h_ns0 : seats {c₀, c₁} v₁ 1 c₀ = seats {c₀} v₁ 1 c₀ :=
    hns' {c₀, c₁} {c₀} v₁ v₁ 1 c₀ zero_lt_one (by simp) (by simp) (fun _ _ _ ↦ rfl)
  have h_ns1 : seats {c₀, c₁} v₁ 1 c₁ = seats {c₁} v₁ 1 c₁ :=
    hns' {c₀, c₁} {c₁} v₁ v₁ 1 c₁ zero_lt_one (by simp) (by simp) (fun _ _ _ ↦ rfl)
  have h_T01_eq_T2 :
      seats {c₀, c₁} v₁ 1 c₀ + seats {c₀, c₁} v₁ 1 c₁ = seats {c₂} v₁ 1 c₂ := by
    have h := himp' {c₀, c₁} {c₂} v₁ v₁ 1 0 0 zero_lt_one
      (fun c hc ↦ hv₁_pos c (by simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢; tauto))
      (fun c hc ↦ hv₁_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (by
        rw [hfam_T01, hfam_T2, Finset.sum_pair hc₁₀.symm, Finset.sum_singleton]
        dsimp [v₁]; simp [hc₁₀, hc₂₀, hc₂₁]; norm_num)
    rw [hfam_T01, hfam_T2, Finset.sum_pair hc₁₀.symm, Finset.sum_singleton] at h
    exact h
  have h_q_T2 := hquota {c₂} v₁ 1 c₂ zero_lt_one (by simp) (by dsimp [v₁]; split_ifs <;> norm_num)
  rw [hfl_v₁_2] at h_q_T2
  have h_T2_zero : seats {c₂} v₁ 1 c₂ = 0 := by omega
  have h_s1'_eq_T2 : seats {c₁} v₂ 1 c₁ = seats {c₂} v₁ 1 c₂ := by
    have h := himp' {c₁} {c₂} v₂ v₁ 1 0 0 zero_lt_one
      (fun c hc ↦ hv₂_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (fun c hc ↦ hv₁_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (by
        rw [hfam_T1', hfam_T2, Finset.sum_singleton, Finset.sum_singleton]
        dsimp [v₁, v₂]; simp [hc₂₀, hc₂₁])
    rw [hfam_T1', hfam_T2, Finset.sum_singleton, Finset.sum_singleton] at h
    exact h
  have h_s2'_eq_T2 : seats {c₂} v₂ 1 c₂ = seats {c₂} v₁ 1 c₂ := by
    have h := himp' {c₂} {c₂} v₂ v₁ 1 0 0 zero_lt_one
      (fun c hc ↦ hv₂_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (fun c hc ↦ hv₁_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (by
        rw [hfam_T2', hfam_T2, Finset.sum_singleton, Finset.sum_singleton]
        dsimp [v₁, v₂]; simp [hc₂₀, hc₂₁])
    rw [hfam_T2', hfam_T2, Finset.sum_singleton, Finset.sum_singleton] at h
    exact h
  have h_ns1' : seats {c₁, c₂} v₂ 1 c₁ = seats {c₁} v₂ 1 c₁ :=
    hns' {c₁, c₂} {c₁} v₂ v₂ 1 c₁ zero_lt_one (by simp) (by simp) (fun _ _ _ ↦ rfl)
  have h_ns2' : seats {c₁, c₂} v₂ 1 c₂ = seats {c₂} v₂ 1 c₂ :=
    hns' {c₁, c₂} {c₂} v₂ v₂ 1 c₂ zero_lt_one (by simp) (by simp) (fun _ _ _ ↦ rfl)
  have h_T12'_eq_T1'' :
      seats {c₁, c₂} v₂ 1 c₁ + seats {c₁, c₂} v₂ 1 c₂ = seats {c₁} v₃ 1 c₁ := by
    have h := himp' {c₁, c₂} {c₁} v₂ v₃ 1 0 1 zero_lt_one
      (fun c hc ↦ hv₂_pos c (by simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢; tauto))
      (fun c hc ↦ hv₃_pos c (by simp only [Finset.mem_singleton] at hc; subst hc; simp))
      (by
        rw [hfam_T12', hfam_T1'', Finset.sum_pair hc₂₁.symm, Finset.sum_singleton]
        dsimp [v₂, v₃]; simp [hc₂₁]; norm_num)
    rw [hfam_T12', hfam_T1'', Finset.sum_pair hc₂₁.symm, Finset.sum_singleton] at h
    exact h
  have h_q_T1'' := hquota {c₁} v₃ 1 c₁ zero_lt_one (by simp) (by dsimp [v₃]; norm_num)
  rw [hfl_v₃_1] at h_q_T1''
  omega

end Papers.arxiv_2201_11787
