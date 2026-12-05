module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. I. García-García, M. A. Moreno-Frías, J. C. Rosales, A. Vigneron-Tenorio, "The complexity of
a numerical semigroup", arXiv:2202.00920, https://arxiv.org/abs/2202.00920. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2202_00920.MultiplicityComplexityEnumeration

/-!
# Multiplicity-3 Tree Levels and Algorithm 35 Trace (Examples 31, 33, and 36)

This module formalizes Examples 31, 33, and 36 from Section 4 of J. I. García-García,
M. A. Moreno-Frías, J. C. Rosales, and A. Vigneron-Tenorio,
      *The complexity of a numerical semigroup*
(`main.tex`, arXiv:2202.00920, lines 616–694), computing the
complexity levels `c = 1, 2, 3, 4` of the multiplicity-3 tree `G(3)`.

## Main declarations

- `inGenFuel`, `inGenList` (computable bounded membership test for finitely generated submonoids
  of `ℕ`).
- `example31_treeLevel_zero`, `example31_treeLevel_one`, `example31_treeLevel_two`,
  `example31_treeLevel_three` (Example 31).
- `example33_level_two` (Example 33).
- `example36_algorithm_trace` (Example 36).

## Source correspondence

Source file: `main.tex` (arXiv:2202.00920, lines 616–694).

- : `example31_treeLevel_zero`, `example31_treeLevel_one`,
  `example31_treeLevel_two`, `example31_treeLevel_three`.
- : `example33_level_two`.
- : `example36_algorithm_trace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_00920

open AddSubmonoid Digraph

section ExamplesThirtyOneThirtyThreeThirtySix

/-- Structural-recursion bounded membership test for `AddSubmonoid.closure
    ({g | g ∈ G} : Set ℕ)`. -/
def inGenFuel (G : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | fuel + 1, n + 1 =>
    G.any fun g ↦ decide (1 ≤ g) && decide (g ≤ n + 1) && inGenFuel G fuel (n + 1 - g)

/-- Definitional unfolding of `inGenFuel`. -/
theorem inGenFuel_def (G : List ℕ) :
    (∀ n, inGenFuel G 0 n = false) ∧
      (∀ fuel, inGenFuel G (fuel + 1) 0 = true) ∧
      (∀ fuel n, inGenFuel G (fuel + 1) (n + 1) =
        G.any fun g ↦ decide (1 ≤ g) && decide (g ≤ n + 1) && inGenFuel G fuel (n + 1 - g)) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Computable membership test for `AddSubmonoid.closure ({g | g ∈ G} : Set ℕ)` on a generator list
`G : List ℕ`. -/
def inGenList (G : List ℕ) (n : ℕ) : Bool :=
  inGenFuel G (n + 1) n

/-- Definitional unfolding of `inGenList`. -/
theorem inGenList_def (G : List ℕ) (n : ℕ) :
    inGenList G n = inGenFuel G (n + 1) n :=
  rfl

private lemma inGenFuel_spec (G : List ℕ) (fuel : ℕ) :
    ∀ n < fuel, inGenFuel G fuel n = true ↔ n ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) := by
  induction fuel with
  | zero =>
    intro n hn
    omega
  | succ fuel ih =>
    intro n hn
    cases n with
    | zero =>
      simp [inGenFuel]
    | succ m =>
      simp only [inGenFuel, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨g, hgG, ⟨hg1, hle⟩, hsub⟩
        have hmem_sub : m + 1 - g ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) :=
          (ih (m + 1 - g) (by omega)).mp hsub
        have hmem_g : g ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) := subset_closure hgG
        have heq : m + 1 - g + g = m + 1 := Nat.sub_add_cancel hle
        exact heq ▸ (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).add_mem hmem_sub hmem_g
      · intro hmem
        suffices hgen : ∀ k ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ), k ≤ fuel → k ≠ 0 →
            ∃ g ∈ G, (1 ≤ g ∧ g ≤ k) ∧ inGenFuel G fuel (k - g) = true from
          hgen (m + 1) hmem (by omega) (by omega)
        intro k hk
        induction hk using closure_induction with
        | mem g hg =>
          intro _ hg0
          refine ⟨g, hg, ⟨by omega, le_rfl⟩, ?_⟩
          rw [Nat.sub_self]
          cases fuel with
          | zero => omega
          | succ _ => simp [inGenFuel]
        | zero =>
          intro _ h0
          exact absurd rfl h0
        | add a b ha hb iha ihb =>
          intro hle hab0
          rcases eq_or_ne b 0 with rfl | hb0
          · simpa using iha (by omega) (by omega)
          · obtain ⟨g, hgG, ⟨hg1, hgb⟩, hsub⟩ := ihb (by omega) hb0
            refine ⟨g, hgG, ⟨hg1, by omega⟩, ?_⟩
            have hmem_abg : a + (b - g) ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) :=
              (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).add_mem ha ((ih (b - g)
    (by omega)).mp hsub)
            have heq : a + b - g = a + (b - g) := by omega
            rw [heq]
            exact (ih (a + (b - g)) (by omega)).mpr hmem_abg

private lemma inGenList_spec (G : List ℕ) (n : ℕ) :
    inGenList G n = true ↔ n ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) :=
  inGenFuel_spec G (n + 1) n (Nat.lt_succ_self n)

private lemma mem_closure_list_of_ge {G : List ℕ} {m c : ℕ} (hmG : m ∈ G) (hm_pos : 0 < m)
    (hwin : ∀ n < c + m, c ≤ n → inGenList G n = true) {n : ℕ} (hn : c ≤ n) :
    n ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd : d < m
    · exact (inGenList_spec G (c + d)).mp (hwin (c + d) (by omega) (by omega))
    · have hprev : c + (d - m) ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) :=
        ih (d - m) (by omega) (by omega)
      have hm_mem : m ∈ AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ) := subset_closure hmG
      have heq : c + (d - m) + m = c + d := by omega
      exact heq ▸ (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).add_mem hprev hm_mem

private lemma semigrp_list_summary {G : List ℕ} {f k : ℕ}
    (h0G : (0 : ℕ) ∉ G) (h3G : (3 : ℕ) ∈ G) (hG_lt : ∀ g ∈ G, g < 15)
    (hwin : ∀ n < 18, 15 ≤ n → inGenList G n = true)
    (hbelow : ∀ n < 3, 1 ≤ n → inGenList G n = false)
    (hf_not : inGenList G f = false)
    (hf_gt : ∀ n < 15, f + 1 ≤ n → inGenList G n = true)
    (hmsg_check : ∀ x < 18, 1 ≤ x →
      (inGenList G x && (List.range x).all fun a ↦
        !(decide (1 ≤ a) && inGenList G a && inGenList G (x - a))) = decide (x ∈ G))
    (hfl : ⌊(f : ℚ) / 3⌋ + 1 = (k : ℤ)) :
    let S := AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)
    S.IsNumericalSemigroup ∧
      S ∈ fixedMultiplicitySemigroups 3 ∧
      S.numericalMultiplicity = 3 ∧
      S.numericalFrobenius = (f : ℤ) ∧
      S.minimalGenerators = {g : ℕ | g ∈ G} ∧
      numericalComplexity S = k ∧
      childrenThreshold 3 S = ((3 * k : ℕ) : ℤ) := by
  intro S
  have hns : S.IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound S).mpr
      ⟨15, fun _ hn ↦ mem_closure_list_of_ge h3G (by omega) hwin hn⟩
  have hm : S.numericalMultiplicity = 3 := by
    refine le_antisymm (numericalMultiplicity_le (subset_closure h3G) (by omega)) ?_
    by_contra! hlt
    have hmem := numericalMultiplicity_mem hns
    have hpos := numericalMultiplicity_pos hns
    have htrue := (inGenList_spec G _).mpr hmem
    have hfalse := hbelow _ hlt hpos
    rw [htrue] at hfalse
    cases hfalse
  have hF : S.numericalFrobenius = (f : ℤ) := by
    refine (numericalFrobenius_eq_natCast_iff S f).mpr ⟨?_, ?_⟩
    · intro hfS
      have htrue := (inGenList_spec G f).mpr hfS
      rw [htrue] at hf_not
      cases hf_not
    · intro n hn
      have hn_gt : f + 1 ≤ n := by omega
      by_cases hnc : n < 15
      · exact (inGenList_spec G n).mp (hf_gt n hnc hn_gt)
      · exact mem_closure_list_of_ge h3G (by omega) hwin (Nat.not_lt.mp hnc)
  have hmsg : S.minimalGenerators = {g : ℕ | g ∈ G} := by
    ext x
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff, Set.mem_ofPred_eq]
    by_cases hx0 : x = 0
    · subst hx0
      simp [h0G]
    · by_cases hx_hi : x < 18
      · have h1 := hmsg_check x hx_hi (Nat.pos_of_ne_zero hx0)
        rw [← decide_eq_true_eq (p := x ∈ G), ← h1, Bool.and_eq_true, List.all_eq_true]
        simp only [List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
        constructor
        · rintro ⟨hxS, _, hmin⟩
          refine ⟨(inGenList_spec G x).mpr hxS, fun a ha ↦ ?_⟩
          by_cases ha1 : 1 ≤ a
          · by_cases haS : a ∈ S
            · right
              rw [Bool.eq_false_iff]
              intro hsub
              exact hmin a haS (x - a) ((inGenList_spec G (x - a)).mp hsub)
                ha1 (by omega) (by omega)
            · left
              right
              rw [Bool.eq_false_iff]
              intro ha'
              exact haS ((inGenList_spec G a).mp ha')
          · left
            left
            simp only [ha1, decide_false]
        · rintro ⟨hx_in, hall⟩
          refine ⟨(inGenList_spec G x).mp hx_in, Nat.pos_of_ne_zero hx0,
            fun a ha b hb ha0 hb0 hab ↦ ?_⟩
          have hb_eq : b = x - a := by omega
          subst hb_eq
          rcases hall a (by omega) with (hnot1 | ha_f) | hb_f
          · simp only [decide_eq_false_iff_not] at hnot1
            omega
          · exact absurd ((inGenList_spec G a).mpr ha) (Bool.eq_false_iff.mp ha_f)
          · exact absurd ((inGenList_spec G (x - a)).mpr hb) (Bool.eq_false_iff.mp hb_f)
      · have hx_notG : x ∉ G := fun hxG ↦ by have := hG_lt x hxG; omega
        simp only [hx_notG, iff_false]
        rintro ⟨_, _, hmin⟩
        have hsub3 : x = 3 + (x - 3) := by omega
        exact hmin 3 (subset_closure h3G) (x - 3)
          (mem_closure_list_of_ge h3G (by omega) hwin (by omega))
          (by omega) (by omega) hsub3
  have hC : numericalComplexity S = k := by
    have hc := corollary22_numericalComplexity_eq_floor_add_one hns
    rw [hF, hm] at hc
    norm_num at hc
    omega
  have hL : S ∈ fixedMultiplicitySemigroups 3 := ⟨hns, hm⟩
  have hth : childrenThreshold 3 S = ((3 * k : ℕ) : ℤ) := by
    rw [childrenThreshold_eq_complexity_mul hL, hC]
    push_cast
    ring
  exact ⟨hns, hL, hm, hF, hmsg, hC, hth⟩

private lemma eraseGeneratorsSubmonoid_list_eq {G G' A : List ℕ}
    (hA : {g : ℕ | g ∈ A} ⊆ (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).minimalGenerators)
    (h3G : (3 : ℕ) ∈ G) (h3G' : (3 : ℕ) ∈ G')
    (hA_lt : ∀ a ∈ A, a < 15)
    (hwin : ∀ n < 18, 15 ≤ n → inGenList G n = true)
    (hwin' : ∀ n < 18, 15 ≤ n → inGenList G' n = true)
    (hcheck : ∀ n < 15, (inGenList G n && !decide (n ∈ A)) = inGenList G' n) :
    eraseGeneratorsSubmonoid (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) {g : ℕ | g ∈ A} hA =
      AddSubmonoid.closure ({g : ℕ | g ∈ G'} : Set ℕ) := by
  ext n
  rw [mem_eraseGeneratorsSubmonoid_iff, Set.mem_ofPred_eq]
  by_cases hnc : n < 15
  · have hc := hcheck n hnc
    rw [← inGenList_spec G n, ← inGenList_spec G' n]
    cases h1 : inGenList G n <;> cases h2 : decide (n ∈ A) <;> simp_all
  · have hge : 15 ≤ n := Nat.not_lt.mp hnc
    have hnG := mem_closure_list_of_ge h3G (by omega) hwin hge
    have hnG' := mem_closure_list_of_ge h3G' (by omega) hwin' hge
    have hnA : n ∉ A := fun hnA ↦ by have := hA_lt n hnA; omega
    simp [hnG, hnG', hnA]

private lemma set_subset_nil_empty {A : Set ℕ} (h : A ⊆ {g : ℕ | g ∈ ([] : List ℕ)}) : A = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have := h hx
  simp at this

private lemma set_subset_singleton_nonempty {A : Set ℕ} {a : ℕ} (hne : A.Nonempty)
    (h : A ⊆ {g : ℕ | g ∈ ([a] : List ℕ)}) : A = {g : ℕ | g ∈ ([a] : List ℕ)} := by
  ext x
  simp only [List.mem_singleton, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ by simpa using h hx, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := hne
  have hy' := h hy
  simp only [List.mem_singleton, Set.mem_ofPred_eq] at hy'
  rwa [← hy']

private lemma set_subset_pair_nonempty {A : Set ℕ} {a b : ℕ} (hne : A.Nonempty)
    (h : A ⊆ {g : ℕ | g ∈ ([a, b] : List ℕ)}) :
    A = {g : ℕ | g ∈ ([a] : List ℕ)} ∨
      A = {g : ℕ | g ∈ ([b] : List ℕ)} ∨
      A = {g : ℕ | g ∈ ([a, b] : List ℕ)} := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · right; right
    ext x
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ by simpa using h hx, ?_⟩
    rintro (rfl | rfl) <;> assumption
  · left
    ext x
    simp only [List.mem_singleton, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
    have hx' := h hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx'
    rcases hx' with rfl | rfl
    · rfl
    · exact absurd hx hb
  · right; left
    ext x
    simp only [List.mem_singleton, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hb⟩
    have hx' := h hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx'
    rcases hx' with rfl | rfl
    · exact absurd hx ha
    · rfl
  · exfalso
    obtain ⟨x, hx⟩ := hne
    have hx' := h hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx'
    rcases hx' with rfl | rfl <;> contradiction

private lemma set_list_three (a b c : ℕ) :
    ({g : ℕ | g ∈ ([a, b, c] : List ℕ)} : Set ℕ) = {a, b, c} := by
  ext x; simp [or_comm]

private lemma set_list_two (a b : ℕ) :
    ({g : ℕ | g ∈ ([a, b] : List ℕ)} : Set ℕ) = {a, b} := by
  ext x; simp [or_comm]

private lemma set_list_one (a : ℕ) :
    ({g : ℕ | g ∈ ([a] : List ℕ)} : Set ℕ) = {a} := by
  ext x; simp

private lemma closure_three_four_five_eq_ordinarySemigroup_three :
    AddSubmonoid.closure ({3, 4, 5} : Set ℕ) = ordinarySemigroup 3 := by
  rw [← set_list_three]
  ext n
  rw [mem_ordinarySemigroup_iff]
  by_cases hn15 : n < 15
  · rw [← inGenList_spec]
    revert n
    decide
  · have hge : 15 ≤ n := Nat.not_lt.mp hn15
    have hmem : n ∈ AddSubmonoid.closure ({g : ℕ | g ∈ ([3, 4, 5] : List ℕ)} : Set ℕ) :=
      mem_closure_list_of_ge (by decide : 3 ∈ ([3, 4, 5] : List ℕ)) (by omega)
        (by decide) hge
    exact ⟨fun _ ↦ Or.inr (by omega), fun _ ↦ hmem⟩

private lemma childrenFinset_list_nil {G : List ℕ} {f k : ℕ}
    (h0G : (0 : ℕ) ∉ G) (h3G : (3 : ℕ) ∈ G) (hG_lt : ∀ g ∈ G, g < 15)
    (hwin : ∀ n < 18, 15 ≤ n → inGenList G n = true)
    (hbelow : ∀ n < 3, 1 ≤ n → inGenList G n = false)
    (hf_not : inGenList G f = false)
    (hf_gt : ∀ n < 15, f + 1 ≤ n → inGenList G n = true)
    (hmsg_check : ∀ x < 18, 1 ≤ x →
      (inGenList G x && (List.range x).all fun a ↦
        !(decide (1 ≤ a) && inGenList G a && inGenList G (x - a))) = decide (x ∈ G))
    (hfl : ⌊(f : ℚ) / 3⌋ + 1 = (k : ℤ))
    (hcand : ∀ x ∈ G, 3 * k < x → x ∈ ([] : List ℕ)) :
    (childrenFinset 3 (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) : Set
    (AddSubmonoid ℕ)) = ∅ := by
  have hsum := semigrp_list_summary h0G h3G hG_lt hwin hbelow hf_not hf_gt hmsg_check hfl
  ext S
  rw [Finset.mem_coe, mem_childrenFinset_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨A, hA_ne, hA_sub, _⟩
  have hsub : A ⊆ {g : ℕ | g ∈ ([] : List ℕ)} := by
    intro x hx
    have hx' := hA_sub hx
    rw [hsum.2.2.2.2.1, hsum.2.2.2.2.2.2, Set.mem_ofPred_eq] at hx'
    exact hcand x hx'.1 (by omega)
  have hA0 := set_subset_nil_empty hsub
  subst hA0
  exact Set.not_nonempty_empty hA_ne

private lemma childrenFinset_list_one {G G₁ : List ℕ} {f k a : ℕ}
    (h0G : (0 : ℕ) ∉ G) (h3G : (3 : ℕ) ∈ G) (hG_lt : ∀ g ∈ G, g < 15)
    (hwin : ∀ n < 18, 15 ≤ n → inGenList G n = true)
    (hbelow : ∀ n < 3, 1 ≤ n → inGenList G n = false)
    (hf_not : inGenList G f = false)
    (hf_gt : ∀ n < 15, f + 1 ≤ n → inGenList G n = true)
    (hmsg_check : ∀ x < 18, 1 ≤ x →
      (inGenList G x && (List.range x).all fun a ↦
        !(decide (1 ≤ a) && inGenList G a && inGenList G (x - a))) = decide (x ∈ G))
    (hfl : ⌊(f : ℚ) / 3⌋ + 1 = (k : ℤ))
    (haG : a ∈ G) (hka : 3 * k < a)
    (hcand : ∀ x ∈ G, 3 * k < x → x ∈ ([a] : List ℕ))
    (h3G₁ : (3 : ℕ) ∈ G₁) (ha_lt : ∀ x ∈ ([a] : List ℕ), x < 15)
    (hwin₁ : ∀ n < 18, 15 ≤ n → inGenList G₁ n = true)
    (hcheck₁ : ∀ n < 15, (inGenList G n && !decide (n ∈ ([a] : List ℕ))) = inGenList G₁ n) :
    (childrenFinset 3 (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({g : ℕ | g ∈ G₁} : Set ℕ)} := by
  have hsum := semigrp_list_summary h0G h3G hG_lt hwin hbelow hf_not hf_gt hmsg_check hfl
  have he₁ := fun hB ↦ eraseGeneratorsSubmonoid_list_eq hB h3G h3G₁ ha_lt hwin hwin₁ hcheck₁
  ext S
  rw [Finset.mem_coe, mem_childrenFinset_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA_ne, hA_sub, rfl⟩
    have hsub : A ⊆ {g : ℕ | g ∈ ([a] : List ℕ)} := by
      intro x hx
      have hx' := hA_sub hx
      rw [hsum.2.2.2.2.1, hsum.2.2.2.2.2.2, Set.mem_ofPred_eq] at hx'
      exact hcand x hx'.1 (by omega)
    have hA_eq := set_subset_singleton_nonempty hA_ne hsub
    subst hA_eq
    exact he₁ _
  · rintro rfl
    have hsub : {g : ℕ | g ∈ ([a] : List ℕ)} ⊆
        {x ∈ (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).minimalGenerators |
          childrenThreshold 3 (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) < (x : ℤ)} := by
      intro x hx
      simp only [List.mem_singleton, Set.mem_ofPred_eq] at hx
      subst hx
      rw [hsum.2.2.2.2.1, hsum.2.2.2.2.2.2]
      exact ⟨haG, by omega⟩
    exact ⟨{g : ℕ | g ∈ ([a] : List ℕ)}, ⟨a, by simp⟩, hsub, (he₁ _).symm⟩

private lemma childrenFinset_list_two {G G₁ G₂ G₁₂ : List ℕ} {f k a b : ℕ}
    (h0G : (0 : ℕ) ∉ G) (h3G : (3 : ℕ) ∈ G) (hG_lt : ∀ g ∈ G, g < 15)
    (hwin : ∀ n < 18, 15 ≤ n → inGenList G n = true)
    (hbelow : ∀ n < 3, 1 ≤ n → inGenList G n = false)
    (hf_not : inGenList G f = false)
    (hf_gt : ∀ n < 15, f + 1 ≤ n → inGenList G n = true)
    (hmsg_check : ∀ x < 18, 1 ≤ x →
      (inGenList G x && (List.range x).all fun a ↦
        !(decide (1 ≤ a) && inGenList G a && inGenList G (x - a))) = decide (x ∈ G))
    (hfl : ⌊(f : ℚ) / 3⌋ + 1 = (k : ℤ))
    (haG : a ∈ G) (hbG : b ∈ G) (hka : 3 * k < a) (hkb : 3 * k < b)
    (hcand : ∀ x ∈ G, 3 * k < x → x ∈ ([a, b] : List ℕ))
    (h3G₁ : (3 : ℕ) ∈ G₁) (ha_lt : ∀ x ∈ ([a] : List ℕ), x < 15)
    (hwin₁ : ∀ n < 18, 15 ≤ n → inGenList G₁ n = true)
    (hcheck₁ : ∀ n < 15, (inGenList G n && !decide (n ∈ ([a] : List ℕ))) = inGenList G₁ n)
    (h3G₂ : (3 : ℕ) ∈ G₂) (hb_lt : ∀ x ∈ ([b] : List ℕ), x < 15)
    (hwin₂ : ∀ n < 18, 15 ≤ n → inGenList G₂ n = true)
    (hcheck₂ : ∀ n < 15, (inGenList G n && !decide (n ∈ ([b] : List ℕ))) = inGenList G₂ n)
    (h3G₁₂ : (3 : ℕ) ∈ G₁₂) (hab_lt : ∀ x ∈ ([a, b] : List ℕ), x < 15)
    (hwin₁₂ : ∀ n < 18, 15 ≤ n → inGenList G₁₂ n = true)
    (hcheck₁₂ : ∀ n < 15, (inGenList G n && !decide (n ∈ ([a, b] : List ℕ))) = inGenList G₁₂ n) :
    (childrenFinset 3 (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({g : ℕ | g ∈ G₁} : Set ℕ),
      AddSubmonoid.closure ({g : ℕ | g ∈ G₂} : Set ℕ),
        AddSubmonoid.closure ({g : ℕ | g ∈ G₁₂} : Set ℕ)} := by
  have hsum := semigrp_list_summary h0G h3G hG_lt hwin hbelow hf_not hf_gt hmsg_check hfl
  have he₁ := fun hB ↦ eraseGeneratorsSubmonoid_list_eq hB h3G h3G₁ ha_lt hwin hwin₁ hcheck₁
  have he₂ := fun hB ↦ eraseGeneratorsSubmonoid_list_eq hB h3G h3G₂ hb_lt hwin hwin₂ hcheck₂
  have he₁₂ := fun hB ↦ eraseGeneratorsSubmonoid_list_eq hB h3G h3G₁₂ hab_lt hwin hwin₁₂ hcheck₁₂
  ext S
  rw [Finset.mem_coe, mem_childrenFinset_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA_ne, hA_sub, rfl⟩
    have hsub : A ⊆ {g : ℕ | g ∈ ([a, b] : List ℕ)} := by
      intro x hx
      have hx' := hA_sub hx
      rw [hsum.2.2.2.2.1, hsum.2.2.2.2.2.2, Set.mem_ofPred_eq] at hx'
      exact hcand x hx'.1 (by omega)
    rcases set_subset_pair_nonempty hA_ne hsub with rfl | rfl | rfl
    · exact Or.inl (he₁ _)
    · exact Or.inr (Or.inl (he₂ _))
    · exact Or.inr (Or.inr (he₁₂ _))
  · rintro (rfl | rfl | rfl)
    · have hsub : {g : ℕ | g ∈ ([a] : List ℕ)} ⊆
          {x ∈ (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).minimalGenerators |
            childrenThreshold 3 (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) < (x : ℤ)} := by
        intro x hx; simp only [List.mem_singleton, Set.mem_ofPred_eq] at hx; subst hx
        rw [hsum.2.2.2.2.1, hsum.2.2.2.2.2.2]; exact ⟨haG, by omega⟩
      exact ⟨{g : ℕ | g ∈ ([a] : List ℕ)}, ⟨a, by simp⟩, hsub, (he₁ _).symm⟩
    · have hsub : {g : ℕ | g ∈ ([b] : List ℕ)} ⊆
          {x ∈ (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).minimalGenerators |
            childrenThreshold 3 (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) < (x : ℤ)} := by
        intro x hx; simp only [List.mem_singleton, Set.mem_ofPred_eq] at hx; subst hx
        rw [hsum.2.2.2.2.1, hsum.2.2.2.2.2.2]; exact ⟨hbG, by omega⟩
      exact ⟨{g : ℕ | g ∈ ([b] : List ℕ)}, ⟨b, by simp⟩, hsub, (he₂ _).symm⟩
    · have hsub : {g : ℕ | g ∈ ([a, b] : List ℕ)} ⊆
          {x ∈ (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)).minimalGenerators |
            childrenThreshold 3 (AddSubmonoid.closure ({g : ℕ | g ∈ G} : Set ℕ)) < (x : ℤ)} := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx
        rw [hsum.2.2.2.2.1, hsum.2.2.2.2.2.2]
        rcases hx with rfl | rfl
        · exact ⟨haG, by omega⟩
        · exact ⟨hbG, by omega⟩
      exact ⟨{g : ℕ | g ∈ ([a, b] : List ℕ)}, ⟨a, by simp⟩, hsub, (he₁₂ _).symm⟩

private lemma childrenFinset_345 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 5, 7} : Set ℕ), AddSubmonoid.closure ({3, 4} : Set ℕ),
      AddSubmonoid.closure ({3, 7, 8} : Set ℕ)} := by
  have h1 := childrenFinset_list_two (G := [3, 4, 5]) (G₁ := [3, 5, 7]) (G₂ := [3, 4])
    (G₁₂ := [3, 7, 8]) (f := 2) (k := 1) (a := 4) (b := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [set_list_three, set_list_two] using h1

private lemma childrenFinset_357 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 5, 7} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 5} : Set ℕ)} := by
  have h1 := childrenFinset_list_one (G := [3, 5, 7]) (G₁ := [3, 5]) (f := 4) (k := 2) (a := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simpa only [set_list_three, set_list_two] using h1

private lemma childrenFinset_34 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 4} : Set ℕ)) : Set (AddSubmonoid ℕ)) = ∅ := by
  have h1 := childrenFinset_list_nil (G := [3, 4]) (f := 5) (k := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide)
  simpa only [set_list_two] using h1

private lemma childrenFinset_378 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 7, 8} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 8, 10} : Set ℕ), AddSubmonoid.closure ({3, 7, 11} : Set ℕ),
        AddSubmonoid.closure ({3, 10, 11} : Set ℕ)} := by
  have h1 := childrenFinset_list_two (G := [3, 7, 8]) (G₁ := [3, 8, 10]) (G₂ := [3, 7, 11])
    (G₁₂ := [3, 10, 11]) (f := 5) (k := 2) (a := 7) (b := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [set_list_three] using h1

private lemma childrenFinset_35 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 5} : Set ℕ)) : Set (AddSubmonoid ℕ)) = ∅ := by
  have h1 := childrenFinset_list_nil (G := [3, 5]) (f := 7) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide)
  simpa only [set_list_two] using h1

private lemma childrenFinset_3810 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 8, 10} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 8, 13} : Set ℕ)} := by
  have h1 := childrenFinset_list_one (G := [3, 8, 10]) (G₁ := [3, 8, 13]) (f := 7) (k := 3)
    (a := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simpa only [set_list_three] using h1

private lemma childrenFinset_3711 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 7, 11} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 7} : Set ℕ)} := by
  have h1 := childrenFinset_list_one (G := [3, 7, 11]) (G₁ := [3, 7]) (f := 8) (k := 3) (a := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simpa only [set_list_three, set_list_two] using h1

private lemma childrenFinset_31011 :
    (childrenFinset 3 (AddSubmonoid.closure ({3, 10, 11} : Set ℕ)) : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 11, 13} : Set ℕ), AddSubmonoid.closure ({3, 10, 14} : Set ℕ),
        AddSubmonoid.closure ({3, 13, 14} : Set ℕ)} := by
  have h1 := childrenFinset_list_two (G := [3, 10, 11]) (G₁ := [3, 11, 13]) (G₂ := [3, 10, 14])
    (G₁₂ := [3, 13, 14]) (f := 8) (k := 3) (a := 10) (b := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [set_list_three] using h1

/-- Level `n = 0` (`c = 1`) of `G(3)` (Examples 31 and 36): `{⟨3, 4, 5⟩}`. -/
theorem example31_treeLevel_zero :
    (fixedMultComplexityLevelAlg 3 0 : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 4, 5} : Set ℕ)} := by
  rw [fixedMultComplexityLevelAlg_zero, Finset.coe_singleton,
    closure_three_four_five_eq_ordinarySemigroup_three]

/-- Level `n = 1` (`c = 2`) of `G(3)` (Examples 31 and 36):
`{⟨3, 5, 7⟩, ⟨3, 4⟩, ⟨3, 7, 8⟩}`. -/
theorem example31_treeLevel_one :
    (fixedMultComplexityLevelAlg 3 1 : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 5, 7} : Set ℕ), AddSubmonoid.closure ({3, 4} : Set ℕ),
      AddSubmonoid.closure ({3, 7, 8} : Set ℕ)} := by
  rw [fixedMultComplexityLevelAlg_succ, fixedMultComplexityLevelAlg_zero]
  ext S
  simp only [Finset.coe_biUnion, Finset.coe_singleton, Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro ⟨T, rfl, hS⟩
    have hS' : S ∈ (childrenFinset 3 (AddSubmonoid.closure ({3, 4,
      5} : Set ℕ)) : Set (AddSubmonoid ℕ)) := by
      rw [closure_three_four_five_eq_ordinarySemigroup_three]
      exact hS
    rwa [childrenFinset_345] at hS'
  · intro hS
    rw [← childrenFinset_345, closure_three_four_five_eq_ordinarySemigroup_three] at hS
    exact ⟨ordinarySemigroup 3, rfl, hS⟩

/-- Level `n = 2` (`c = 3`) of `G(3)` (Examples 31, 33, and 36):
`{⟨3, 5⟩, ⟨3, 8, 10⟩, ⟨3, 7, 11⟩, ⟨3, 10, 11⟩}`. -/
theorem example31_treeLevel_two :
    (fixedMultComplexityLevelAlg 3 2 : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 5} : Set ℕ), AddSubmonoid.closure ({3, 8, 10} : Set ℕ),
        AddSubmonoid.closure ({3, 7, 11} : Set ℕ), AddSubmonoid.closure ({3, 10, 11} : Set ℕ)} := by
  ext S
  have hmem1 : S ∈ (fixedMultComplexityLevelAlg 3 2 : Set (AddSubmonoid ℕ)) ↔
      ∃ T ∈ (fixedMultComplexityLevelAlg 3 1 : Set (AddSubmonoid ℕ)),
        S ∈ (childrenFinset 3 T : Set (AddSubmonoid ℕ)) := by
    rw [fixedMultComplexityLevelAlg_succ]
    simp only [Finset.mem_coe, Finset.mem_biUnion]
  rw [hmem1, example31_treeLevel_one]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    childrenFinset_357, childrenFinset_34, childrenFinset_378, Set.mem_empty_iff_false]
  tauto

/-- Level `n = 3` (`c = 4`) of `G(3)` (Examples 31 and 36):
`{⟨3, 8, 13⟩, ⟨3, 7⟩, ⟨3, 11, 13⟩, ⟨3, 10, 14⟩, ⟨3, 13, 14⟩}`. -/
theorem example31_treeLevel_three :
    (fixedMultComplexityLevelAlg 3 3 : Set (AddSubmonoid ℕ)) =
      {AddSubmonoid.closure ({3, 8, 13} : Set ℕ), AddSubmonoid.closure ({3, 7} : Set ℕ),
      AddSubmonoid.closure ({3, 11, 13} : Set ℕ),
        AddSubmonoid.closure ({3, 10, 14} : Set ℕ), AddSubmonoid.closure ({3, 13,
      14} : Set ℕ)} := by
  ext S
  have hmem2 : S ∈ (fixedMultComplexityLevelAlg 3 3 : Set (AddSubmonoid ℕ)) ↔
      ∃ T ∈ (fixedMultComplexityLevelAlg 3 2 : Set (AddSubmonoid ℕ)),
        S ∈ (childrenFinset 3 T : Set (AddSubmonoid ℕ)) := by
    rw [fixedMultComplexityLevelAlg_succ]
    simp only [Finset.mem_coe, Finset.mem_biUnion]
  rw [hmem2, example31_treeLevel_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    childrenFinset_35, childrenFinset_3810, childrenFinset_3711, childrenFinset_31011,
    Set.mem_empty_iff_false]
  tauto

/-- Example 33: `N(G(3), 2)` and `{S ∈ L_3 | C(S) = 3}` both equal
`{⟨3, 5⟩, ⟨3, 8, 10⟩, ⟨3, 7, 11⟩, ⟨3, 10, 11⟩}`. -/
theorem example33_level_two :
    Subtype.val '' (treeLevel (multiplicityDigraph 3) (multiplicityRoot (by decide : 2 ≤ 3)) 2) =
        {AddSubmonoid.closure ({3, 5} : Set ℕ), AddSubmonoid.closure ({3, 8, 10} : Set ℕ),
          AddSubmonoid.closure ({3, 7, 11} : Set ℕ), AddSubmonoid.closure ({3, 10, 11} : Set ℕ)} ∧
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups 3 ∧ numericalComplexity S = 3} =
        {AddSubmonoid.closure ({3, 5} : Set ℕ), AddSubmonoid.closure ({3, 8, 10} : Set ℕ),
          AddSubmonoid.closure ({3, 7, 11} : Set ℕ), AddSubmonoid.closure ({3, 10,
      11} : Set ℕ)} := by
  refine ⟨?_, ?_⟩
  · rw [← coe_fixedMultComplexityLevelAlg_eq_treeLevel (by decide : 2 ≤ 3) 2,
      example31_treeLevel_two]
  · rw [← algorithm35_coe_fixedMultComplexityAlg_eq (by decide : 2 ≤ 3) 3]
    simpa [fixedMultComplexityAlg_def] using example31_treeLevel_two

/-- Example 36: full four-step trace of Algorithm 35 for `(m, c) = (3, 4)` yielding
`{S ∈ L_3 | C(S) = 4} = {⟨3, 8, 13⟩, ⟨3, 7⟩, ⟨3, 11, 13⟩, ⟨3, 10, 14⟩, ⟨3, 13, 14⟩}`. -/
theorem example36_algorithm_trace :
    (fixedMultComplexityLevelAlg 3 0 : Set (AddSubmonoid ℕ)) =
        {ordinarySemigroup 3} ∧
      (fixedMultComplexityLevelAlg 3 1 : Set (AddSubmonoid ℕ)) =
        {AddSubmonoid.closure ({3, 5, 7} : Set ℕ), AddSubmonoid.closure ({3, 4} : Set ℕ),
      AddSubmonoid.closure ({3, 7, 8} : Set ℕ)} ∧
      (fixedMultComplexityLevelAlg 3 2 : Set (AddSubmonoid ℕ)) =
        {AddSubmonoid.closure ({3, 5} : Set ℕ), AddSubmonoid.closure ({3, 8, 10} : Set ℕ),
          AddSubmonoid.closure ({3, 7, 11} : Set ℕ), AddSubmonoid.closure ({3, 10, 11} : Set ℕ)} ∧
      (fixedMultComplexityLevelAlg 3 3 : Set (AddSubmonoid ℕ)) =
        {AddSubmonoid.closure ({3, 8, 13} : Set ℕ), AddSubmonoid.closure ({3, 7} : Set ℕ),
      AddSubmonoid.closure ({3, 11, 13} : Set ℕ),
          AddSubmonoid.closure ({3, 10, 14} : Set ℕ), AddSubmonoid.closure ({3, 13, 14} : Set ℕ)} ∧
      {S : AddSubmonoid ℕ | S ∈ fixedMultiplicitySemigroups 3 ∧ numericalComplexity S = 4} =
        {AddSubmonoid.closure ({3, 8, 13} : Set ℕ), AddSubmonoid.closure ({3, 7} : Set ℕ),
      AddSubmonoid.closure ({3, 11, 13} : Set ℕ),
          AddSubmonoid.closure ({3, 10, 14} : Set ℕ), AddSubmonoid.closure ({3, 13,
      14} : Set ℕ)} := by
  refine ⟨by simp, example31_treeLevel_one, example31_treeLevel_two, example31_treeLevel_three, ?_⟩
  rw [← algorithm35_coe_fixedMultComplexityAlg_eq (by decide : 2 ≤ 3) 4]
  simpa [fixedMultComplexityAlg_def] using example31_treeLevel_three

end ExamplesThirtyOneThirtyThreeThirtySix

end Papers.arxiv_2202_00920
