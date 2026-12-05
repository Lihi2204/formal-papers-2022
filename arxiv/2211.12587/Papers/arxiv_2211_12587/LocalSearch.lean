module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2211_12587.FixedFacilityOptima

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Local Search Algorithm (Algorithm 1) and JFDLP Soundness

Lean 4 formalization of the first-improvement 1-swap local search heuristic (Section 3,
Algorithm 1) for the joint facility and demand location problem (JFDLP) from Ali Kaan Kurbanzade
and Julia Gaudio, *Joint Facility and Demand Location Problem* (`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- **1-facility swap operator & Johnson-graph connectivity**:
  `Papers.arxiv_2211_12587.swapFacility`, `Papers.arxiv_2211_12587.mem_swapFacility_iff`,
  `Papers.arxiv_2211_12587.swapFacility_card`,
  `Papers.arxiv_2211_12587.swapFacility_ne_self`,
  `Papers.arxiv_2211_12587.swapFacility_involutive`,
  `Papers.arxiv_2211_12587.card_sdiff_swapFacility`,
  `Papers.arxiv_2211_12587.IsSwapChain`,
  `Papers.arxiv_2211_12587.exists_swap_chain`.
- **Facility ranking specification**:
  `Papers.arxiv_2211_12587.IsValidRanking`,
  `Papers.arxiv_2211_12587.exists_validRanking`,
  `Papers.arxiv_2211_12587.IsValidRanking.perm`,
  `Papers.arxiv_2211_12587.IsValidRanking.length_open`,
  `Papers.arxiv_2211_12587.IsValidRanking.length_closed`.
- **1-swap local optimality and Algorithm 1**:
  `Papers.arxiv_2211_12587.IsOneSwapLocalMin`,
  `Papers.arxiv_2211_12587.isOneSwapLocalMin_of_global_min`,
  `Papers.arxiv_2211_12587.localSearchCandidatePairs`,
  `Papers.arxiv_2211_12587.localSearchSweepPairs`,
  `Papers.arxiv_2211_12587.localSearchStep`,
  `Papers.arxiv_2211_12587.localSearchLoop`,
  `Papers.arxiv_2211_12587.localSearchStep_preserves_card`,
  `Papers.arxiv_2211_12587.localSearchStep_snd_le`,
  `Papers.arxiv_2211_12587.localSearchStep_fst_eq_false_iff_isOneSwapLocalMin`,
  `Papers.arxiv_2211_12587.localSearchLoop_preserves_card`,
  `Papers.arxiv_2211_12587.localSearchLoop_obj_le`,
  `Papers.arxiv_2211_12587.localSearchLoop_isOneSwapLocalMin_of_fst`,
  `Papers.arxiv_2211_12587.localSearchLoop_converges_within_choose`.
- **VND bridge & end-to-end JFDLP soundness**:
  `Papers.arxiv_2211_12587.jfdlpVndNeighborhood`,
  `Papers.arxiv_2211_12587.jfdlpVnd_isLocalMinimum_iff`,
  `Papers.arxiv_2211_12587.jfdlpVnd_converges`,
  `Papers.arxiv_2211_12587.jfdlpMedian_localSearch_sound`,
  `Papers.arxiv_2211_12587.jfdlpMedian_nonColocated_localSearch_sound`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22),
Section 3, lines 238–263:
- Algorithm 1: `RankFacilities` (`IsValidRanking`), candidate swap
  `(\mathcal{F} \setminus \{a\}) \cup \{b\}` (`swapFacility`), nested first-improvement sweep
  (`localSearchCandidatePairs`, `localSearchSweepPairs`, `localSearchStep`), and iterative
  restart (`localSearchLoop`).
- Median-objective instantiation (line 262): `jfdlpMedian_localSearch_sound`,
  `jfdlpMedian_nonColocated_localSearch_sound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

open Finset

/-! ### 1-facility swap operator and Johnson-graph connectivity -/

section SwapOperator

variable {J : Type*} [DecidableEq J]

/-- 1-facility swap operator `(F \ {a}) ∪ {b}`, closing facility `a` and opening `b`. -/
def swapFacility (F : Finset J) (a b : J) : Finset J :=
  insert b (F.erase a)

lemma swapFacility_def (F : Finset J) (a b : J) :
    swapFacility F a b = insert b (F.erase a) := rfl

@[simp, grind =]
theorem mem_swapFacility_iff {F : Finset J} {a b x : J} :
    x ∈ swapFacility F a b ↔ x = b ∨ (x ∈ F ∧ x ≠ a) := by
  simp [swapFacility_def, Finset.mem_insert, Finset.mem_erase, and_comm]

/-- A valid 1-facility swap (`a ∈ F`, `b ∉ F`) preserves facility cardinality. -/
theorem swapFacility_card {F : Finset J} {a b : J} (ha : a ∈ F) (hb : b ∉ F) :
    (swapFacility F a b).card = F.card := by
  have hbErase : b ∉ F.erase a := fun h ↦ hb (Finset.erase_subset a F h)
  rw [swapFacility_def, Finset.card_insert_of_notMem hbErase, Finset.card_erase_of_mem ha]
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- A valid 1-facility swap (`a ∈ F`, `b ∉ F`) yields a strictly different facility set. -/
theorem swapFacility_ne_self {F : Finset J} {a b : J} (_ha : a ∈ F) (hb : b ∉ F) :
    swapFacility F a b ≠ F := by
  intro heq
  have hmem : b ∈ swapFacility F a b := mem_swapFacility_iff.mpr (Or.inl rfl)
  rw [heq] at hmem
  exact hb hmem

/-- Swapping `b` back for `a` inverts a valid 1-facility swap (`a ∈ F`, `b ∉ F`). -/
theorem swapFacility_involutive {F : Finset J} {a b : J} (ha : a ∈ F) (hb : b ∉ F) :
    swapFacility (swapFacility F a b) b a = F := by
  ext x
  simp only [mem_swapFacility_iff]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hxF, _⟩, hxb⟩)
    · exact ha
    · exact absurd rfl hxb
    · exact hxF
  · intro hxF
    by_cases hxa : x = a
    · exact Or.inl hxa
    · refine Or.inr ⟨Or.inr ⟨hxF, hxa⟩, fun hxb ↦ hb (hxb ▸ hxF)⟩

/-- Removing `a ∈ F₁ \ F₂` and inserting `b ∈ F₂ \ F₁` erases `a` from `F₁ \ F₂`. -/
theorem sdiff_swapFacility {F₁ F₂ : Finset J} {a b : J}
    (hb : b ∈ F₂ \ F₁) :
    swapFacility F₁ a b \ F₂ = (F₁ \ F₂).erase a := by
  ext x
  have hb₂ : b ∈ F₂ := (Finset.mem_sdiff.mp hb).1
  simp only [Finset.mem_sdiff, mem_swapFacility_iff, Finset.mem_erase]
  constructor
  · rintro ⟨rfl | ⟨hxF₁, hxa⟩, hxF₂⟩
    · exact absurd hb₂ hxF₂
    · exact ⟨hxa, hxF₁, hxF₂⟩
  · rintro ⟨hxa, hxF₁, hxF₂⟩
    exact ⟨Or.inr ⟨hxF₁, hxa⟩, hxF₂⟩

/-- Each swap of `a ∈ F₁ \ F₂` with `b ∈ F₂ \ F₁` decreases `(F₁ \ F₂).card` by `1`. -/
theorem card_sdiff_swapFacility {F₁ F₂ : Finset J} {a b : J}
    (ha : a ∈ F₁ \ F₂) (hb : b ∈ F₂ \ F₁) :
    (swapFacility F₁ a b \ F₂).card + 1 = (F₁ \ F₂).card := by
  rw [sdiff_swapFacility hb, Finset.card_erase_add_one ha]

/-- Inductive predicate capturing a valid sequence of 1-facility swaps from `F₁` to `F₂`. -/
inductive IsSwapChain : Finset J → List (J × J) → Finset J → Prop
  | nil (F : Finset J) : IsSwapChain F [] F
  | cons {F F' : Finset J} {a b : J} {rest : List (J × J)}
      (ha : a ∈ F) (hb : b ∉ F) (hRest : IsSwapChain (swapFacility F a b) rest F') :
      IsSwapChain F ((a, b) :: rest) F'

@[simp, grind =]
theorem isSwapChain_nil_iff {F F' : Finset J} :
    IsSwapChain F [] F' ↔ F = F' :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ IsSwapChain.nil F⟩

@[simp, grind =]
theorem isSwapChain_cons_iff {F F' : Finset J} {a b : J} {rest : List (J × J)} :
    IsSwapChain F ((a, b) :: rest) F' ↔
      a ∈ F ∧ b ∉ F ∧ IsSwapChain (swapFacility F a b) rest F' :=
  ⟨fun h ↦ by cases h with | cons ha hb hRest => exact ⟨ha, hb, hRest⟩,
   fun ⟨ha, hb, hRest⟩ ↦ IsSwapChain.cons ha hb hRest⟩

/-- Every valid 1-swap chain preserves facility-set cardinality. -/
theorem IsSwapChain.card_eq {F₁ F₂ : Finset J} {swaps : List (J × J)}
    (h : IsSwapChain F₁ swaps F₂) : F₂.card = F₁.card := by
  induction h with
  | nil _ => rfl
  | @cons F F' a b rest ha hb _ ih => rw [ih, swapFacility_card ha hb]

private lemma card_sdiff_eq_card_sdiff {F₁ F₂ : Finset J} (h : F₁.card = F₂.card) :
    (F₁ \ F₂).card = (F₂ \ F₁).card := by
  have h1 : (F₁ \ F₂).card + (F₁ ∩ F₂).card = F₁.card := Finset.card_sdiff_add_card_inter F₁ F₂
  have h2 : (F₂ \ F₁).card + (F₂ ∩ F₁).card = F₂.card := Finset.card_sdiff_add_card_inter F₂ F₁
  rw [Finset.inter_comm] at h2
  omega

private lemma exists_swap_chain_aux :
    ∀ (n : ℕ) {k : ℕ} {F₁ F₂ : Finset J},
      F₁.card = k → F₂.card = k → (F₁ \ F₂).card = n →
      ∃ swaps : List (J × J), IsSwapChain F₁ swaps F₂ ∧ swaps.length ≤ n
  | 0, k, F₁, F₂, h₁, h₂, hdiff => by
    have hdiff2 : (F₂ \ F₁).card = 0 := by
      rw [← card_sdiff_eq_card_sdiff (h₁.trans h₂.symm), hdiff]
    have hsub1 : F₁ ⊆ F₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
    have hsub2 : F₂ ⊆ F₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff2)
    have heq : F₁ = F₂ := Finset.Subset.antisymm hsub1 hsub2
    subst heq
    exact ⟨[], IsSwapChain.nil F₁, Nat.le_refl 0⟩
  | n + 1, k, F₁, F₂, h₁, h₂, hdiff => by
    have hdiff2 : (F₂ \ F₁).card = n + 1 := by
      rw [← card_sdiff_eq_card_sdiff (h₁.trans h₂.symm), hdiff]
    have hpos₁ : 0 < (F₁ \ F₂).card := by omega
    have hpos₂ : 0 < (F₂ \ F₁).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos₁
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos₂
    have haF₁ : a ∈ F₁ := (Finset.mem_sdiff.mp ha).1
    have hbF₁ : b ∉ F₁ := (Finset.mem_sdiff.mp hb).2
    have hCard' : (swapFacility F₁ a b).card = k := (swapFacility_card haF₁ hbF₁).trans h₁
    have hDiff' : (swapFacility F₁ a b \ F₂).card = n := by
      have hStep := card_sdiff_swapFacility ha hb; omega
    obtain ⟨rest, hRest, hLen⟩ := exists_swap_chain_aux n hCard' h₂ hDiff'
    exact ⟨(a, b) :: rest, IsSwapChain.cons haF₁ hbF₁ hRest, Nat.succ_le_succ hLen⟩

/-- Johnson-graph connectivity: any two size-`k` facility sets `F₁, F₂` are connected by a
valid 1-swap chain of length at most `(F₁ \ F₂).card ≤ k`. -/
theorem exists_swap_chain {k : ℕ} {F₁ F₂ : Finset J}
    (h₁ : F₁.card = k) (h₂ : F₂.card = k) :
    ∃ swaps : List (J × J), IsSwapChain F₁ swaps F₂ ∧
      swaps.length ≤ (F₁ \ F₂).card ∧ (F₁ \ F₂).card ≤ k := by
  obtain ⟨swaps, hChain, hLen⟩ := exists_swap_chain_aux (F₁ \ F₂).card h₁ h₂ rfl
  exact ⟨swaps, hChain, hLen, (Finset.card_le_card Finset.sdiff_subset).trans_eq h₁⟩

end SwapOperator

/-! ### `RankFacilities` specification -/

section FacilityRanking

variable {J : Type*}

/-- Specification of Algorithm 1's `RankFacilities(F)` routine: `openList` is a duplicate-free
enumeration of `F` and `closedList` is a duplicate-free enumeration of `Fᶜ`. -/
def IsValidRanking (F : Finset J) (openList closedList : List J) : Prop :=
  openList.Nodup ∧ (∀ a, a ∈ openList ↔ a ∈ F) ∧
    closedList.Nodup ∧ (∀ b, b ∈ closedList ↔ b ∉ F)

lemma isValidRanking_def (F : Finset J) (openList closedList : List J) :
    IsValidRanking F openList closedList =
      (openList.Nodup ∧ (∀ a, a ∈ openList ↔ a ∈ F) ∧
        closedList.Nodup ∧ (∀ b, b ∈ closedList ↔ b ∉ F)) := rfl

@[simp, grind =]
lemma isValidRanking_iff {F : Finset J} {openList closedList : List J} :
    IsValidRanking F openList closedList ↔
      openList.Nodup ∧ (∀ a, a ∈ openList ↔ a ∈ F) ∧
        closedList.Nodup ∧ (∀ b, b ∈ closedList ↔ b ∉ F) := Iff.rfl

/-- Existence of a valid ranking for every facility set `F` using `F.toList` and
`(Finset.univ \ F).toList`. -/
theorem exists_validRanking [Finite J] (F : Finset J) :
    ∃ openList closedList : List J, IsValidRanking F openList closedList := by
  classical
  have : Fintype J := Fintype.ofFinite J
  refine ⟨F.toList, (Finset.univ \ F).toList, F.nodup_toList, ?_,
    (Finset.univ \ F).nodup_toList, ?_⟩
  · intro a; exact Finset.mem_toList
  · intro b; rw [Finset.mem_toList, Finset.mem_sdiff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ b, h⟩⟩

/-- Permutation invariance of `IsValidRanking`. -/
theorem IsValidRanking.perm {F : Finset J} {open₁ open₂ closed₁ closed₂ : List J}
    (h : IsValidRanking F open₁ closed₁)
    (hOpen : open₁.Perm open₂) (hClosed : closed₁.Perm closed₂) :
    IsValidRanking F open₂ closed₂ :=
  ⟨hOpen.nodup_iff.mp h.1, fun a ↦ hOpen.mem_iff.symm.trans (h.2.1 a),
   hClosed.nodup_iff.mp h.2.2.1, fun b ↦ hClosed.mem_iff.symm.trans (h.2.2.2 b)⟩

/-- A valid ranking lists exactly `F.card` open facilities. -/
theorem IsValidRanking.length_open {F : Finset J} {openList closedList : List J}
    (h : IsValidRanking F openList closedList) : openList.length = F.card := by
  classical
  have htoFinset : openList.toFinset = F := by
    ext a; rw [List.mem_toFinset]; exact h.2.1 a
  rw [← List.toFinset_card_of_nodup h.1, htoFinset]

/-- A valid ranking lists exactly `Fintype.card J - F.card` closed facilities. -/
theorem IsValidRanking.length_closed [Fintype J] {F : Finset J} {openList closedList : List J}
    (h : IsValidRanking F openList closedList) :
    closedList.length = Fintype.card J - F.card := by
  classical
  have htoFinset : closedList.toFinset = Finset.univ \ F := by
    ext b; rw [List.mem_toFinset, Finset.mem_sdiff]
    exact (h.2.2.2 b).trans ⟨fun hb ↦ ⟨Finset.mem_univ b, hb⟩, fun hb ↦ hb.2⟩
  rw [← List.toFinset_card_of_nodup h.2.2.1, htoFinset, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ]

end FacilityRanking

/-! ### 1-swap local optimality and Algorithm 1 -/

section LocalSearchAlgorithm

variable {J : Type*}

/-- A facility set `F` is 1-swap locally optimal for `obj : Finset J → WithTop ℝ` when no
valid 1-facility swap strictly improves `obj F`. -/
def IsOneSwapLocalMin [DecidableEq J] (obj : Finset J → WithTop ℝ) (F : Finset J) : Prop :=
  ∀ a ∈ F, ∀ b ∉ F, obj F ≤ obj (swapFacility F a b)

lemma isOneSwapLocalMin_def [DecidableEq J] (obj : Finset J → WithTop ℝ) (F : Finset J) :
    IsOneSwapLocalMin obj F = (∀ a ∈ F, ∀ b ∉ F, obj F ≤ obj (swapFacility F a b)) := rfl

@[simp, grind =]
lemma isOneSwapLocalMin_iff [DecidableEq J] {obj : Finset J → WithTop ℝ} {F : Finset J} :
    IsOneSwapLocalMin obj F ↔ ∀ a ∈ F, ∀ b ∉ F, obj F ≤ obj (swapFacility F a b) := Iff.rfl

/-- Every global minimizer of `obj` among size-`F.card` subsets is a 1-swap local minimum. -/
theorem isOneSwapLocalMin_of_global_min [DecidableEq J] {obj : Finset J → WithTop ℝ}
    {F : Finset J} (hMin : ∀ F' : Finset J, F'.card = F.card → obj F ≤ obj F') :
    IsOneSwapLocalMin obj F :=
  fun _ ha _ hb ↦ hMin _ (swapFacility_card ha hb)

/-- Row-major candidate swap pairs `(a, b)` generated by Algorithm 1's nested `foreach` loops
over `openList` (outer) and `closedList` (inner). -/
def localSearchCandidatePairs (openList closedList : List J) : List (J × J) :=
  openList.flatMap fun a ↦ closedList.map fun b ↦ (a, b)

lemma localSearchCandidatePairs_def (openList closedList : List J) :
    localSearchCandidatePairs openList closedList =
      openList.flatMap fun a ↦ closedList.map fun b ↦ (a, b) := rfl

@[simp, grind =]
theorem mem_localSearchCandidatePairs_iff {openList closedList : List J} {p : J × J} :
    p ∈ localSearchCandidatePairs openList closedList ↔ p.1 ∈ openList ∧ p.2 ∈ closedList := by
  rw [localSearchCandidatePairs_def, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_map] at hb
    rcases hb with ⟨b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨p.1, ha, List.mem_map.mpr ⟨p.2, hb, rfl⟩⟩

/-- First-improvement sweep across a list of candidate swap pairs: returns `(true, F')` at the
first pair `(a, b)` strictly improving `obj F`, or `(false, F)` if none improves. -/
noncomputable def localSearchSweepPairs [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (F : Finset J) : List (J × J) → Bool × Finset J
  | [] => (false, F)
  | (a, b) :: rest => by
    classical
    exact if obj (swapFacility F a b) < obj F then (true, swapFacility F a b)
      else localSearchSweepPairs obj F rest

@[simp, grind =]
theorem localSearchSweepPairs_nil [DecidableEq J] (obj : Finset J → WithTop ℝ) (F : Finset J) :
    localSearchSweepPairs obj F [] = (false, F) := rfl

theorem localSearchSweepPairs_cons [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (F : Finset J) (a b : J) (rest : List (J × J)) :
    localSearchSweepPairs obj F ((a, b) :: rest) =
      (by classical exact if obj (swapFacility F a b) < obj F then
        (true, swapFacility F a b) else localSearchSweepPairs obj F rest) := rfl

private lemma localSearchSweepPairs_spec [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (F : Finset J) :
    ∀ pairs : List (J × J),
      ((localSearchSweepPairs obj F pairs).1 = true ∧
        ∃ p ∈ pairs, obj (swapFacility F p.1 p.2) < obj F ∧
          (localSearchSweepPairs obj F pairs).2 = swapFacility F p.1 p.2) ∨
      ((localSearchSweepPairs obj F pairs).1 = false ∧
        (localSearchSweepPairs obj F pairs).2 = F ∧
        ∀ p ∈ pairs, ¬ obj (swapFacility F p.1 p.2) < obj F)
  | [] => Or.inr ⟨rfl, rfl, fun _ h ↦ by simp at h⟩
  | (a, b) :: rest => by
    classical
    rw [localSearchSweepPairs_cons]
    split_ifs with hlt
    · exact Or.inl ⟨rfl, (a, b), List.mem_cons_self, hlt, rfl⟩
    · rcases localSearchSweepPairs_spec obj F rest with
        ⟨ht, p, hp, hplt, heq⟩ | ⟨hf, heq, hall⟩
      · exact Or.inl ⟨ht, p, List.mem_cons_of_mem _ hp, hplt, heq⟩
      · refine Or.inr ⟨hf, heq, fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hlt
        · exact hall p hmem

/-- `localSearchSweepPairs` reports improvement iff some candidate pair strictly lowers `obj F`. -/
theorem localSearchSweepPairs_fst_eq_true_iff [DecidableEq J]
    {obj : Finset J → WithTop ℝ} {F : Finset J} {pairs : List (J × J)} :
    (localSearchSweepPairs obj F pairs).1 = true ↔
      ∃ p ∈ pairs, obj (swapFacility F p.1 p.2) < obj F := by
  rcases localSearchSweepPairs_spec obj F pairs with ⟨ht, p, hp, hlt, _⟩ | ⟨hf, _, hall⟩
  · exact ⟨fun _ ↦ ⟨p, hp, hlt⟩, fun _ ↦ ht⟩
  · exact ⟨fun h ↦ by rw [hf] at h; exact absurd h (by decide),
      fun ⟨p, hp, hlt⟩ ↦ absurd hlt (hall p hp)⟩

/-- `localSearchSweepPairs` never increases `obj`. -/
theorem localSearchSweepPairs_snd_le [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (F : Finset J) (pairs : List (J × J)) :
    obj (localSearchSweepPairs obj F pairs).2 ≤ obj F := by
  rcases localSearchSweepPairs_spec obj F pairs with ⟨_, p, _, hlt, heq⟩ | ⟨_, heq, _⟩
  · rw [heq]; exact le_of_lt hlt
  · rw [heq]

/-- When `localSearchSweepPairs` reports improvement, the objective strictly decreases. -/
theorem localSearchSweepPairs_snd_lt_of_fst [DecidableEq J] {obj : Finset J → WithTop ℝ}
    {F : Finset J} {pairs : List (J × J)}
    (h : (localSearchSweepPairs obj F pairs).1 = true) :
    obj (localSearchSweepPairs obj F pairs).2 < obj F := by
  rcases localSearchSweepPairs_spec obj F pairs with ⟨_, p, _, hlt, heq⟩ | ⟨hf, _, _⟩
  · rw [heq]; exact hlt
  · rw [hf] at h; exact absurd h (by decide)

/-- One Algorithm 1 step: ranks facilities via `rank F` and runs `localSearchSweepPairs` over
the resulting `(openList, closedList)` pairs. -/
noncomputable def localSearchStep [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (rank : Finset J → List J × List J) (F : Finset J) : Bool × Finset J :=
  let p := rank F
  localSearchSweepPairs obj F (localSearchCandidatePairs p.1 p.2)

lemma localSearchStep_def [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (rank : Finset J → List J × List J) (F : Finset J) :
    localSearchStep obj rank F =
      localSearchSweepPairs obj F (localSearchCandidatePairs (rank F).1 (rank F).2) := rfl

/-- Any valid ranking ensures `localSearchStep` preserves facility cardinality. -/
theorem localSearchStep_preserves_card [DecidableEq J]
    {obj : Finset J → WithTop ℝ} {rank : Finset J → List J × List J} {F : Finset J}
    (hRank : IsValidRanking F (rank F).1 (rank F).2) :
    (localSearchStep obj rank F).2.card = F.card := by
  rw [localSearchStep_def]
  rcases localSearchSweepPairs_spec obj F
      (localSearchCandidatePairs (rank F).1 (rank F).2) with
    ⟨_, ⟨a, b⟩, hab, _, heq⟩ | ⟨_, heq, _⟩
  · rw [mem_localSearchCandidatePairs_iff] at hab
    rw [heq]; exact swapFacility_card ((hRank.2.1 a).mp hab.1) ((hRank.2.2.2 b).mp hab.2)
  · rw [heq]

/-- `localSearchStep` never increases the objective value. -/
theorem localSearchStep_snd_le [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (rank : Finset J → List J × List J) (F : Finset J) :
    obj (localSearchStep obj rank F).2 ≤ obj F :=
  localSearchSweepPairs_snd_le obj F _

/-- When `localSearchStep` reports an improving swap, the objective strictly decreases. -/
theorem localSearchStep_snd_lt_of_fst [DecidableEq J] {obj : Finset J → WithTop ℝ}
    {rank : Finset J → List J × List J} {F : Finset J}
    (h : (localSearchStep obj rank F).1 = true) :
    obj (localSearchStep obj rank F).2 < obj F :=
  localSearchSweepPairs_snd_lt_of_fst h

/-- When `localSearchStep` finds no improvement, it returns the input facility set `F`. -/
theorem localSearchStep_snd_eq_of_fst_eq_false [DecidableEq J]
    {obj : Finset J → WithTop ℝ} {rank : Finset J → List J × List J} {F : Finset J}
    (h : (localSearchStep obj rank F).1 = false) :
    (localSearchStep obj rank F).2 = F := by
  rw [localSearchStep_def] at h ⊢
  rcases localSearchSweepPairs_spec obj F
      (localSearchCandidatePairs (rank F).1 (rank F).2) with ⟨ht, _⟩ | ⟨_, heq, _⟩
  · rw [ht] at h; exact absurd h (by decide)
  · exact heq

/-- Order invariance of Algorithm 1 termination: for any valid ranking `(rank F)`,
`localSearchStep` finds no improving swap if and only if `F` is a 1-swap local minimum. -/
theorem localSearchStep_fst_eq_false_iff_isOneSwapLocalMin [DecidableEq J]
    {obj : Finset J → WithTop ℝ} {rank : Finset J → List J × List J} {F : Finset J}
    (hRank : IsValidRanking F (rank F).1 (rank F).2) :
    (localSearchStep obj rank F).1 = false ↔ IsOneSwapLocalMin obj F := by
  rw [localSearchStep_def, Bool.eq_false_iff, ne_eq, localSearchSweepPairs_fst_eq_true_iff,
    isOneSwapLocalMin_iff]
  push Not
  simp only [mem_localSearchCandidatePairs_iff]
  exact ⟨fun hall a ha b hb ↦ hall (a, b) ⟨(hRank.2.1 a).mpr ha, (hRank.2.2.2 b).mpr hb⟩,
    fun hall ⟨a, b⟩ ⟨ha, hb⟩ ↦ hall a ((hRank.2.1 a).mp ha) b ((hRank.2.2.2 b).mp hb)⟩

/-- Fuel-bounded Algorithm 1 local search loop: iterates `localSearchStep` until no improving
1-swap exists (returning `(true, F*)`) or `fuel` is exhausted (returning `(false, F*)`). -/
noncomputable def localSearchLoop [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (rank : Finset J → List J × List J) : ℕ → Finset J → Bool × Finset J
  | 0, F => (false, F)
  | fuel + 1, F =>
    let r := localSearchStep obj rank F
    if r.1 then localSearchLoop obj rank fuel r.2 else (true, r.2)

@[simp, grind =]
theorem localSearchLoop_zero [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (rank : Finset J → List J × List J) (F : Finset J) :
    localSearchLoop obj rank 0 F = (false, F) := rfl

theorem localSearchLoop_succ [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (rank : Finset J → List J × List J) (fuel : ℕ) (F : Finset J) :
    localSearchLoop obj rank (fuel + 1) F =
      let r := localSearchStep obj rank F
      if r.1 then localSearchLoop obj rank fuel r.2 else (true, r.2) := rfl

/-- `localSearchLoop` preserves facility cardinality `k` when `rank` is valid on size-`k` sets. -/
theorem localSearchLoop_preserves_card [DecidableEq J]
    (obj : Finset J → WithTop ℝ) (rank : Finset J → List J × List J) {k : ℕ}
    (hRank : ∀ F, F.card = k → IsValidRanking F (rank F).1 (rank F).2) :
    ∀ (fuel : ℕ) {F : Finset J}, F.card = k → (localSearchLoop obj rank fuel F).2.card = k
  | 0, _, hF => hF
  | fuel + 1, F, hF => by
    rw [localSearchLoop_succ]; dsimp only
    have hStepCard : (localSearchStep obj rank F).2.card = k :=
      (localSearchStep_preserves_card (hRank F hF)).trans hF
    split_ifs
    · exact localSearchLoop_preserves_card obj rank hRank fuel hStepCard
    · exact hStepCard

/-- `localSearchLoop` never worsens the objective value. -/
theorem localSearchLoop_obj_le [DecidableEq J] (obj : Finset J → WithTop ℝ)
    (rank : Finset J → List J × List J) :
    ∀ (fuel : ℕ) (F : Finset J), obj (localSearchLoop obj rank fuel F).2 ≤ obj F
  | 0, _ => le_rfl
  | fuel + 1, F => by
    rw [localSearchLoop_succ]; dsimp only
    split_ifs
    · exact (localSearchLoop_obj_le obj rank fuel _).trans (localSearchStep_snd_le obj rank F)
    · exact localSearchStep_snd_le obj rank F

/-- Whenever `localSearchLoop` terminates (`fst = true`), its output is a 1-swap local minimum. -/
theorem localSearchLoop_isOneSwapLocalMin_of_fst [DecidableEq J]
    {obj : Finset J → WithTop ℝ} {rank : Finset J → List J × List J} {k : ℕ}
    (hRank : ∀ F, F.card = k → IsValidRanking F (rank F).1 (rank F).2) :
    ∀ {fuel : ℕ} {F : Finset J}, F.card = k →
      (localSearchLoop obj rank fuel F).1 = true →
      IsOneSwapLocalMin obj (localSearchLoop obj rank fuel F).2
  | 0, _, _, h => by simp at h
  | fuel + 1, F, hF, h => by
    rw [localSearchLoop_succ] at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢ with hr
    · have hStepCard : (localSearchStep obj rank F).2.card = k :=
        (localSearchStep_preserves_card (hRank F hF)).trans hF
      exact localSearchLoop_isOneSwapLocalMin_of_fst hRank hStepCard h
    · have hfalse := Bool.eq_false_iff.mpr hr
      rw [localSearchStep_snd_eq_of_fst_eq_false hfalse]
      exact (localSearchStep_fst_eq_false_iff_isOneSwapLocalMin (hRank F hF)).mp hfalse

private lemma localSearchLoop_converges_of_sublevel_ncard_le {J : Type*} [Finite J]
    [DecidableEq J] (obj : Finset J → WithTop ℝ) (rank : Finset J → List J × List J) {k : ℕ}
    (hRank : ∀ F, F.card = k → IsValidRanking F (rank F).1 (rank F).2) :
    ∀ (fuel : ℕ) {F : Finset J}, F.card = k →
      (obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj F}).ncard ≤ fuel →
      (localSearchLoop obj rank fuel F).1 = true
  | 0, F, hF, hcard => by
    have : Fintype J := Fintype.ofFinite J
    have hFin : (obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj F}).Finite := Set.toFinite _
    have hPos : 0 < (obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj F}).ncard :=
      (Set.ncard_pos hFin).mpr ⟨obj F, F, ⟨hF, le_rfl⟩, rfl⟩
    omega
  | fuel + 1, F, hF, hcard => by
    have : Fintype J := Fintype.ofFinite J
    rw [localSearchLoop_succ]; dsimp only
    split_ifs with hr
    · have hF' : (localSearchStep obj rank F).2.card = k :=
        (localSearchStep_preserves_card (hRank F hF)).trans hF
      have hlt : obj (localSearchStep obj rank F).2 < obj F := localSearchStep_snd_lt_of_fst hr
      have hFin : (obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj F}).Finite := Set.toFinite _
      have hSSub :
          obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj (localSearchStep obj rank F).2} ⊂
          obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj F} := by
        refine Set.ssubset_iff_subset_ne.mpr
          ⟨Set.image_mono fun _ hS ↦ ⟨And.left hS, (And.right hS).trans hlt.le⟩, fun heq ↦ ?_⟩
        have hMem :
            obj F ∈
              obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj (localSearchStep obj rank F).2} :=
          heq.symm ▸ ⟨F, ⟨hF, le_rfl⟩, rfl⟩
        rcases hMem with ⟨S, ⟨_, hSle⟩, hSeq⟩
        exact not_lt_of_ge (hSeq ▸ hSle) hlt
      have hCardLt := Set.ncard_lt_ncard hSSub hFin
      exact localSearchLoop_converges_of_sublevel_ncard_le obj rank hRank fuel hF' (by omega)
    · rfl

private lemma ncard_image_powersetCard_le [Fintype J] {α : Type*} (f : Finset J → α) (k : ℕ) :
    (f '' {S : Finset J | S.card = k}).ncard ≤ Nat.choose (Fintype.card J) k := by
  classical
  have hS : {S : Finset J | S.card = k} =
      ((Finset.univ.powersetCard k : Finset (Finset J)) : Set (Finset J)) := by
    ext S; simp [Finset.mem_powersetCard]
  have hFin : ({S : Finset J | S.card = k} : Set (Finset J)).Finite := Set.toFinite _
  calc
    (f '' {S : Finset J | S.card = k}).ncard
        ≤ ({S : Finset J | S.card = k} : Set (Finset J)).ncard := Set.ncard_image_le hFin
    _ = (Finset.univ.powersetCard k).card := by rw [hS, Set.ncard_coe_finset]
    _ = Nat.choose (Fintype.card J) k := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- Finite-state convergence of Algorithm 1: for any size-`k` initial facility set `F₀` and
any `fuel ≥ Nat.choose (Fintype.card J) k`, `localSearchLoop` terminates with `fst = true` at a
size-`k` 1-swap local minimum of objective at most `obj F₀`. -/
theorem localSearchLoop_converges_within_choose [Fintype J] [DecidableEq J]
    (obj : Finset J → WithTop ℝ) (rank : Finset J → List J × List J) {k fuel : ℕ}
    (hRank : ∀ F, F.card = k → IsValidRanking F (rank F).1 (rank F).2)
    {F₀ : Finset J} (hF₀ : F₀.card = k) (hFuel : Nat.choose (Fintype.card J) k ≤ fuel) :
    let res := localSearchLoop obj rank fuel F₀
    res.1 = true ∧ res.2.card = k ∧ obj res.2 ≤ obj F₀ ∧ IsOneSwapLocalMin obj res.2 := by
  have hSub : (obj '' {S : Finset J | S.card = k ∧ obj S ≤ obj F₀}).ncard ≤
      Nat.choose (Fintype.card J) k :=
    (Set.ncard_le_ncard (Set.image_mono fun _ hS ↦ And.left hS) (Set.toFinite _)).trans
      (ncard_image_powersetCard_le obj k)
  have hConv : (localSearchLoop obj rank fuel F₀).1 = true :=
    localSearchLoop_converges_of_sublevel_ncard_le obj rank hRank fuel hF₀ (hSub.trans hFuel)
  exact ⟨hConv, localSearchLoop_preserves_card obj rank hRank fuel hF₀,
    localSearchLoop_obj_le obj rank fuel F₀,
    localSearchLoop_isOneSwapLocalMin_of_fst hRank hF₀ hConv⟩

end LocalSearchAlgorithm

/-! ### Layer 3 VND bridge and end-to-end JFDLP soundness -/

section VndBridgeAndSoundness

open PaperLib

/-- Canonical 1-swap VND neighborhood family on `{F : Finset J // F.card = k}` indexed by
`Fin (Fintype.card (J × J))`: applies `swapFacility F.1 a b` when `a ∈ F.1` and `b ∉ F.1`,
and fixes `F` otherwise. -/
noncomputable def jfdlpVndNeighborhood {J : Type*} [Fintype J] [DecidableEq J] (k : ℕ) :
    Fin (Fintype.card (J × J)) → {F : Finset J // F.card = k} →
      {F : Finset J // F.card = k} :=
  fun idx F ↦
    let p := (Fintype.equivFin (J × J)).symm idx
    @dite {F' : Finset J // F'.card = k} (p.1 ∈ F.1 ∧ p.2 ∉ F.1) (Classical.propDecidable _)
      (fun h ↦ ⟨swapFacility F.1 p.1 p.2, (swapFacility_card h.1 h.2).trans F.2⟩)
      (fun _ ↦ F)

lemma jfdlpVndNeighborhood_def {J : Type*} [Fintype J] [DecidableEq J] (k : ℕ)
    (idx : Fin (Fintype.card (J × J))) (F : {F : Finset J // F.card = k}) :
    jfdlpVndNeighborhood k idx F =
      (let p := (Fintype.equivFin (J × J)).symm idx
      @dite {F' : Finset J // F'.card = k} (p.1 ∈ F.1 ∧ p.2 ∉ F.1) (Classical.propDecidable _)
        (fun h ↦ ⟨swapFacility F.1 p.1 p.2, (swapFacility_card h.1 h.2).trans F.2⟩)
        (fun _ ↦ F)) := rfl

/-- Evaluating `jfdlpVndNeighborhood` at `Fintype.equivFin (J × J) (a, b)` for a valid swap
`(a ∈ F.1, b ∉ F.1)` produces `swapFacility F.1 a b`. -/
theorem jfdlpVndNeighborhood_equiv_val {J : Type*} [Fintype J] [DecidableEq J] (k : ℕ)
    (F : {F : Finset J // F.card = k}) {a b : J} (ha : a ∈ F.1) (hb : b ∉ F.1) :
    (jfdlpVndNeighborhood k (Fintype.equivFin (J × J) (a, b)) F).1 = swapFacility F.1 a b := by
  classical
  rw [jfdlpVndNeighborhood_def]
  dsimp only
  rw [Equiv.symm_apply_apply]
  have hcond : a ∈ F.1 ∧ b ∉ F.1 := ⟨ha, hb⟩
  simp [hcond]

/-- `Optimization.IsLocalMinimum` with respect to `jfdlpVndNeighborhood k` coincides exactly with
1-swap local optimality `IsOneSwapLocalMin`. -/
theorem jfdlpVnd_isLocalMinimum_iff {J : Type*} [Fintype J] [DecidableEq J] (k : ℕ)
    (obj : Finset J → WithTop ℝ) (F : {F : Finset J // F.card = k}) :
    Optimization.IsLocalMinimum (fun S : {F : Finset J // F.card = k} ↦ obj S.1)
      (jfdlpVndNeighborhood k) F ↔ IsOneSwapLocalMin obj F.1 := by
  classical
  rw [Optimization.isLocalMinimum_iff, isOneSwapLocalMin_iff]
  constructor
  · intro h a ha b hb
    have hle := h (Fintype.equivFin (J × J) (a, b))
    rwa [jfdlpVndNeighborhood_equiv_val k F ha hb] at hle
  · intro h idx
    rw [jfdlpVndNeighborhood_def]
    dsimp only
    split_ifs with hcond
    · exact h _ hcond.1 _ hcond.2
    · exact le_rfl

/-- Bridge to `Optimization.vndLoop` / `Optimization.exists_vndLoop_converged_of_finite`:
ordered VND over `jfdlpVndNeighborhood k` on `{F : Finset J // F.card = k}` converges within
`Nat.choose (Fintype.card J) k` iterations to a 1-swap local minimum improving `obj F₀.1`. -/
theorem jfdlpVnd_converges {J : Type*} [Fintype J] [DecidableEq J] (k : ℕ)
    (obj : Finset J → WithTop ℝ) (F₀ : {F : Finset J // F.card = k}) :
    ∃ fuel ≤ Nat.choose (Fintype.card J) k,
      let res := Optimization.vndLoop (fun S : {F : Finset J // F.card = k} ↦ obj S.1)
        (jfdlpVndNeighborhood k) fuel F₀
      res.1 = true ∧ obj res.2.1 ≤ obj F₀.1 ∧ IsOneSwapLocalMin obj res.2.1 := by
  let f : {F : Finset J // F.card = k} → WithTop ℝ := fun S ↦ obj S.1
  let Feas : {F : Finset J // F.card = k} → Prop := fun _ ↦ True
  have hFin : (f '' {y | Feas y}).Finite := Set.toFinite _
  have hN : ∀ idx : Fin (Fintype.card (J × J)),
      ∀ y, Feas y → Feas (jfdlpVndNeighborhood k idx y) := fun _ _ _ ↦ trivial
  obtain ⟨fuel, hFuel, hConv, _, hLe, hMin⟩ :=
    Optimization.exists_vndLoop_converged_of_finite hFin hN (x := F₀) trivial
  have hSubCard : (f '' {y | Feas y}).ncard ≤ Nat.choose (Fintype.card J) k := by
    have heq : f '' {y | Feas y} = obj '' {S : Finset J | S.card = k} := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, f, Feas, true_and]
      exact ⟨fun ⟨S, hS⟩ ↦ ⟨S.1, S.2, hS⟩, fun ⟨S, hSk, hS⟩ ↦ ⟨⟨S, hSk⟩, hS⟩⟩
    rw [heq]
    exact ncard_image_powersetCard_le obj k
  refine ⟨fuel, hFuel.trans hSubCard, hConv, hLe, (jfdlpVnd_isLocalMinimum_iff k obj _).mp hMin⟩

/-- Reconstructing `openFacilities` from `combToBinaryY F` returns `F`. -/
theorem openFacilities_combToBinaryY {J : Type*} [Fintype J] (F : Finset J) :
    openFacilities (combToBinaryY F) = F := by
  classical
  ext j
  rw [mem_openFacilities_iff, combToBinaryY_eq_one_iff]

/-- End-to-end soundness of Algorithm 1 with Algorithm 2 (`fixedFacMedianOpt`) for the standard
$k$-median JFDLP: starting from any binary JFDLP-feasible `(x₀, y₀, z₀)`, running
`localSearchLoop` for at least `Nat.choose (Fintype.card J) k` iterations terminates at a
1-swap locally optimal facility set `F*` and admits a binary JFDLP-feasible solution
`(x*, y*, z*)` with `openFacilities y* = F*`, `medianObj c x* ≤ medianObj c x₀`, and
LP-optimal demand assignment for `F*`. -/
theorem jfdlpMedian_localSearch_sound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (c : I → J → ℝ) {d k C : ℕ} (rank : Finset J → List J × List J)
    (hRank : ∀ F, F.card = k → IsValidRanking F (rank F).1 (rank F).2)
    {fuel : ℕ} (hFuel : Nat.choose (Fintype.card J) k ≤ fuel)
    {x₀ : I → J → ℝ} {y₀ : J → ℝ} {z₀ : I → ℝ} (h₀ : IsJfdlpFeasible d k C x₀ y₀ z₀) :
    let F₀ := openFacilities y₀
    let res := localSearchLoop (fixedFacMedianOpt c d C) rank fuel F₀
    res.1 = true ∧
      IsOneSwapLocalMin (fixedFacMedianOpt c d C) res.2 ∧
      ∃ x_star y_star z_star,
        IsJfdlpFeasible d k C x_star y_star z_star ∧
        openFacilities y_star = res.2 ∧
        medianObj c x_star ≤ medianObj c x₀ ∧
        fixedFacMedianOpt c d C res.2 = (medianObj c x_star : WithTop ℝ) ∧
        ∀ x z, IsFixedFacMedianLPFeasible d C res.2 x z → medianObj c x_star ≤ medianObj c x := by
  intro F₀ res
  have hF₀ : F₀.card = k := h₀.card_openFacilities
  obtain ⟨hConv, hCard, hObjLe, hLocalMin⟩ :=
    localSearchLoop_converges_within_choose (fixedFacMedianOpt c d C) rank hRank hF₀ hFuel
  have hBounds := h₀.isJfdlpLPFeasible.bounds
  have hd : d ≤ Fintype.card I := hBounds.1
  have hCap₀ : d ≤ C * F₀.card := by rw [hF₀]; exact hBounds.2.2
  have hCapStar : d ≤ C * res.2.card := by rw [hCard]; exact hBounds.2.2
  obtain ⟨x₀_opt, z₀_opt, _, hOpt₀⟩ := fixedFacMedianOpt_exists_attaining c hd hCap₀
  have hIP₀ : IsFixedFacMedianIPFeasible d C F₀ x₀ z₀ := by
    rw [isFixedFacMedianIPFeasible_iff_isJfdlpFeasible, hF₀, ← h₀.eq_combToBinaryY]; exact h₀
  have hOpt₀Le : fixedFacMedianOpt c d C F₀ ≤ (medianObj c x₀ : WithTop ℝ) := by
    rw [hOpt₀, WithTop.coe_le_coe]
    exact ((fixedFacMedianOpt_eq_coe_iff c d C F₀ (medianObj c x₀_opt)).mp hOpt₀).2 x₀ z₀ hIP₀
  obtain ⟨x_star, z_star, hIP_star, hLPMin⟩ := alg2_exists_binary_optimal c hd hCapStar
  have hOptStar : fixedFacMedianOpt c d C res.2 = (medianObj c x_star : WithTop ℝ) :=
    (fixedFacMedianOpt_eq_coe_iff c d C res.2 (medianObj c x_star)).mpr
      ⟨⟨x_star, z_star, hIP_star, rfl⟩, fun x z hx ↦ hLPMin x z hx.1⟩
  have hJfdlpStar : IsJfdlpFeasible d k C x_star (combToBinaryY res.2) z_star := by
    rw [← hCard, ← isFixedFacMedianIPFeasible_iff_isJfdlpFeasible]; exact hIP_star
  have hMedLe : medianObj c x_star ≤ medianObj c x₀ := by
    rw [← WithTop.coe_le_coe, ← hOptStar]; exact hObjLe.trans hOpt₀Le
  exact ⟨hConv, hLocalMin, x_star, combToBinaryY res.2, z_star, hJfdlpStar,
    openFacilities_combToBinaryY res.2, hMedLe, hOptStar, hLPMin⟩

/-- End-to-end soundness of Algorithm 1 with non-colocated Algorithm 2
(`fixedFacMedianOptNonColoc`) on `I = J`: starting from any non-colocated binary JFDLP-feasible
`(x₀, y₀, z₀)`, running `localSearchLoop` for at least `Nat.choose (Fintype.card J) k`
iterations terminates at a 1-swap locally optimal facility set `F*` and admits a non-colocated
binary JFDLP-feasible `(x*, y*, z*)` with `openFacilities y* = F*` and
`medianObj c x* ≤ medianObj c x₀`. -/
theorem jfdlpMedian_nonColocated_localSearch_sound {J : Type*} [Fintype J] [DecidableEq J]
    (c : J → J → ℝ) {d k C : ℕ} (rank : Finset J → List J × List J)
    (hRank : ∀ F, F.card = k → IsValidRanking F (rank F).1 (rank F).2)
    {fuel : ℕ} (hFuel : Nat.choose (Fintype.card J) k ≤ fuel)
    {x₀ : J → J → ℝ} {y₀ z₀ : J → ℝ}
    (h₀ : IsJfdlpFeasible d k C x₀ y₀ z₀) (hnc₀ : IsNonColocated y₀ z₀) :
    let F₀ := openFacilities y₀
    let res := localSearchLoop (fixedFacMedianOptNonColoc c d C) rank fuel F₀
    res.1 = true ∧
      IsOneSwapLocalMin (fixedFacMedianOptNonColoc c d C) res.2 ∧
      ∃ x_star y_star z_star,
        IsJfdlpFeasible d k C x_star y_star z_star ∧
        IsNonColocated y_star z_star ∧
        openFacilities y_star = res.2 ∧
        medianObj c x_star ≤ medianObj c x₀ ∧
        fixedFacMedianOptNonColoc c d C res.2 = (medianObj c x_star : WithTop ℝ) ∧
        ∀ x z, IsFixedFacMedianLPFeasible d C res.2 x z → (∀ j ∈ res.2, z j = 0) →
          medianObj c x_star ≤ medianObj c x := by
  intro F₀ res
  have hF₀ : F₀.card = k := h₀.card_openFacilities
  obtain ⟨hConv, hCard, hObjLe, hLocalMin⟩ :=
    localSearchLoop_converges_within_choose (fixedFacMedianOptNonColoc c d C) rank hRank hF₀ hFuel
  have hBounds := h₀.isJfdlpLPFeasible.nonColocated_bounds hnc₀
  have hdk₀ : d + F₀.card ≤ Fintype.card J := by rw [hF₀]; exact hBounds.1
  have hCap₀ : d ≤ C * F₀.card := by rw [hF₀]; exact hBounds.2
  have hdRemStar : d ≤ (Finset.univ \ res.2).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hCard]
    have hkLe : k ≤ Fintype.card J := by omega
    omega
  have hCapStar : d ≤ C * res.2.card := by rw [hCard]; exact hBounds.2
  obtain ⟨x₀_opt, z₀_opt, _, _, hOpt₀⟩ :=
    fixedFacMedianOptNonColoc_exists_attaining c hdk₀ hCap₀
  have hIP₀ : IsFixedFacMedianIPFeasible d C F₀ x₀ z₀ := by
    rw [isFixedFacMedianIPFeasible_iff_isJfdlpFeasible, hF₀, ← h₀.eq_combToBinaryY]; exact h₀
  have hncF₀ : ∀ j ∈ F₀, z₀ j = 0 := by
    rw [← isNonColocated_combToBinaryY_iff_eq_zero F₀ h₀.isJfdlpLPFeasible.2.2.1,
      ← h₀.eq_combToBinaryY]; exact hnc₀
  have hOpt₀Le : fixedFacMedianOptNonColoc c d C F₀ ≤ (medianObj c x₀ : WithTop ℝ) := by
    rw [hOpt₀, WithTop.coe_le_coe]
    exact ((fixedFacMedianOptNonColoc_eq_coe_iff c d C F₀ (medianObj c x₀_opt)).mp hOpt₀).2
      x₀ z₀ hIP₀ hncF₀
  obtain ⟨x_star, z_star, hIP_star, hnc_star, hLPMin⟩ :=
    alg2_nonColocated_exists_binary_optimal c hdRemStar hCapStar
  have hOptStar : fixedFacMedianOptNonColoc c d C res.2 = (medianObj c x_star : WithTop ℝ) :=
    (fixedFacMedianOptNonColoc_eq_coe_iff c d C res.2 (medianObj c x_star)).mpr
      ⟨⟨x_star, z_star, hIP_star, hnc_star, rfl⟩, fun x z hx hnc ↦ hLPMin x z hx.1 hnc⟩
  have hJfdlpStar : IsJfdlpFeasible d k C x_star (combToBinaryY res.2) z_star := by
    rw [← hCard, ← isFixedFacMedianIPFeasible_iff_isJfdlpFeasible]; exact hIP_star
  have hncStar : IsNonColocated (combToBinaryY res.2) z_star :=
    (isNonColocated_combToBinaryY_iff_eq_zero res.2 hIP_star.1.2.1).mpr hnc_star
  have hMedLe : medianObj c x_star ≤ medianObj c x₀ := by
    rw [← WithTop.coe_le_coe, ← hOptStar]; exact hObjLe.trans hOpt₀Le
  exact ⟨hConv, hLocalMin, x_star, combToBinaryY res.2, z_star, hJfdlpStar, hncStar,
    openFacilities_combToBinaryY res.2, hMedLe, hOptStar, hLPMin⟩

end VndBridgeAndSoundness

end Papers.arxiv_2211_12587
