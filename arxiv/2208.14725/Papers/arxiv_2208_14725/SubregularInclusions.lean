module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Dassow, Bianca Truthe, "On the
   Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
   Languages", arXiv:2208.14725, https://arxiv.org/abs/2208.14725, DOI:
   https://doi.org/10.4204/EPTCS.367.5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14725.Defs

import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Subregular Language Family Inclusions and Structural Decompositions

This module proves the inclusion relations (`⊆`) among the subregular language families in
Figure 1 of Dassow and Truthe (`arXiv:2208.14725`, `main.tex:304-575`) that do not require
ordered-automaton constructions (which live in `OrderedAutomata.lean`), together with two
structural decomposition theorems needed for contextual grammars:

- `slt_decompose_succ`: every language in `SLT k` decomposes as the union of a language in
  `SLT (k + 1)` and a finite set of words of length `k + 1`.
- `regular_eq_finite_union_uf`: every regular language over a finite alphabet is a finite union
  of union-free languages.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

/-! ## Finite Sets of Bounded-Length Words -/

/-- The finite set `U^k` of all words over `U` of exact length `k`. -/
def wordsOfLength [DecidableEq α] (U : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => U.biUnion (fun a ↦ (wordsOfLength U k).image (fun w ↦ a :: w))

theorem mem_wordsOfLength [DecidableEq α] {U : Finset α} {k : ℕ} {w : List α} :
    w ∈ wordsOfLength U k ↔ w ∈ alphabetStar U ∧ w.length = k := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLength, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨nil_mem_alphabetStar U, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  | succ k ih =>
    simp only [wordsOfLength, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro ⟨a, haU, u, ⟨huU, hlen⟩, rfl⟩
      refine ⟨mem_alphabetStar.mpr (fun c hc ↦ ?_), by simp [hlen]⟩
      rcases List.mem_cons.mp hc with rfl | hcu
      · exact haU
      · exact mem_alphabetStar.mp huU c hcu
    · rintro ⟨hwU, hlen⟩
      cases w with
      | nil => simp at hlen
      | cons a u =>
        refine ⟨a, mem_alphabetStar.mp hwU a (by simp), u,
          ⟨mem_alphabetStar.mpr (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_cons_of_mem a hc)),
            by simpa using hlen⟩, rfl⟩

/-- The finite set `U^{< k}` of all words over `U` of length strictly less than `k`. -/
def wordsOfLengthLt [DecidableEq α] (U : Finset α) (k : ℕ) : Finset (List α) :=
  (Finset.range k).biUnion (wordsOfLength U)

theorem mem_wordsOfLengthLt [DecidableEq α] {U : Finset α} {k : ℕ} {w : List α} :
    w ∈ wordsOfLengthLt U k ↔ w ∈ alphabetStar U ∧ w.length < k := by
  simp only [wordsOfLengthLt, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨m, hmk, hwU, rfl⟩
    exact ⟨hwU, hmk⟩
  · rintro ⟨hwU, hwk⟩
    exact ⟨w.length, hwk, hwU, rfl⟩

/-! ## Elementary Inclusions -/

theorem fin_subset_nil : (FIN (α := α)) ⊆ NIL := by
  intro L hL
  rw [mem_fin_iff] at hL
  rw [mem_nil_iff]
  rcases hL with ⟨U, hU⟩
  rw [isFiniteOn_iff] at hU
  exact ⟨U, isNilpotentOn_iff.mpr ⟨hU.1, Or.inl hU.2⟩⟩

theorem nil_not_mem_mon : ({[]} : Language α) ∉ MON := by
  intro h
  obtain ⟨U, hU⟩ := mem_mon_iff.mp h
  obtain ⟨a, ha⟩ := (isMonoidalOn_iff.mp hU).1
  have hmem : [a] ∈ ({[]} : Language α) := by
    rw [(isMonoidalOn_iff.mp hU).2]
    exact mem_alphabetStar.mpr (fun c hc ↦ by
      simp only [List.mem_singleton] at hc; exact hc ▸ ha)
  simp at hmem

theorem mon_disjoint_fin : Disjoint (MON (α := α)) FIN := by
  rw [Set.disjoint_iff]
  rintro L ⟨hMon, hFin⟩
  obtain ⟨U, hU⟩ := mem_mon_iff.mp hMon
  obtain ⟨⟨a, ha⟩, rfl⟩ := isMonoidalOn_iff.mp hU
  obtain ⟨_, hFinOn⟩ := mem_fin_iff.mp hFin
  have hfin := (isFiniteOn_iff.mp hFinOn).2
  have hinj : Function.Injective (fun n : ℕ ↦ List.replicate n a) := by
    intro m n h
    simpa using congrArg List.length h
  refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact mem_alphabetStar.mpr (fun c hc ↦ (List.mem_replicate.mp hc).2 ▸ ha)

theorem mon_subset_nil : (MON (α := α)) ⊆ NIL := by
  intro L hL
  rw [mem_mon_iff] at hL
  rw [mem_nil_iff]
  rcases hL with ⟨U, hU⟩
  rcases isMonoidalOn_iff.mp hU with ⟨_, rfl⟩
  refine ⟨U, isNilpotentOn_iff.mpr ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw), Or.inr ?_⟩⟩
  rw [sdiff_self]
  exact Set.finite_empty

theorem mon_subset_suf : (MON (α := α)) ⊆ SUF := by
  intro L hL
  rw [mem_mon_iff] at hL
  rw [mem_suf_iff]
  rcases hL with ⟨U, hU⟩
  rcases isMonoidalOn_iff.mp hU with ⟨_, rfl⟩
  refine ⟨U, isSuffixClosedOn_iff.mpr
    ⟨isRegularOn_iff.mpr ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw), isRegular_alphabetStar U⟩,
      fun x y hxy ↦ (append_mem_alphabetStar.mp hxy).2⟩⟩

theorem mon_subset_comm : (MON (α := α)) ⊆ COMM := by
  intro L hL
  rw [mem_mon_iff] at hL
  rw [mem_comm_iff]
  rcases hL with ⟨U, hU⟩
  rcases isMonoidalOn_iff.mp hU with ⟨_, rfl⟩
  refine ⟨U, isCommutativeOn_iff.mpr
    ⟨isRegularOn_iff.mpr ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw), isRegular_alphabetStar U⟩,
      fun w₁ w₂ hperm hw₁ ↦ mem_alphabetStar.mpr
        (fun a ha ↦ mem_alphabetStar.mp hw₁ a (hperm.mem_iff.mpr ha))⟩⟩

theorem comm_subset_circ : (COMM (α := α)) ⊆ CIRC := by
  intro L hL
  rw [mem_comm_iff] at hL
  rw [mem_circ_iff]
  rcases hL with ⟨U, hU⟩
  rw [isCommutativeOn_iff] at hU
  exact ⟨U, isCircularOn_iff.mpr
    ⟨hU.1, fun u v huv ↦ hU.2 (u ++ v) (v ++ u) List.perm_append_comm huv⟩⟩

theorem circ_subset_reg : (CIRC (α := α)) ⊆ REG := by
  intro L hL
  rw [mem_circ_iff] at hL
  rw [mem_reg_iff]
  rcases hL with ⟨U, hU⟩
  exact ⟨U, (isCircularOn_iff.mp hU).1⟩

theorem ps_subset_reg : (PS (α := α)) ⊆ REG := by
  intro L hL
  rw [mem_ps_iff] at hL
  rw [mem_reg_iff]
  rcases hL with ⟨U, hU⟩
  exact ⟨U, (isPowerSeparatingOn_iff.mp hU).1⟩

theorem nc_subset_ps : (NC (α := α)) ⊆ PS := by
  intro L hL
  rw [mem_nc_iff] at hL
  rw [mem_ps_iff]
  rcases hL with ⟨U, hU⟩
  rcases isNonCountingOn_iff.mp hU with ⟨hreg, k, hk, hnc⟩
  refine ⟨U, isPowerSeparatingOn_iff.mpr ⟨hreg, k, hk, fun x ↦ ?_⟩⟩
  have hstep : ∀ n : ℕ, k ≤ n → (wordPow x n ∈ L ↔ wordPow x k ∈ L) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : wordPow x (k + (d + 1)) = [] ++ wordPow x (k + 1) ++ wordPow x d := by
        simp only [List.nil_append, ← wordPow_add]
        congr 1
        omega
      have h2 : wordPow x (k + d) = [] ++ wordPow x k ++ wordPow x d := by
        simp only [List.nil_append, ← wordPow_add]
      rw [h1, ← hnc [] x (wordPow x d), ← h2]
      exact ih (Nat.le_add_right k d)
  by_cases hx : wordPow x k ∈ L
  · exact Or.inr (fun n hn ↦ (hstep n hn).mpr hx)
  · exact Or.inl (fun n hn hmem ↦ hx ((hstep n hn).mp hmem))

theorem nil_subset_def : (NIL (α := α)) ⊆ DEF := by
  classical
  intro L hL
  rw [mem_nil_iff] at hL
  rw [mem_def_iff]
  rcases hL with ⟨U, hU⟩
  rcases isNilpotentOn_iff.mp hU with ⟨hOver, hfin | hcofin⟩
  · refine ⟨U, isDefiniteOn_iff.mpr ⟨hfin.toFinset, ∅, ?_, by simp, ?_⟩⟩
    · intro w hw
      exact overAlphabet_iff.mp hOver w (hfin.mem_toFinset.mp hw)
    · ext w
      change w ∈ L ↔ w ∈ (hfin.toFinset : Set (List α)) ∨
        ∃ u ∈ alphabetStar U, ∃ b ∈ (∅ : Finset (List α)), w = u ++ b
      simp [hfin.mem_toFinset]
      rfl
  · let C : Finset (List α) := hcofin.toFinset
    let k : ℕ := C.sup List.length + 1
    let A : Finset (List α) := (wordsOfLengthLt U k).filter (fun w ↦ w ∈ L)
    let B : Finset (List α) := wordsOfLength U k
    have hkC : ∀ w ∈ C, w.length < k := by
      intro w hw
      have hle : w.length ≤ C.sup List.length := Finset.le_sup (f := List.length) hw
      omega
    refine ⟨U, isDefiniteOn_iff.mpr ⟨A, B, ?_, ?_, ?_⟩⟩
    · intro w hw
      exact (mem_wordsOfLengthLt.mp (Finset.mem_filter.mp hw).1).1
    · intro w hw
      exact (mem_wordsOfLength.mp hw).1
    · ext w
      change w ∈ L ↔ w ∈ (A : Set (List α)) ∨ ∃ u ∈ alphabetStar U, ∃ b ∈ B, w = u ++ b
      constructor
      · intro hwL
        have hwU := overAlphabet_iff.mp hOver w hwL
        by_cases hlen : w.length < k
        · exact Or.inl (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨mem_wordsOfLengthLt.mpr ⟨hwU, hlen⟩, hwL⟩))
        · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
          refine Or.inr ⟨w.take (w.length - k),
            mem_alphabetStar.mpr (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_take ha)),
            w.drop (w.length - k), ?_, (List.take_append_drop (w.length - k) w).symm⟩
          refine mem_wordsOfLength.mpr
            ⟨mem_alphabetStar.mpr (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_drop ha)),
              ?_⟩
          simp only [List.length_drop]
          omega
      · rintro (hwA | ⟨u, huU, b, hbB, rfl⟩)
        · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hwA)).2
        · have ⟨hbU, hblen⟩ := mem_wordsOfLength.mp hbB
          have hubU : u ++ b ∈ alphabetStar U := append_mem_alphabetStar.mpr ⟨huU, hbU⟩
          by_contra hnotL
          have hmemC : u ++ b ∈ C := hcofin.mem_toFinset.mpr ⟨hubU, hnotL⟩
          have hlt := hkC (u ++ b) hmemC
          simp only [List.length_append, hblen] at hlt
          omega

theorem comb_subset_def : (COMB (α := α)) ⊆ DEF := by
  classical
  intro L hL
  rw [mem_comb_iff] at hL
  rw [mem_def_iff]
  rcases hL with ⟨U, hU⟩
  rcases isCombinationalOn_iff.mp hU with ⟨X, hXU, rfl⟩
  let B : Finset (List α) := X.image (fun a ↦ [a])
  refine ⟨U, isDefiniteOn_iff.mpr ⟨∅, B, by simp, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨a, haX, rfl⟩ := Finset.mem_image.mp hw
    apply mem_alphabetStar.mpr
    intro c hc
    simp only [List.mem_singleton] at hc
    exact hc ▸ hXU haX
  · ext w
    change (∃ u ∈ alphabetStar U, ∃ a ∈ X, w = u ++ [a]) ↔
      w ∈ ((∅ : Finset (List α)) : Set (List α)) ∨ ∃ u ∈ alphabetStar U, ∃ b ∈ B, w = u ++ b
    simp [B]

/-! ## Union-Free Languages: `MON ⊆ UF ⊆ REG` and Regular Decomposition -/

private def starProductExpr {β : Type*} : List (RegularExpression β) → RegularExpression β
  | [] => .epsilon
  | r :: rs => .comp (.star r) (starProductExpr rs)

private theorem isUnionFreeExpr_starProductExpr {β : Type*} {rs : List (RegularExpression β)}
    (hrs : ∀ r ∈ rs, IsUnionFreeExpr r) : IsUnionFreeExpr (starProductExpr rs) := by
  induction rs with
  | nil => exact isUnionFreeExpr_epsilon
  | cons r rs ih =>
    rw [starProductExpr, isUnionFreeExpr_comp_iff, isUnionFreeExpr_star]
    exact ⟨hrs r (by simp), ih (fun s hs ↦ hrs s (List.mem_cons_of_mem r hs))⟩

private theorem starProductExpr_star_matches' {β : Type*} (rs : List (RegularExpression β)) :
    (RegularExpression.star (starProductExpr rs)).matches' =
      (⨆ r ∈ rs, r.matches')∗ := by
  have h1_star : ∀ ss : List (RegularExpression β),
      ([] : List β) ∈ (starProductExpr ss).matches' := by
    intro ss
    induction ss with
    | nil => exact rfl
    | cons t ts iht =>
      change [] ∈ (RegularExpression.star t * starProductExpr ts).matches'
      rw [RegularExpression.matches'_mul, RegularExpression.matches'_star]
      exact ⟨[], Language.nil_mem_kstar _, [], iht, rfl⟩
  have hsub : ∀ r ∈ rs, ∀ w : List β, w ∈ r.matches' → w ∈ (starProductExpr rs).matches' := by
    intro r hr
    induction rs with
    | nil => simp at hr
    | cons s ss ih =>
      rcases List.mem_cons.mp hr with rfl | hmem
      · intro w hw
        change w ∈ (RegularExpression.star r * starProductExpr ss).matches'
        rw [RegularExpression.matches'_mul, RegularExpression.matches'_star]
        refine ⟨w, ?_, [], h1_star ss, by simp⟩
        exact Language.mem_kstar.mpr
          ⟨[w], by simp, fun y hy ↦ by simp only [List.mem_singleton] at hy; exact hy ▸ hw⟩
      · intro w hw
        change w ∈ (RegularExpression.star s * starProductExpr ss).matches'
        rw [RegularExpression.matches'_mul, RegularExpression.matches'_star]
        exact ⟨[], Language.nil_mem_kstar _, w, ih hmem w hw, rfl⟩
  have hsup : ∀ w : List β, w ∈ (starProductExpr rs).matches' →
      w ∈ (⨆ r ∈ rs, r.matches')∗ := by
    clear hsub
    induction rs with
    | nil =>
      intro w hw
      have hw' : w = [] := hw
      subst hw'
      exact Language.nil_mem_kstar _
    | cons s ss ih =>
      intro w hw
      change w ∈ (RegularExpression.star s * starProductExpr ss).matches' at hw
      rw [RegularExpression.matches'_mul, RegularExpression.matches'_star] at hw
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      have hu' : u ∈ (⨆ r ∈ (s :: ss), r.matches')∗ := by
        obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hu
        refine Language.mem_kstar.mpr ⟨L, rfl, fun y hy ↦ ?_⟩
        rw [Language.mem_iSup]
        exact ⟨s, by rw [Language.mem_iSup]; exact ⟨by simp, hL y hy⟩⟩
      have hv' : v ∈ (⨆ r ∈ (s :: ss), r.matches')∗ := by
        obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp (ih v hv)
        refine Language.mem_kstar.mpr ⟨L, rfl, fun y hy ↦ ?_⟩
        have hy' := hL y hy
        rw [Language.mem_iSup] at hy' ⊢
        rcases hy' with ⟨r, hr⟩
        rw [Language.mem_iSup] at hr
        rcases hr with ⟨hrmem, hyr⟩
        exact ⟨r, by rw [Language.mem_iSup]; exact ⟨List.mem_cons_of_mem s hrmem, hyr⟩⟩
      obtain ⟨Lu, rfl, hLu⟩ := Language.mem_kstar.mp hu'
      obtain ⟨Lv, rfl, hLv⟩ := Language.mem_kstar.mp hv'
      refine Language.mem_kstar.mpr ⟨Lu ++ Lv, by simp, fun y hy ↦ ?_⟩
      rcases List.mem_append.mp hy with hyu | hyv
      · exact hLu y hyu
      · exact hLv y hyv
  rw [RegularExpression.matches'_star]
  ext w
  constructor
  · intro hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    have hL' : ∀ y ∈ L, y ∈ (⨆ r ∈ rs, r.matches')∗ := fun y hy ↦ hsup y (hL y hy)
    clear hL hw
    induction L with
    | nil => exact Language.nil_mem_kstar _
    | cons x xs ih =>
      obtain ⟨Lx, hxEq, hLx⟩ := Language.mem_kstar.mp (hL' x (by simp))
      obtain ⟨Lxs, hxsEq, hLxs⟩ :=
        Language.mem_kstar.mp (ih (fun y hy ↦ hL' y (List.mem_cons_of_mem x hy)))
      refine Language.mem_kstar.mpr ⟨Lx ++ Lxs, by simp [hxEq, hxsEq], fun y hy ↦ ?_⟩
      rcases List.mem_append.mp hy with h1 | h2
      · exact hLx y h1
      · exact hLxs y h2
  · intro hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    refine Language.mem_kstar.mpr ⟨L, rfl, fun y hy ↦ ?_⟩
    have hy' := hL y hy
    rw [Language.mem_iSup] at hy'
    rcases hy' with ⟨r, hr⟩
    rw [Language.mem_iSup] at hr
    rcases hr with ⟨hrmem, hyr⟩
    exact hsub r hrmem y hyr

private def toUnionFreeList {β : Type*} :
    RegularExpression β → List (RegularExpression β)
  | .zero => []
  | .epsilon => [.epsilon]
  | .char a => [.char a]
  | .plus r s => toUnionFreeList r ++ toUnionFreeList s
  | .comp r s =>
    (toUnionFreeList r).flatMap (fun u ↦ (toUnionFreeList s).map (fun v ↦ .comp u v))
  | .star r => [.star (starProductExpr (toUnionFreeList r))]

private theorem isUnionFreeExpr_toUnionFreeList {β : Type*} (r : RegularExpression β) :
    ∀ u ∈ toUnionFreeList r, IsUnionFreeExpr u := by
  induction r with
  | zero => intro u hu; simp [toUnionFreeList] at hu
  | epsilon =>
    intro u hu; simp only [toUnionFreeList, List.mem_singleton] at hu; subst hu
    exact isUnionFreeExpr_epsilon
  | char a =>
    intro u hu; simp only [toUnionFreeList, List.mem_singleton] at hu; subst hu
    exact isUnionFreeExpr_char a
  | plus r s ihr ihs =>
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact ihr u h
    · exact ihs u h
  | comp r s ihr ihs =>
    intro u hu
    simp only [toUnionFreeList, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact (isUnionFreeExpr_comp_iff u₁ u₂).mpr ⟨ihr u₁ hu₁, ihs u₂ hu₂⟩
  | star r ihr =>
    intro u hu
    simp only [toUnionFreeList, List.mem_singleton] at hu
    subst hu
    rw [isUnionFreeExpr_star]
    exact isUnionFreeExpr_starProductExpr ihr

private theorem matches'_eq_biSup_toUnionFreeList {β : Type*} (r : RegularExpression β) :
    r.matches' = ⨆ u ∈ toUnionFreeList r, u.matches' := by
  induction r with
  | zero =>
    ext w
    simp only [toUnionFreeList, RegularExpression.matches', Language.notMem_zero,
      RegularExpression.zero_def, Language.mem_iSup, List.not_mem_nil,
      IsEmpty.exists_iff, exists_const]
  | epsilon =>
    ext w
    simp [toUnionFreeList]
  | char a =>
    ext w
    simp [toUnionFreeList]
  | plus r s ihr ihs =>
    ext w
    change w ∈ (r + s).matches' ↔ _
    rw [RegularExpression.matches'_add, Language.mem_add, ihr, ihs]
    simp only [toUnionFreeList, Language.mem_iSup, List.mem_append]
    constructor
    · rintro (⟨u, hu, hwu⟩ | ⟨u, hu, hwu⟩)
      · exact ⟨u, Or.inl hu, hwu⟩
      · exact ⟨u, Or.inr hu, hwu⟩
    · rintro ⟨u, hu | hu, hwu⟩
      · exact Or.inl ⟨u, hu, hwu⟩
      · exact Or.inr ⟨u, hu, hwu⟩
  | comp r s ihr ihs =>
    ext w
    change w ∈ (r * s).matches' ↔ _
    rw [RegularExpression.matches'_mul, Language.mem_mul, ihr, ihs]
    simp only [toUnionFreeList, Language.mem_iSup, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, ⟨u₁, hu₁, hxu₁⟩, y, ⟨u₂, hu₂, hyu₂⟩, rfl⟩
      refine ⟨.comp u₁ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, ?_⟩
      change x ++ y ∈ (u₁ * u₂).matches'
      rw [RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨x, hxu₁, y, hyu₂, rfl⟩
    · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, hwu⟩
      change w ∈ (u₁ * u₂).matches' at hwu
      rw [RegularExpression.matches'_mul, Language.mem_mul] at hwu
      rcases hwu with ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, ⟨u₁, hu₁, hx⟩, y, ⟨u₂, hu₂, hy⟩, rfl⟩
  | star r ihr =>
    ext w
    rw [RegularExpression.matches'_star, ihr, ← starProductExpr_star_matches']
    simp [toUnionFreeList]

/-- Every regular language over a finite alphabet `U` is a finite union of union-free languages
over `U`. -/
theorem regular_eq_finite_union_uf {U : Finset α} {L : Language α} (hL : IsRegularOn U L) :
    ∃ Ls : List (Language α),
      (∀ M ∈ Ls, IsUnionFreeOn U M) ∧
      L = {w : List α | ∃ M ∈ Ls, w ∈ M} := by
  classical
  rcases isRegularOn_iff.mp hL with ⟨hOver, hReg⟩
  let L_sub : Language (↑U) := {u : List ↑U | u.map Subtype.val ∈ L}
  have hLsub_reg : L_sub.IsRegular := by
    obtain ⟨σ, hfin, M, hM⟩ := hReg
    let M' : DFA (↑U) σ := M.comap Subtype.val
    refine ⟨σ, hfin, M', ?_⟩
    ext u
    have hfold : ∀ (s : σ) (l : List ↑U), M'.evalFrom s l = M.evalFrom s (l.map Subtype.val) := by
      intro s l
      induction l generalizing s with
      | nil => rfl
      | cons x xs ih => exact ih (M.step s x.1)
    change M'.evalFrom M.start u ∈ M.accept ↔ u.map Subtype.val ∈ L
    rw [hfold M.start u, ← hM]
    rfl
  obtain ⟨r, hr⟩ := (Cslib.Language.IsRegular.iff_regex (l := L_sub)).mp hLsub_reg
  let us := toUnionFreeList r
  refine ⟨us.map (fun u ↦ Language.map Subtype.val u.matches'), ?_, ?_⟩
  · intro M hM
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hM
    refine isUnionFreeOn_iff.mpr ⟨overAlphabet_iff.mpr (fun w hw ↦ ?_), u,
      isUnionFreeExpr_toUnionFreeList r u hu, rfl⟩
    rcases hw with ⟨v, _, rfl⟩
    apply mem_alphabetStar.mpr
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.2
  · ext w
    change w ∈ L ↔ ∃ M ∈ us.map (fun u ↦ Language.map Subtype.val u.matches'), w ∈ M
    simp only [List.mem_map]
    constructor
    · intro hwL
      let u_sub : List ↑U :=
        w.pmap (fun a ha ↦ ⟨a, ha⟩) (mem_alphabetStar.mp (overAlphabet_iff.mp hOver w hwL))
      have hmap : u_sub.map Subtype.val = w := by
        have haux : ∀ (l : List α) (hl : ∀ a ∈ l, a ∈ U),
            (l.pmap (fun a ha ↦ (⟨a, ha⟩ : ↑U)) hl).map Subtype.val = l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.pmap, List.map_cons]
            exact congrArg (List.cons x) (ih (fun a ha ↦ hl a (List.mem_cons_of_mem x ha)))
        exact haux w (mem_alphabetStar.mp (overAlphabet_iff.mp hOver w hwL))
      have hu_mem : u_sub ∈ r.matches' := by
        rw [← hr]
        change u_sub.map Subtype.val ∈ L
        rw [hmap]
        exact hwL
      rw [matches'_eq_biSup_toUnionFreeList r, Language.mem_iSup] at hu_mem
      rcases hu_mem with ⟨u, hu⟩
      rw [Language.mem_iSup] at hu
      rcases hu with ⟨huus, huin⟩
      exact ⟨Language.map Subtype.val u.matches', ⟨u, huus, rfl⟩, ⟨u_sub, huin, hmap⟩⟩
    · rintro ⟨_, ⟨u, huus, rfl⟩, ⟨v, hvu, rfl⟩⟩
      have hv : v ∈ r.matches' := by
        rw [matches'_eq_biSup_toUnionFreeList r, Language.mem_iSup]
        exact ⟨u, by rw [Language.mem_iSup]; exact ⟨huus, hvu⟩⟩
      rw [← hr] at hv
      exact hv

theorem mon_subset_uf : (MON (α := α)) ⊆ UF := by
  classical
  intro L hL
  rw [mem_mon_iff] at hL
  rw [mem_uf_iff]
  rcases hL with ⟨U, hU⟩
  rcases isMonoidalOn_iff.mp hU with ⟨_, rfl⟩
  let rs : List (RegularExpression (↑U)) := U.attach.toList.map RegularExpression.char
  let r : RegularExpression (↑U) := .star (starProductExpr rs)
  refine ⟨U, isUnionFreeOn_iff.mpr ⟨overAlphabet_iff.mpr (fun _ hw ↦ hw), r, ?_, ?_⟩⟩
  · rw [isUnionFreeExpr_star]
    refine isUnionFreeExpr_starProductExpr (fun s hs ↦ ?_)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
    exact isUnionFreeExpr_char a
  · ext w
    simp only [r, starProductExpr_star_matches']
    constructor
    · intro hw
      let u_sub : List ↑U := w.pmap (fun a ha ↦ ⟨a, ha⟩) (mem_alphabetStar.mp hw)
      have hmap : u_sub.map Subtype.val = w := by
        have haux : ∀ (l : List α) (hl : ∀ a ∈ l, a ∈ U),
            (l.pmap (fun a ha ↦ (⟨a, ha⟩ : ↑U)) hl).map Subtype.val = l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.pmap, List.map_cons]
            exact congrArg (List.cons x) (ih (fun a ha ↦ hl a (List.mem_cons_of_mem x ha)))
        exact haux w (mem_alphabetStar.mp hw)
      refine ⟨u_sub, ?_, hmap⟩
      refine Language.mem_kstar.mpr ⟨u_sub.map (fun a ↦ [a]), ?_, ?_⟩
      · have hflat : ∀ l : List ↑U, l = (l.map (fun a ↦ [a])).flatten := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ih => rw [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
        exact hflat u_sub
      · intro y hy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
        rw [Language.mem_iSup]
        refine ⟨.char a, ?_⟩
        rw [Language.mem_iSup]
        refine ⟨List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_attach U a), rfl⟩, ?_⟩
        rw [RegularExpression.matches'_char]
        rfl
    · rintro ⟨u, _, rfl⟩
      apply mem_alphabetStar.mpr
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact b.2

theorem uf_subset_reg : (UF (α := α)) ⊆ REG := by
  intro L hL
  rw [mem_uf_iff] at hL
  rw [mem_reg_iff]
  rcases hL with ⟨U, hU⟩
  rcases isUnionFreeOn_iff.mp hU with ⟨hOver, r, _, rfl⟩
  exact ⟨U, isRegularOn_iff.mpr ⟨hOver,
    Cslib.Language.IsRegular.map Subtype.val (Cslib.Language.IsRegular.regex r)⟩⟩

/-! ## Strictly Locally Testable Inclusions (`MON`, `COMB`, `DEF`, `SLT_k`, `SLT`, `NC`, `REG`) -/

/-- Helper: if a word of length `≥ k` has its `k`-prefix, all interior `k`-infixes, and its
`k`-suffix in `U*`, then the entire word lies in `U*`. -/
private theorem mem_alphabetStar_of_slt_factors {U : Finset α} {k : ℕ} {w : List α}
    (hk : 1 ≤ k) (hge : k ≤ w.length)
    (hB : w.take k ∈ alphabetStar U)
    (hI : ∀ j : ℕ, 1 ≤ j → j + k < w.length → (w.drop j).take k ∈ alphabetStar U)
    (hE : w.drop (w.length - k) ∈ alphabetStar U) :
    w ∈ alphabetStar U := by
  apply mem_alphabetStar.mpr
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  by_cases hik : i < k
  · apply mem_alphabetStar.mp hB
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hik, hge], by simp⟩
  · by_cases hiE : w.length - k ≤ i
    · apply mem_alphabetStar.mp hE
      rw [List.mem_iff_getElem]
      exact ⟨i - (w.length - k), by simp only [List.length_drop]; omega, by
        simp [List.getElem_drop, Nat.add_sub_of_le hiE]⟩
    · have hj1 : 1 ≤ i := by omega
      have hj2 : i + k < w.length := by omega
      apply mem_alphabetStar.mp (hI i hj1 hj2)
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp only [List.length_take, List.length_drop]; omega, by simp⟩

theorem mon_subset_slt {k : ℕ} (hk : 1 ≤ k) : (MON (α := α)) ⊆ SLT k := by
  classical
  intro L hL
  rw [mem_mon_iff] at hL
  rw [mem_slt_iff]
  rcases hL with ⟨U, hU⟩
  rcases isMonoidalOn_iff.mp hU with ⟨_, rfl⟩
  refine ⟨U, isSLTOn_iff.mpr ⟨hk, overAlphabet_iff.mpr (fun _ hw ↦ hw),
    wordsOfLength U k, wordsOfLength U k, wordsOfLength U k, wordsOfLengthLt U k,
    fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLengthLt.mp hw, ?_⟩⟩
  ext w
  by_cases hlen : w.length < k
  · rw [mem_sltLanguage_of_lt hlen]
    simp [mem_wordsOfLengthLt, hlen]
  · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
    rw [mem_sltLanguage_of_ge hge]
    simp only [Finset.mem_coe, mem_wordsOfLength, List.length_take, List.length_drop,
      min_eq_left hge]
    constructor
    · intro hwU
      refine ⟨⟨mem_alphabetStar.mpr
          (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_take ha)), trivial⟩,
        fun j _ hj2 ↦ ⟨mem_alphabetStar.mpr
          (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_drop (List.mem_of_mem_take ha))),
          by omega⟩,
        ⟨mem_alphabetStar.mpr (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_drop ha)),
          by omega⟩⟩
    · rintro ⟨⟨hB, _⟩, hI, ⟨hE, _⟩⟩
      exact mem_alphabetStar_of_slt_factors hk hge hB (fun j hj1 hj2 ↦ (hI j hj1 hj2).1) hE

theorem mon_subset_slt1 : (MON (α := α)) ⊆ SLT 1 :=
  mon_subset_slt (le_refl 1)

theorem comb_subset_slt {k : ℕ} (hk : 1 ≤ k) : (COMB (α := α)) ⊆ SLT k := by
  classical
  intro L hL
  rw [mem_comb_iff] at hL
  rw [mem_slt_iff]
  rcases hL with ⟨U, hU⟩
  rcases isCombinationalOn_iff.mp hU with ⟨X, hXU, rfl⟩
  let L₀ : Language α := {w : List α | ∃ u ∈ alphabetStar U, ∃ a ∈ X, w = u ++ [a]}
  let B := wordsOfLength U k
  let I := wordsOfLength U k
  let E := (wordsOfLength U k).filter (fun w ↦ w ∈ L₀)
  let F := (wordsOfLengthLt U k).filter (fun w ↦ w ∈ L₀)
  have hOver : OverAlphabet U L₀ :=
    isCombinationalOn_overAlphabet (isCombinationalOn_iff.mpr ⟨X, hXU, rfl⟩)
  refine ⟨U, isSLTOn_iff.mpr ⟨hk, hOver, B, I, E, F,
    fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLengthLt.mp (Finset.mem_filter.mp hw).1, ?_⟩⟩
  ext w
  by_cases hlen : w.length < k
  · rw [mem_sltLanguage_of_lt hlen]
    simp only [F, Finset.mem_coe, Finset.mem_filter, mem_wordsOfLengthLt]
    exact ⟨fun hw ↦ ⟨⟨overAlphabet_iff.mp hOver w hw, hlen⟩, hw⟩, fun hw ↦ hw.2⟩
  · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
    rw [mem_sltLanguage_of_ge hge]
    simp only [B, I, E, Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength,
      List.length_take, List.length_drop, min_eq_left hge]
    constructor
    · rintro ⟨u, huU, a, haX, rfl⟩
      have hwU : u ++ [a] ∈ alphabetStar U :=
        append_mem_alphabetStar.mpr ⟨huU, mem_alphabetStar.mpr (fun c hc ↦ by
          simp only [List.mem_singleton] at hc; exact hc ▸ hXU haX)⟩
      refine ⟨⟨mem_alphabetStar.mpr
          (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_take hc)), trivial⟩,
        fun j _ hj2 ↦ ⟨mem_alphabetStar.mpr
          (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_drop (List.mem_of_mem_take hc))),
          by omega⟩,
        ⟨⟨mem_alphabetStar.mpr (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_drop hc)),
          by omega⟩, ?_⟩⟩
      have hdrop : (u ++ [a]).drop ((u ++ [a]).length - k) =
          u.drop ((u ++ [a]).length - k) ++ [a] := by
        rw [List.drop_append_of_le_length]
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hdrop]
      exact ⟨u.drop ((u ++ [a]).length - k),
        mem_alphabetStar.mpr (fun c hc ↦ mem_alphabetStar.mp huU c (List.mem_of_mem_drop hc)),
        a, haX, rfl⟩
    · rintro ⟨⟨hB, _⟩, hI, ⟨⟨hE, _⟩, ⟨u, huU, a, haX, hEq⟩⟩⟩
      have hwU : w ∈ alphabetStar U :=
        mem_alphabetStar_of_slt_factors hk hge hB (fun j hj1 hj2 ↦ (hI j hj1 hj2).1) hE
      refine ⟨w.take (w.length - k) ++ u, ?_, a, haX, ?_⟩
      · exact append_mem_alphabetStar.mpr
          ⟨mem_alphabetStar.mpr (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_take hc)),
            huU⟩
      · rw [List.append_assoc, ← hEq, List.take_append_drop]

theorem comb_subset_slt1 : (COMB (α := α)) ⊆ SLT 1 :=
  comb_subset_slt (le_refl 1)

/-- Inclusion half of **Lemma 2.4 (`l-def-slt`, `main.tex:379-425`)**: `DEF ⊆ SLT`. -/
theorem def_subset_sltAll : (DEF (α := α)) ⊆ SLTAll := by
  classical
  intro L hL
  rw [mem_def_iff] at hL
  rw [mem_sltAll_iff]
  rcases hL with ⟨U, hU⟩
  rcases isDefiniteOn_iff.mp hU with ⟨A, B, hA, hB, rfl⟩
  let L₀ : Language α :=
    (((A : Set (List α)) ∪ {w : List α | ∃ u ∈ alphabetStar U, ∃ b ∈ B, w = u ++ b} :
      Set (List α)) : Language α)
  let k : ℕ := (A ∪ B).sup List.length + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hkA : ∀ w ∈ A, w.length < k := fun w hw ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (Finset.mem_union_left B hw))
  have hkB : ∀ w ∈ B, w.length < k := fun w hw ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (Finset.mem_union_right A hw))
  have hOver : OverAlphabet U L₀ :=
    isDefiniteOn_overAlphabet (isDefiniteOn_iff.mpr ⟨A, B, hA, hB, rfl⟩)
  let B' := wordsOfLength U k
  let I' := wordsOfLength U k
  let E' := (wordsOfLength U k).filter
    (fun w ↦ ∃ u ∈ alphabetStar U, ∃ b ∈ B, w = u ++ b)
  let F' := (wordsOfLengthLt U k).filter (fun w ↦ w ∈ L₀)
  refine ⟨U, isSLTAllOn_iff.mpr ⟨k, hk1, isSLTOn_iff.mpr ⟨hk1, hOver, B', I', E', F',
    fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLength.mp hw,
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLengthLt.mp (Finset.mem_filter.mp hw).1, ?_⟩⟩⟩
  ext w
  by_cases hlen : w.length < k
  · rw [mem_sltLanguage_of_lt hlen]
    simp only [F', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLengthLt]
    exact ⟨fun hw ↦ ⟨⟨overAlphabet_iff.mp hOver w hw, hlen⟩, hw⟩, fun hw ↦ hw.2⟩
  · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
    rw [mem_sltLanguage_of_ge hge]
    simp only [B', I', E', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength,
      List.length_take, List.length_drop, min_eq_left hge]
    constructor
    · intro hwL
      have hwU := overAlphabet_iff.mp hOver w hwL
      rcases hwL with hwA | ⟨u, huU, b, hbB, rfl⟩
      · exact False.elim (Nat.not_lt_of_ge hge (hkA w hwA))
      · refine ⟨⟨mem_alphabetStar.mpr
            (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_take hc)), trivial⟩,
          fun j _ hj2 ↦ ⟨mem_alphabetStar.mpr
            (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_drop (List.mem_of_mem_take hc))),
            by omega⟩,
          ⟨⟨mem_alphabetStar.mpr
            (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_drop hc)), by omega⟩, ?_⟩⟩
        have hblt : b.length < k := hkB b hbB
        have hdrop : (u ++ b).drop ((u ++ b).length - k) =
            u.drop ((u ++ b).length - k) ++ b := by
          rw [List.drop_append_of_le_length]
          simp only [List.length_append]
          omega
        rw [hdrop]
        exact ⟨u.drop ((u ++ b).length - k),
          mem_alphabetStar.mpr (fun c hc ↦ mem_alphabetStar.mp huU c (List.mem_of_mem_drop hc)),
          b, hbB, rfl⟩
    · rintro ⟨⟨hBw, _⟩, hIw, ⟨⟨hEw, _⟩, ⟨u, huU, b, hbB, hEq⟩⟩⟩
      have hwU : w ∈ alphabetStar U :=
        mem_alphabetStar_of_slt_factors hk1 hge hBw (fun j hj1 hj2 ↦ (hIw j hj1 hj2).1) hEw
      refine Or.inr ⟨w.take (w.length - k) ++ u, ?_, b, hbB, ?_⟩
      · exact append_mem_alphabetStar.mpr
          ⟨mem_alphabetStar.mpr (fun c hc ↦ mem_alphabetStar.mp hwU c (List.mem_of_mem_take hc)),
            huU⟩
      · rw [List.append_assoc, ← hEq, List.take_append_drop]

theorem slt_subset_sltAll {k : ℕ} (hk : 1 ≤ k) : (SLT (α := α) k) ⊆ SLTAll := by
  intro L hL
  rw [mem_slt_iff] at hL
  rw [mem_sltAll_iff]
  rcases hL with ⟨U, hSLT⟩
  exact ⟨U, isSLTAllOn_iff.mpr ⟨k, hk, hSLT⟩⟩

/-- **SLT decomposition into `SLT (k + 1)` plus a finite set of length-`(k + 1)` words**:
For any `k ≥ 1` and `L ∈ SLT k` over `U`, there exist `L_core` in `SLT (k + 1)` over `U`
and a finite set `D ⊆ U^{k+1}` such that `L = L_core ∪ D`. -/
theorem slt_decompose_succ {k : ℕ} {U : Finset α} {L : Language α}
    (hSLT : IsSLTOn k U L) :
    ∃ (L_core : Language α) (D : Finset (List α)),
      IsSLTOn (k + 1) U L_core ∧
      (∀ w ∈ D, w ∈ alphabetStar U ∧ w.length = k + 1) ∧
      L = {w : List α | w ∈ L_core ∨ w ∈ D} := by
  classical
  rcases isSLTOn_iff.mp hSLT with ⟨hk, hOver, B, I, E, F, hB, hI, hE, hF, rfl⟩
  let L₀ := sltLanguage k (B : Set (List α)) (I : Set (List α))
    (E : Set (List α)) (F : Set (List α))
  let B' := (wordsOfLength U (k + 1)).filter (fun w ↦ w.take k ∈ B ∧ w.drop 1 ∈ I)
  let I' := (wordsOfLength U (k + 1)).filter (fun w ↦ w.take k ∈ I ∧ w.drop 1 ∈ I)
  let E' := (wordsOfLength U (k + 1)).filter (fun w ↦ w.take k ∈ I ∧ w.drop 1 ∈ E)
  let F' := (wordsOfLengthLt U (k + 1)).filter (fun w ↦ w ∈ L₀)
  let L_core := sltLanguage (k + 1) (B' : Set (List α)) (I' : Set (List α))
    (E' : Set (List α)) (F' : Set (List α))
  let D := (wordsOfLength U (k + 1)).filter (fun w ↦ w ∈ L₀ ∧ w ∉ L_core)
  have hCoreSub : ∀ w ∈ L_core, w ∈ L₀ := by
    intro w hw
    by_cases hlen : w.length < k + 1
    · rw [mem_sltLanguage_of_lt hlen] at hw
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    · have hge : k + 1 ≤ w.length := Nat.le_of_not_lt hlen
      rw [mem_sltLanguage_of_ge hge] at hw
      rcases hw with ⟨hwB', hwI', hwE'⟩
      simp only [B', E', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength] at hwB' hwE'
      rw [mem_sltLanguage_of_ge (Nat.le_of_succ_le hge)]
      have htake : (w.take (k + 1)).take k = w.take k := by
        rw [List.take_take, min_eq_left (Nat.le_succ k)]
      have hdropE : (w.drop (w.length - (k + 1))).drop 1 = w.drop (w.length - k) := by
        rw [List.drop_drop]
        congr 1
        omega
      refine ⟨htake ▸ hwB'.2.1, fun j hj1 hj2 ↦ ?_, hdropE ▸ hwE'.2.2⟩
      by_cases hjEq : j = 1
      · subst hjEq
        have hdropB : (w.take (k + 1)).drop 1 = (w.drop 1).take k := by
          rw [List.drop_take, Nat.add_sub_cancel]
        exact hdropB ▸ hwB'.2.2
      · by_cases hjLast : j + (k + 1) < w.length
        · have hI'j := hwI' j hj1 hjLast
          simp only [I', Finset.mem_coe, Finset.mem_filter] at hI'j
          have htk : ((w.drop j).take (k + 1)).take k = (w.drop j).take k := by
            rw [List.take_take, min_eq_left (Nat.le_succ k)]
          exact htk ▸ hI'j.2.1
        · have hjval : j = w.length - (k + 1) := by omega
          subst hjval
          exact hwE'.2.1
  have hCoreOver : OverAlphabet U L_core :=
    overAlphabet_iff.mpr (fun w hw ↦ overAlphabet_iff.mp hOver w (hCoreSub w hw))
  refine ⟨L_core, D, isSLTOn_iff.mpr ⟨by omega, hCoreOver, B', I', E', F',
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLengthLt.mp (Finset.mem_filter.mp hw).1, rfl⟩,
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1, ?_⟩
  ext w
  constructor
  · intro hw
    by_cases hcore : w ∈ L_core
    · exact Or.inl hcore
    · have hwU := overAlphabet_iff.mp hOver w hw
      by_cases hlen : w.length < k + 1
      · exfalso
        apply hcore
        rw [mem_sltLanguage_of_lt hlen]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_wordsOfLengthLt.mpr ⟨hwU, hlen⟩, hw⟩)
      · by_cases hEq : w.length = k + 1
        · exact Or.inr (Finset.mem_filter.mpr ⟨mem_wordsOfLength.mpr ⟨hwU, hEq⟩, hw, hcore⟩)
        · exfalso
          apply hcore
          have hge1 : k + 1 ≤ w.length := by omega
          have hw' := (mem_sltLanguage_of_ge (by omega : k ≤ w.length)).mp hw
          rw [mem_sltLanguage_of_ge hge1]
          refine ⟨?_, ?_, ?_⟩
          · simp only [B', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength]
            refine ⟨⟨mem_alphabetStar.mpr
                (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_take ha)), by simp [hge1]⟩,
              ?_, ?_⟩
            · rw [List.take_take, min_eq_left (Nat.le_succ k)]
              exact hw'.1
            · rw [List.drop_take, Nat.add_sub_cancel]
              exact hw'.2.1 1 (le_refl 1) (by omega)
          · intro j hj1 hj2
            simp only [I', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength]
            refine ⟨⟨mem_alphabetStar.mpr
                (fun a ha ↦ mem_alphabetStar.mp hwU a
                  (List.mem_of_mem_drop (List.mem_of_mem_take ha))),
              by simp only [List.length_take, List.length_drop]; omega⟩, ?_, ?_⟩
            · rw [List.take_take, min_eq_left (Nat.le_succ k)]
              exact hw'.2.1 j hj1 (by omega)
            · rw [List.drop_take, Nat.add_sub_cancel, List.drop_drop]
              have hidx : 1 + j = j + 1 := Nat.add_comm 1 j
              simpa only [Nat.add_comm] using
                Finset.mem_coe.mp (hw'.2.1 (j + 1) (by omega) (by omega))
          · simp only [E', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength]
            refine ⟨⟨mem_alphabetStar.mpr
                (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_drop ha)),
              by simp only [List.length_drop]; omega⟩, ?_, ?_⟩
            · exact hw'.2.1 (w.length - (k + 1)) (by omega) (by omega)
            · rw [List.drop_drop]
              have hidx : w.length - (k + 1) + 1 = w.length - k := by omega
              rw [hidx]
              exact hw'.2.2
  · rintro (hcore | hD)
    · exact hCoreSub w hcore
    · exact (Finset.mem_filter.mp hD).2.1

/-- **Repaired SLT hierarchy inclusion**: for all `k ≥ 1` and `k' ≥ k + 2`, `SLT k ⊆ SLT k'`.
(Note that `SLT k ⊆ SLT (k + 1)` fails for every `k ≥ 1`, as proved in
`SubregularHierarchy.lean`.) -/
theorem slt_subset_slt_of_add_two_le {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k + 2 ≤ k') :
    (SLT (α := α) k) ⊆ SLT k' := by
  classical
  intro L hL
  rw [mem_slt_iff] at hL ⊢
  rcases hL with ⟨U, hSLT⟩
  rcases isSLTOn_iff.mp hSLT with ⟨_, hOver, B, I, E, F, hB, hI, hE, hF, rfl⟩
  let L₀ := sltLanguage k (B : Set (List α)) (I : Set (List α))
    (E : Set (List α)) (F : Set (List α))
  let B' := (wordsOfLength U k').filter (fun w ↦
    w.take k ∈ B ∧ ∀ j : ℕ, 1 ≤ j → j + k < k' → (w.drop j).take k ∈ I)
  let I' := (wordsOfLength U k').filter (fun w ↦
    ∀ j : ℕ, j + k ≤ k' → (w.drop j).take k ∈ I)
  let E' := (wordsOfLength U k').filter (fun w ↦
    (∀ j : ℕ, 1 ≤ j → j + k < k' → (w.drop j).take k ∈ I) ∧
    w.drop (k' - k) ∈ E)
  let F' := (wordsOfLengthLt U k').filter (fun w ↦ w ∈ L₀)
  refine ⟨U, isSLTOn_iff.mpr ⟨by omega, hOver, B', I', E', F',
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1,
    fun _ hw ↦ mem_wordsOfLengthLt.mp (Finset.mem_filter.mp hw).1, ?_⟩⟩
  ext w
  by_cases hlen : w.length < k'
  · rw [mem_sltLanguage_of_lt hlen]
    simp only [F', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLengthLt]
    exact ⟨fun hw ↦ ⟨⟨overAlphabet_iff.mp hOver w hw, hlen⟩, hw⟩, fun hw ↦ hw.2⟩
  · have hge' : k' ≤ w.length := Nat.le_of_not_lt hlen
    have hge : k ≤ w.length := by omega
    rw [mem_sltLanguage_of_ge hge, mem_sltLanguage_of_ge hge']
    constructor
    · rintro ⟨hwB, hwI, hwE⟩
      have hwU : w ∈ alphabetStar U :=
        overAlphabet_iff.mp hOver w ((mem_sltLanguage_of_ge hge).mpr ⟨hwB, hwI, hwE⟩)
      refine ⟨?_, ?_, ?_⟩
      · simp only [B', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength]
        refine ⟨⟨mem_alphabetStar.mpr
            (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_take ha)), by simp [hge']⟩,
          ?_, ?_⟩
        · rw [List.take_take, min_eq_left (by omega)]
          exact hwB
        · intro j hj1 hj2
          rw [List.drop_take, List.take_take, min_eq_left (by omega)]
          exact hwI j hj1 (by omega)
      · intro j hj1 hj2
        simp only [I', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength]
        refine ⟨⟨mem_alphabetStar.mpr
            (fun a ha ↦ mem_alphabetStar.mp hwU a
              (List.mem_of_mem_drop (List.mem_of_mem_take ha))),
          by simp only [List.length_take, List.length_drop]; omega⟩, ?_⟩
        intro r hr
        rw [List.drop_take, List.take_take, min_eq_left (by omega), List.drop_drop]
        simpa only [Nat.add_comm] using Finset.mem_coe.mp (hwI (r + j) (by omega) (by omega))
      · simp only [E', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength]
        refine ⟨⟨mem_alphabetStar.mpr
            (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_drop ha)),
          by simp only [List.length_drop]; omega⟩, ?_, ?_⟩
        · intro j hj1 hj2
          rw [List.drop_drop]
          simpa only [Nat.add_comm] using
            Finset.mem_coe.mp (hwI (j + (w.length - k')) (by omega) (by omega))
        · rw [List.drop_drop]
          have hidx : w.length - k' + (k' - k) = w.length - k := by omega
          rw [hidx]
          exact hwE
    · rintro ⟨hwB', hwI', hwE'⟩
      simp only [B', E', Finset.mem_coe, Finset.mem_filter, mem_wordsOfLength] at hwB' hwE'
      refine ⟨?_, ?_, ?_⟩
      · have htk := hwB'.2.1
        rw [List.take_take, min_eq_left (by omega)] at htk
        exact htk
      · intro j hj1 hj2
        by_cases hjL : j + k < k'
        · have h := hwB'.2.2 j hj1 hjL
          rw [List.drop_take, List.take_take, min_eq_left (by omega)] at h
          exact h
        · by_cases hjR : w.length - k' + 1 ≤ j
          · have h := hwE'.2.1 (j - (w.length - k')) (by omega) (by omega)
            rw [List.drop_drop] at h
            have hidx : w.length - k' + (j - (w.length - k')) = j := by omega
            rwa [hidx] at h
          · by_cases hjMid : j + k' < w.length
            · have hI'j := hwI' j hj1 hjMid
              simp only [I', Finset.mem_coe, Finset.mem_filter] at hI'j
              have h0 := hI'j.2 0 (by omega)
              simp only [List.drop_zero, List.take_take] at h0
              rw [min_eq_left (by omega)] at h0
              exact h0
            · have hstart1 : 1 ≤ w.length - k' - 1 := by omega
              have hstart2 : (w.length - k' - 1) + k' < w.length := by omega
              have hI'j := hwI' (w.length - k' - 1) hstart1 hstart2
              simp only [I', Finset.mem_coe, Finset.mem_filter] at hI'j
              have hr : (j - (w.length - k' - 1)) + k ≤ k' := by omega
              have h0 := hI'j.2 (j - (w.length - k' - 1)) hr
              rw [List.drop_take, List.take_take, min_eq_left (by omega), List.drop_drop] at h0
              have hidx : w.length - k' - 1 + (j - (w.length - k' - 1)) = j := by omega
              rwa [hidx] at h0
      · have hE := hwE'.2.2
        rw [List.drop_drop] at hE
        have hidx : w.length - k' + (k' - k) = w.length - k := by omega
        rwa [hidx] at hE

theorem slt_subset_reg {k : ℕ} : (SLT (α := α) k) ⊆ REG := by
  classical
  intro L hL
  rw [mem_slt_iff] at hL
  rw [mem_reg_iff]
  rcases hL with ⟨U, hSLT⟩
  rcases isSLTOn_iff.mp hSLT with ⟨hk, hOver, B, I, E, F, hB, hI, hE, hF, rfl⟩
  let L_F : Language α := (F : Set (List α))
  let B_L : Language α := (B : Set (List α))
  let E_L : Language α := (E : Set (List α))
  let L_B : Language α := B_L * alphabetStar U
  let L_E : Language α := alphabetStar U * E_L
  let Uplus : Language α := alphabetStar U - 1
  let badI : Finset (List α) := (wordsOfLength U k) \ I
  let badI_L : Language α := (badI : Set (List α))
  let L_bad : Language α := Uplus * badI_L * Uplus
  have hEq : sltLanguage k (B : Set (List α)) (I : Set (List α))
      (E : Set (List α)) (F : Set (List α)) =
      L_F + (L_B ⊓ L_E ⊓ L_badᶜ ⊓ alphabetStar U) := by
    ext w
    change w ∈ sltLanguage k _ _ _ _ ↔
      w ∈ L_F ∨ (((w ∈ L_B ∧ w ∈ L_E) ∧ w ∉ L_bad) ∧ w ∈ alphabetStar U)
    by_cases hlen : w.length < k
    · rw [mem_sltLanguage_of_lt hlen]
      constructor
      · exact Or.inl
      · rintro (hwF | ⟨⟨⟨hwB, _⟩, _⟩, _⟩)
        · exact hwF
        · simp only [L_B, B_L] at hwB
          rcases hwB with ⟨u, huB, v, _, rfl⟩
          have hulen := (hB u huB).2
          simp only [List.length_append] at hlen
          omega
    · have hge : k ≤ w.length := Nat.le_of_not_lt hlen
      rw [mem_sltLanguage_of_ge hge]
      constructor
      · rintro ⟨hwB, hwI, hwE⟩
        have hwU : w ∈ alphabetStar U :=
          overAlphabet_iff.mp hOver w ((mem_sltLanguage_of_ge hge).mpr ⟨hwB, hwI, hwE⟩)
        refine Or.inr ⟨⟨⟨?_, ?_⟩, ?_⟩, hwU⟩
        · simp only [L_B, B_L]
          exact ⟨w.take k, hwB, w.drop k,
            mem_alphabetStar.mpr (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_drop ha)),
            List.take_append_drop k w⟩
        · simp only [L_E, E_L]
          exact ⟨w.take (w.length - k),
            mem_alphabetStar.mpr (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_take ha)),
            w.drop (w.length - k), hwE, List.take_append_drop (w.length - k) w⟩
        · intro hbad
          simp only [L_bad, badI_L, Language.mem_mul] at hbad
          rcases hbad with ⟨uv, ⟨u, hu, v, hv, rfl⟩, t, ht, hEqw⟩
          have hu_ne : u ≠ [] := fun hnil ↦ hu.2 hnil
          have ht_ne : t ≠ [] := fun hnil ↦ ht.2 hnil
          have hv_mem := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
          have hvlen : v.length = k := (mem_wordsOfLength.mp hv_mem.1).2
          have hu_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu_ne
          have ht_pos : 1 ≤ t.length := List.length_pos_of_ne_nil ht_ne
          have hlt : u.length + k < w.length := by
            rw [← hEqw]
            simp only [List.length_append, hvlen]
            omega
          have hsub : (w.drop u.length).take k = v := by
            rw [← hEqw, List.append_assoc, List.drop_left,
              List.take_append_of_le_length (by omega), ← hvlen, List.take_length]
          exact hv_mem.2 (hsub ▸ hwI u.length hu_pos hlt)
      · rintro (hwF | ⟨⟨⟨hwB, hwE⟩, hnotBad⟩, hwU⟩)
        · exact False.elim (Nat.not_lt_of_ge hge (hF w hwF).2)
        · refine ⟨?_, ?_, ?_⟩
          · simp only [L_B, B_L] at hwB
            rcases hwB with ⟨u, huB, v, _, rfl⟩
            have hulen := (hB u huB).2
            rw [List.take_append_of_le_length (by omega), ← hulen, List.take_length]
            exact huB
          · intro j hj1 hj2
            by_contra hnotI
            apply hnotBad
            have hsubU : (w.drop j).take k ∈ alphabetStar U :=
              mem_alphabetStar.mpr
                (fun a ha ↦ mem_alphabetStar.mp hwU a
                  (List.mem_of_mem_drop (List.mem_of_mem_take ha)))
            have hsublen : ((w.drop j).take k).length = k := by
              simp only [List.length_take, List.length_drop]; omega
            have hbad : (w.drop j).take k ∈ badI :=
              Finset.mem_sdiff.mpr ⟨mem_wordsOfLength.mpr ⟨hsubU, hsublen⟩, hnotI⟩
            have hu_mem : w.take j ∈ Uplus := by
              refine ⟨mem_alphabetStar.mpr
                (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_take ha)), ?_⟩
              intro hnil
              have := congrArg List.length hnil
              simp only [List.length_take, List.length_nil] at this
              omega
            have ht_mem : w.drop (j + k) ∈ Uplus := by
              refine ⟨mem_alphabetStar.mpr
                (fun a ha ↦ mem_alphabetStar.mp hwU a (List.mem_of_mem_drop ha)), ?_⟩
              intro hnil
              have := congrArg List.length hnil
              simp only [List.length_drop, List.length_nil] at this
              omega
            simp only [L_bad, badI_L, Language.mem_mul]
            refine ⟨w.take j ++ (w.drop j).take k, ⟨w.take j, hu_mem, (w.drop j).take k,
              Finset.mem_coe.mpr hbad, rfl⟩, w.drop (j + k), ht_mem, ?_⟩
            rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
          · simp only [L_E, E_L] at hwE
            rcases hwE with ⟨u, _, v, hvE, rfl⟩
            have hvlen := (hE v hvE).2
            have hidx : (u ++ v).length - k = u.length := by
              simp only [List.length_append, hvlen]; omega
            rw [hidx, List.drop_left]
            exact hvE
  refine ⟨U, isRegularOn_iff.mpr ⟨hOver, ?_⟩⟩
  rw [hEq]
  have hLF : L_F.IsRegular := isRegular_of_finite (Finset.finite_toSet F)
  have hLB : L_B.IsRegular :=
    Cslib.Language.IsRegular.mul (isRegular_of_finite (L := B_L) (Finset.finite_toSet B))
      (isRegular_alphabetStar U)
  have hLE : L_E.IsRegular :=
    Cslib.Language.IsRegular.mul (isRegular_alphabetStar U)
      (isRegular_of_finite (L := E_L) (Finset.finite_toSet E))
  have hUplus : Uplus.IsRegular := by
    have hsub : Uplus = alphabetStar U ⊓ (1 : Language α)ᶜ := rfl
    rw [hsub]
    exact Cslib.Language.IsRegular.inf (isRegular_alphabetStar U)
      (Cslib.Language.IsRegular.compl Cslib.Language.IsRegular.one)
  have hLbad : L_bad.IsRegular :=
    Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul hUplus
        (isRegular_of_finite (L := badI_L) (Finset.finite_toSet badI)))
      hUplus
  exact Cslib.Language.IsRegular.add hLF
    (Cslib.Language.IsRegular.inf
      (Cslib.Language.IsRegular.inf
        (Cslib.Language.IsRegular.inf hLB hLE)
        (Cslib.Language.IsRegular.compl hLbad))
      (isRegular_alphabetStar U))

theorem slt_subset_nc {k : ℕ} : (SLT (α := α) k) ⊆ NC := by
  intro L hSLT
  have hReg := slt_subset_reg hSLT
  rw [mem_reg_iff] at hReg
  rcases hReg with ⟨_, hRegOn⟩
  have hreg : L.IsRegular := (isRegularOn_iff.mp hRegOn).2
  rw [mem_slt_iff] at hSLT
  rw [mem_nc_iff]
  rcases hSLT with ⟨U', hSLT'⟩
  rcases isSLTOn_iff.mp hSLT' with ⟨hk, hOver', B, I, E, F, hB, hI, hE, hF, rfl⟩
  set m : ℕ := 2 * k + 2 with hm
  refine ⟨U', isNonCountingOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hOver', hreg⟩, m, by omega,
    fun x y z ↦ ?_⟩⟩
  by_cases hy : y = []
  · simp [hy]
  · have hylen : 1 ≤ y.length := List.length_pos_of_ne_nil hy
    have hlen1 : k ≤ (x ++ wordPow y m ++ z).length := by
      simp only [List.length_append, length_wordPow]
      nlinarith
    have hlen2 : k ≤ (x ++ wordPow y (m + 1) ++ z).length := by
      simp only [List.length_append, length_wordPow]
      nlinarith
    rw [mem_sltLanguage_of_ge hlen1, mem_sltLanguage_of_ge hlen2]
    have hpref : (x ++ wordPow y m ++ z).take k = (x ++ wordPow y (m + 1) ++ z).take k := by
      rw [wordPow_succ_right y m]
      have h1 : x ++ wordPow y m ++ z = (x ++ wordPow y m) ++ z := rfl
      have h2 : x ++ (wordPow y m ++ y) ++ z = (x ++ wordPow y m) ++ (y ++ z) := by
        simp [List.append_assoc]
      have hle : k ≤ (x ++ wordPow y m).length := by
        simp only [List.length_append, length_wordPow]
        nlinarith
      rw [h1, h2, List.take_append_of_le_length hle, List.take_append_of_le_length hle]
    have hdrop_suffix : ∀ (u r : List α), k ≤ r.length →
        (u ++ r).drop ((u ++ r).length - k) = r.drop (r.length - k) := by
      intro u r hr
      have hidx : (u ++ r).length - k = u.length + (r.length - k) := by
        simp only [List.length_append]
        omega
      rw [hidx, ← List.drop_drop, List.drop_left]
    have hsuff : (x ++ wordPow y m ++ z).drop ((x ++ wordPow y m ++ z).length - k) =
        (x ++ wordPow y (m + 1) ++ z).drop ((x ++ wordPow y (m + 1) ++ z).length - k) := by
      have h1 : x ++ wordPow y m ++ z = x ++ (wordPow y m ++ z) := by simp [List.append_assoc]
      have h2 : x ++ wordPow y (m + 1) ++ z = (x ++ y) ++ (wordPow y m ++ z) := by
        rw [wordPow_succ]
        simp [List.append_assoc]
      have hgeR : k ≤ (wordPow y m ++ z).length := by
        simp only [List.length_append, length_wordPow]
        nlinarith
      rw [h1, h2, hdrop_suffix x (wordPow y m ++ z) hgeR,
        hdrop_suffix (x ++ y) (wordPow y m ++ z) hgeR]
    have htake_shared : ∀ j : ℕ, j + k ≤ (x ++ wordPow y m).length →
        ((x ++ wordPow y m ++ z).drop j).take k =
        ((x ++ wordPow y (m + 1) ++ z).drop j).take k := by
      intro j hj
      have h1 : ((x ++ wordPow y m ++ z).drop j).take k =
          (((x ++ wordPow y m ++ z).take (j + k)).drop j) := by
        rw [List.drop_take, Nat.add_sub_cancel_left]
      have h2 : ((x ++ wordPow y (m + 1) ++ z).drop j).take k =
          (((x ++ wordPow y (m + 1) ++ z).take (j + k)).drop j) := by
        rw [List.drop_take, Nat.add_sub_cancel_left]
      rw [h1, h2]
      have hp1 : (x ++ wordPow y m ++ z).take (j + k) = (x ++ wordPow y m).take (j + k) :=
        List.take_append_of_le_length hj
      have hsplit : x ++ wordPow y (m + 1) ++ z = (x ++ wordPow y m) ++ (y ++ z) := by
        rw [wordPow_succ_right y m]
        simp [List.append_assoc]
      have hp2 : (x ++ wordPow y (m + 1) ++ z).take (j + k) = (x ++ wordPow y m).take (j + k) := by
        rw [hsplit, List.take_append_of_le_length hj]
      rw [hp1, hp2]
    have hdrop_shift : ∀ j : ℕ, x.length ≤ j →
        (x ++ wordPow y m ++ z).drop j = (x ++ wordPow y (m + 1) ++ z).drop (j + y.length) := by
      intro j hj
      have h1 : x ++ wordPow y m ++ z = x ++ (wordPow y m ++ z) := by simp [List.append_assoc]
      have h2 : x ++ wordPow y (m + 1) ++ z = (x ++ y) ++ (wordPow y m ++ z) := by
        rw [wordPow_succ]
        simp [List.append_assoc]
      rw [h1, h2]
      have ha : j = x.length + (j - x.length) := by omega
      have hb : j + y.length = (x ++ y).length + (j - x.length) := by
        simp only [List.length_append]
        omega
      conv_lhs => rw [ha, ← List.drop_drop, List.drop_left]
      conv_rhs => rw [hb, ← List.drop_drop, List.drop_left]
    rw [hpref, hsuff]
    refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
    constructor
    · intro hI1 j hj1 hj2
      by_cases hleft : j + k ≤ x.length + (k + 2) * y.length
      · have hjle : j + k ≤ (x ++ wordPow y m).length := by
          simp only [List.length_append, length_wordPow]
          nlinarith
        rw [← htake_shared j hjle]
        exact hI1 j hj1 (by simp only [List.length_append, length_wordPow] at hj2 ⊢; nlinarith)
      · have hge_xy : x.length + y.length + 1 ≤ j := by nlinarith
        have hj'1 : 1 ≤ j - y.length := by omega
        have hj'2 : (j - y.length) + k < (x ++ wordPow y m ++ z).length := by
          simp only [List.length_append, length_wordPow] at hj2 ⊢
          have hmul : (m + 1) * y.length = m * y.length + y.length := by ring
          omega
        have hsh := hdrop_shift (j - y.length) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hsh
        rw [← hsh]
        exact hI1 (j - y.length) hj'1 hj'2
    · intro hI2 j hj1 hj2
      by_cases hleft : j + k ≤ x.length + (k + 2) * y.length
      · have hjle : j + k ≤ (x ++ wordPow y m).length := by
          simp only [List.length_append, length_wordPow]
          nlinarith
        rw [htake_shared j hjle]
        exact hI2 j hj1 (by simp only [List.length_append, length_wordPow] at hj2 ⊢; nlinarith)
      · have hge_x : x.length ≤ j := by nlinarith
        have hj'1 : 1 ≤ j + y.length := by omega
        have hj'2 : (j + y.length) + k < (x ++ wordPow y (m + 1) ++ z).length := by
          simp only [List.length_append, length_wordPow] at hj2 ⊢
          nlinarith
        rw [hdrop_shift j hge_x]
        exact hI2 (j + y.length) hj'1 hj'2

theorem sltAll_subset_nc : (SLTAll (α := α)) ⊆ NC := by
  intro L hL
  rw [mem_sltAll_iff] at hL
  rcases hL with ⟨U, hAll⟩
  rcases isSLTAllOn_iff.mp hAll with ⟨k, _, hSLT⟩
  exact slt_subset_nc (mem_slt_iff.mpr ⟨U, hSLT⟩)

end Papers.arxiv_2208_14725
