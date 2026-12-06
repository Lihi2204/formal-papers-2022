module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Pietro Vigiani, "Relevant
   Reasoners in a Classical World", arXiv:2206.03109 (v1), https://arxiv.org/abs/2206.03109.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03109.RelevantSoundness
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Order.Zorn

/-!
# Relevant Theories, Prime Extension, and the Canonical `L`-Model Truth Lemma

Theory notions (`L`-theories, prime `L`-theories, proper theories, maximal `L`-consistent
theories), `L`-independence of pairs of formula sets, the relevant prime extension theorem via
Zorn's lemma, canonical `L`-states, the canonical Routley–Meyer frame and `L`-model, and the
unconditional canonical `L`-model Truth Lemma for modular extensions `L` of `BM.C`.

## Main declarations

- `Papers.arxiv_2206_03109.theoremsL`, `Papers.arxiv_2206_03109.IsTheoryL`,
  `Papers.arxiv_2206_03109.IsPrimeTheoryL`, `Papers.arxiv_2206_03109.IsProperTheory`,
  `Papers.arxiv_2206_03109.IsMaxConsistentL`: theorem sets and `L`-theory classes.
- `Papers.arxiv_2206_03109.IndependentL`, `Papers.arxiv_2206_03109.independentL_iff_finset`:
  `L`-independence of pairs of formula sets and its finite-subset characterization.
- `Papers.arxiv_2206_03109.extension_L`,
  `Papers.arxiv_2206_03109.extension_L_inter_eq_empty`: relevant prime extension theorem.
- `Papers.arxiv_2206_03109.CanonicalLState`, `Papers.arxiv_2206_03109.canonicalFrame`,
  `Papers.arxiv_2206_03109.canonicalLFrame`, `Papers.arxiv_2206_03109.canonicalLModel`:
  canonical states, Routley–Meyer frame, `L`-frame, and `L`-model.
- `Papers.arxiv_2206_03109.canonicalLModel_satisfies_iff`,
  `Papers.arxiv_2206_03109.hilbertL_iff_canonicalLModel_valid`: unconditional Truth Lemma and
  equivalence between `HilbertL C` derivability and validity in `canonicalLModel C`.

## Source correspondence

Corresponds to Section 2 (`main.tex:245–250`) and Section 5 (`main.tex:458–565`) of
`arXiv:2206.03109v1`:
- Section 5 (`main.tex:458–460`, `475`): `theoremsL`, `IsTheoryL`, `IsPrimeTheoryL`,
  `IsProperTheory`, `IsMaxConsistentL`, `IndependentL`, `independentL_iff_finset`.
- Lemma 5.6(1) (`main.tex:462–471`): `extension_L`, `extension_L_inter_eq_empty`.
- Definition 5.7 & Canonical `L`-model remark (`main.tex:477–494`, `501`): `CanonicalLState`,
  `canonicalR`, `canonicalStar`, `canonicalQ`, `canonicalQL`, `canonicalFrame`,
  `canonicalLFrame`, `canonicalLModel`.
- Lemma 5.9 (`main.tex:560–565`) & Theorem 2.8 (`main.tex:245–250`):
  `canonicalLModel_satisfies_iff`, `hilbertL_iff_canonicalLModel_valid`.
-/

public section

namespace Papers.arxiv_2206_03109

universe u

/-! ### `L`-Theories, Prime `L`-Theories, Proper Theories, and Maximal `L`-Consistency -/

/-- A set of formulas is proper iff it is not the entire universe `Set.univ` of formulas. -/
def IsProperTheory {Pr : Type*} (Γ : Set (Formula Pr)) : Prop :=
  Γ ≠ Set.univ

/-- Definitional unfolding of `IsProperTheory`. -/
lemma isProperTheory_def {Pr : Type*} (Γ : Set (Formula Pr)) :
    IsProperTheory Γ = (Γ ≠ Set.univ) := by rfl

/-- Characterization of `IsProperTheory`. -/
@[simp, grind =] lemma isProperTheory_iff {Pr : Type*} (Γ : Set (Formula Pr)) :
    IsProperTheory Γ ↔ Γ ≠ Set.univ := by rfl

section Theories

variable {Pr : Type u} [Infinite Pr]

/-- The set `Th(L)` of all formulas derivable in `HilbertL C`. -/
def theoremsL (C : Set Condition) : Set (Formula Pr) :=
  { φ | HilbertL C φ }

/-- Definitional unfolding of `theoremsL`. -/
lemma theoremsL_def (C : Set Condition) :
    theoremsL (Pr := Pr) C = { φ | HilbertL C φ } := by rfl

/-- Membership characterization for `theoremsL`. -/
@[simp, grind =] lemma mem_theoremsL_iff (C : Set Condition) (φ : Formula Pr) :
    φ ∈ theoremsL C ↔ HilbertL C φ := by rfl

/-- An `L`-theory is a set of formulas closed under binary conjunction and provable
`L`-implications. -/
def IsTheoryL (C : Set Condition) (Γ : Set (Formula Pr)) : Prop :=
  (∀ {φ ψ}, φ ∈ Γ → ψ ∈ Γ → .and φ ψ ∈ Γ) ∧
    (∀ {φ ψ}, φ ∈ Γ → HilbertL C (.imp φ ψ) → ψ ∈ Γ)

/-- Definitional unfolding of `IsTheoryL`. -/
lemma isTheoryL_def (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsTheoryL C Γ =
      ((∀ {φ ψ}, φ ∈ Γ → ψ ∈ Γ → .and φ ψ ∈ Γ) ∧
        (∀ {φ ψ}, φ ∈ Γ → HilbertL C (.imp φ ψ) → ψ ∈ Γ)) := by rfl

/-- Characterization of `IsTheoryL`. -/
@[simp, grind =] lemma isTheoryL_iff (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsTheoryL C Γ ↔
      (∀ {φ ψ}, φ ∈ Γ → ψ ∈ Γ → .and φ ψ ∈ Γ) ∧
        (∀ {φ ψ}, φ ∈ Γ → HilbertL C (.imp φ ψ) → ψ ∈ Γ) := by rfl

/-- Closure of an `L`-theory under binary conjunction. -/
lemma IsTheoryL.and_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsTheoryL C Γ) {φ ψ : Formula Pr} (hφ : φ ∈ Γ) (hψ : ψ ∈ Γ) :
    .and φ ψ ∈ Γ := by
  exact hΓ.1 hφ hψ

/-- Closure of an `L`-theory under provable `L`-implication. -/
lemma IsTheoryL.imp_closed {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsTheoryL C Γ) {φ ψ : Formula Pr} (hφ : φ ∈ Γ) (himp : HilbertL C (.imp φ ψ)) :
    ψ ∈ Γ := by
  exact hΓ.2 hφ himp

/-- Closure of an `L`-theory under non-empty list conjunction `Formula.conjList1`. -/
lemma IsTheoryL.conjList1_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsTheoryL C Γ) {φ : Formula Pr} {l : List (Formula Pr)}
    (h : ∀ ψ ∈ φ :: l, ψ ∈ Γ) : Formula.conjList1 φ l ∈ Γ := by
  induction l generalizing φ with
  | nil => exact h φ List.mem_cons_self
  | cons χ t ih =>
    rw [Formula.conjList1_cons]
    exact hΓ.and_mem (h φ List.mem_cons_self)
      (ih fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))

/-- A prime `L`-theory is an `L`-theory satisfying the disjunction property
`φ ∨ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ`. -/
def IsPrimeTheoryL (C : Set Condition) (Γ : Set (Formula Pr)) : Prop :=
  IsTheoryL C Γ ∧ ∀ {φ ψ}, .or φ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ

/-- Definitional unfolding of `IsPrimeTheoryL`. -/
lemma isPrimeTheoryL_def (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsPrimeTheoryL C Γ =
      (IsTheoryL C Γ ∧ ∀ {φ ψ}, .or φ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ) := by rfl

/-- Characterization of `IsPrimeTheoryL`. -/
@[simp, grind =] lemma isPrimeTheoryL_iff (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsPrimeTheoryL C Γ ↔
      IsTheoryL C Γ ∧ ∀ {φ ψ}, .or φ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ := by rfl

/-- Underlying `L`-theory of a prime `L`-theory. -/
lemma IsPrimeTheoryL.isTheoryL {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsPrimeTheoryL C Γ) : IsTheoryL C Γ := by
  exact hΓ.1

/-- Disjunction property of a prime `L`-theory. -/
lemma IsPrimeTheoryL.or_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsPrimeTheoryL C Γ) {φ ψ : Formula Pr} (h : .or φ ψ ∈ Γ) :
    φ ∈ Γ ∨ ψ ∈ Γ := by
  exact hΓ.2 h

/-- Non-empty list disjunction property of a prime `L`-theory: if `Formula.disjList1 φ l ∈ Γ`,
some member of `φ :: l` lies in `Γ`. -/
lemma IsPrimeTheoryL.disjList1_mem {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsPrimeTheoryL C Γ) {φ : Formula Pr} {l : List (Formula Pr)}
    (h : Formula.disjList1 φ l ∈ Γ) : ∃ ψ ∈ φ :: l, ψ ∈ Γ := by
  induction l generalizing φ with
  | nil => exact ⟨φ, List.mem_cons_self, h⟩
  | cons χ t ih =>
    rw [Formula.disjList1_cons] at h
    rcases hΓ.or_mem h with hφ | htail
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨ψ, hψ, hψΓ⟩ := ih htail
      exact ⟨ψ, List.mem_cons_of_mem φ hψ, hψΓ⟩

/-- A maximal `L`-consistent theory is a proper `L`-theory that has no proper `L`-theory strictly
extending it. -/
def IsMaxConsistentL (C : Set Condition) (Γ : Set (Formula Pr)) : Prop :=
  IsTheoryL C Γ ∧ IsProperTheory Γ ∧ ∀ Δ, IsTheoryL C Δ → Γ ⊂ Δ → ¬ IsProperTheory Δ

/-- Definitional unfolding of `IsMaxConsistentL`. -/
lemma isMaxConsistentL_def (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsMaxConsistentL C Γ =
      (IsTheoryL C Γ ∧ IsProperTheory Γ ∧
        ∀ Δ, IsTheoryL C Δ → Γ ⊂ Δ → ¬ IsProperTheory Δ) := by rfl

/-- Characterization of `IsMaxConsistentL`. -/
@[simp, grind =] lemma isMaxConsistentL_iff (C : Set Condition) (Γ : Set (Formula Pr)) :
    IsMaxConsistentL C Γ ↔
      IsTheoryL C Γ ∧ IsProperTheory Γ ∧
        ∀ Δ, IsTheoryL C Δ → Γ ⊂ Δ → ¬ IsProperTheory Δ := by rfl

/-- The set `theoremsL C` of `L`-theorems forms an `L`-theory. -/
lemma isTheoryL_theoremsL (C : Set Condition) : IsTheoryL C (theoremsL (Pr := Pr) C) := by
  exact ⟨fun h1 h2 => HilbertL.adj h1 h2, fun h1 himp => HilbertL.mp himp h1⟩

/-- The empty set of formulas is a prime `L`-theory. -/
lemma isPrimeTheoryL_empty (C : Set Condition) :
    IsPrimeTheoryL C (∅ : Set (Formula Pr)) := by
  exact ⟨⟨fun h _ => h, fun h _ => h⟩, fun h => False.elim h⟩

/-- The full set `Set.univ` of formulas is a prime `L`-theory. -/
lemma isPrimeTheoryL_univ (C : Set Condition) :
    IsPrimeTheoryL C (Set.univ : Set (Formula Pr)) := by
  exact ⟨⟨fun _ _ => trivial, fun _ _ => trivial⟩, fun _ => Or.inl trivial⟩

private lemma isTheoryL_preimage {C : Set Condition} {Γ : Set (Formula Pr)}
    (hΓ : IsTheoryL C Γ) (f : Formula Pr → Formula Pr)
    (hand : ∀ a b, HilbertL C (.imp (.and (f a) (f b)) (f (.and a b))))
    (hmon : ∀ {a b}, HilbertL C (.imp a b) → HilbertL C (.imp (f a) (f b))) :
    IsTheoryL C { χ | f χ ∈ Γ } := by
  refine ⟨fun {a b} ha hb => ?_, fun {a b} ha hab => ?_⟩
  · exact hΓ.imp_closed (hΓ.and_mem ha hb) (hand a b)
  · exact hΓ.imp_closed ha (hmon hab)

/-! ### `L`-Independence and the Relevant Prime Extension Theorem -/

/-- A pair `(Γ, Δ)` of formula sets is `L`-independent iff no non-empty finite conjunction of
elements from `Γ` provably implies a non-empty finite disjunction of elements from `Δ` in
`HilbertL C`. -/
def IndependentL (C : Set Condition) (Γ Δ : Set (Formula Pr)) : Prop :=
  ¬ ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
      (ψ : Formula Pr) (l₂ : List (Formula Pr)),
      (∀ α ∈ φ :: l₁, α ∈ Γ) ∧ (∀ β ∈ ψ :: l₂, β ∈ Δ) ∧
      HilbertL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂))

/-- Definitional unfolding of `IndependentL`. -/
lemma independentL_def (C : Set Condition) (Γ Δ : Set (Formula Pr)) :
    IndependentL C Γ Δ =
      (¬ ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
          (ψ : Formula Pr) (l₂ : List (Formula Pr)),
          (∀ α ∈ φ :: l₁, α ∈ Γ) ∧ (∀ β ∈ ψ :: l₂, β ∈ Δ) ∧
          HilbertL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂))) := by rfl

/-- Characterization of `IndependentL`. -/
@[simp, grind =] lemma independentL_iff (C : Set Condition) (Γ Δ : Set (Formula Pr)) :
    IndependentL C Γ Δ ↔
      ¬ ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
          (ψ : Formula Pr) (l₂ : List (Formula Pr)),
          (∀ α ∈ φ :: l₁, α ∈ Γ) ∧ (∀ β ∈ ψ :: l₂, β ∈ Δ) ∧
          HilbertL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂)) := by rfl

/-- Equivalence between `IndependentL C Γ Δ` and the non-existence of non-empty `Finset` subsets
`Γ' ⊆ Γ` and `Δ' ⊆ Δ` with duplicate-free list enumerations `φ :: l₁` of `Γ'` and `ψ :: l₂` of
`Δ'` satisfying `⊢_L ⋀(φ :: l₁) → ⋁(ψ :: l₂)`. -/
theorem independentL_iff_finset (C : Set Condition) (Γ Δ : Set (Formula Pr)) :
    IndependentL C Γ Δ ↔
      ¬ ∃ (Γ' Δ' : Finset (Formula Pr)),
        Γ'.Nonempty ∧ Δ'.Nonempty ∧
        (↑Γ' : Set (Formula Pr)) ⊆ Γ ∧ (↑Δ' : Set (Formula Pr)) ⊆ Δ ∧
        ∃ (φ : Formula Pr) (l₁ : List (Formula Pr))
          (ψ : Formula Pr) (l₂ : List (Formula Pr)),
          (φ :: l₁).Nodup ∧ (∀ α, α ∈ φ :: l₁ ↔ α ∈ Γ') ∧
          (ψ :: l₂).Nodup ∧ (∀ β, β ∈ ψ :: l₂ ↔ β ∈ Δ') ∧
          HilbertL C (.imp (Formula.conjList1 φ l₁) (Formula.disjList1 ψ l₂)) := by
  classical
  rw [independentL_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨φ, l₁, ψ, l₂, hΓ, hΔ, hprov⟩
    let Γ' : Finset (Formula Pr) := (φ :: l₁).toFinset
    let Δ' : Finset (Formula Pr) := (ψ :: l₂).toFinset
    have hΓ_ne : Γ'.toList ≠ [] := fun hemp => by
      have hmem : φ ∈ Γ'.toList :=
        Finset.mem_toList.mpr (List.mem_toFinset.mpr List.mem_cons_self)
      rw [hemp] at hmem; cases hmem
    have hΔ_ne : Δ'.toList ≠ [] := fun hemp => by
      have hmem : ψ ∈ Δ'.toList :=
        Finset.mem_toList.mpr (List.mem_toFinset.mpr List.mem_cons_self)
      rw [hemp] at hmem; cases hmem
    obtain ⟨φ', l₁', hΓ_eq⟩ := List.exists_cons_of_ne_nil hΓ_ne
    obtain ⟨ψ', l₂', hΔ_eq⟩ := List.exists_cons_of_ne_nil hΔ_ne
    refine ⟨Γ', Δ', ⟨φ, List.mem_toFinset.mpr List.mem_cons_self⟩,
      ⟨ψ, List.mem_toFinset.mpr List.mem_cons_self⟩,
      fun α hα => hΓ α (List.mem_toFinset.mp hα),
      fun β hβ => hΔ β (List.mem_toFinset.mp hβ),
      φ', l₁', ψ', l₂', hΓ_eq ▸ Finset.nodup_toList Γ',
      fun α => by rw [← hΓ_eq, Finset.mem_toList],
      hΔ_eq ▸ Finset.nodup_toList Δ',
      fun β => by rw [← hΔ_eq, Finset.mem_toList], ?_⟩
    have hleft : HilbertL C (.imp (Formula.conjList1 φ' l₁') (Formula.conjList1 φ l₁)) :=
      hilbertL_imp_conjList1 fun α hα => hilbertL_conjList1_imp_mem <| by
        rw [← hΓ_eq, Finset.mem_toList]; exact List.mem_toFinset.mpr hα
    have hright : HilbertL C (.imp (Formula.disjList1 ψ l₂) (Formula.disjList1 ψ' l₂')) :=
      hilbertL_disjList1_imp fun β hβ => hilbertL_mem_imp_disjList1 <| by
        rw [← hΔ_eq, Finset.mem_toList]; exact List.mem_toFinset.mpr hβ
    exact hilbertL_imp_trans hleft (hilbertL_imp_trans hprov hright)
  · rintro ⟨Γ', Δ', _, _, hΓ', hΔ', φ, l₁, ψ, l₂, _, hmemΓ, _, hmemΔ, hprov⟩
    exact ⟨φ, l₁, ψ, l₂, fun α hα => hΓ' ((hmemΓ α).mp hα),
      fun β hβ => hΔ' ((hmemΔ β).mp hβ), hprov⟩

private lemma chain_mem_of_forall_mem_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) {x : α} {l : List α}
    (hmem : ∀ a ∈ x :: l, a ∈ ⋃₀ c) : ∃ s ∈ c, ∀ a ∈ x :: l, a ∈ s := by
  induction l generalizing x with
  | nil =>
    obtain ⟨s, hsc, hxs⟩ := Set.mem_sUnion.mp (hmem x List.mem_cons_self)
    exact ⟨s, hsc, fun a ha => by rw [List.mem_singleton] at ha; exact ha ▸ hxs⟩
  | cons y t ih =>
    obtain ⟨s₁, hs₁, hxs₁⟩ := Set.mem_sUnion.mp (hmem x List.mem_cons_self)
    obtain ⟨s₂, hs₂, hts₂⟩ := ih fun a ha => hmem a (List.mem_cons_of_mem x ha)
    rcases hc.total hs₁ hs₂ with h12 | h21
    · exact ⟨s₂, hs₂, fun a ha =>
        (List.mem_cons.mp ha).elim (fun h => h ▸ h12 hxs₁) (hts₂ a)⟩
    · exact ⟨s₁, hs₁, fun a ha =>
        (List.mem_cons.mp ha).elim (fun h => h ▸ hxs₁) fun hat => h21 (hts₂ a hat)⟩

private lemma mem_of_mem_filter_insert {α : Type*} [DecidableEq α] {Θ : Set α} {χ z : α}
    {l : List α} (hl : ∀ x ∈ l, x ∈ insert χ Θ)
    (hz : z ∈ l.filter (fun x => decide (x ≠ χ))) : z ∈ Θ := by
  obtain ⟨hz₁, hzne⟩ := List.mem_filter.mp hz
  exact (Set.mem_insert_iff.mp (hl z hz₁)).resolve_left (of_decide_eq_true hzne)

/-- Relevant prime extension theorem: if `(Γ, Δ)` is `L`-independent, there exists a prime
`L`-theory `Θ` extending `Γ` and disjoint from `Δ`. -/
theorem extension_L {C : Set Condition} {Γ Δ : Set (Formula Pr)}
    (hind : IndependentL C Γ Δ) :
    ∃ Θ : Set (Formula Pr), IsPrimeTheoryL C Θ ∧ Γ ⊆ Θ ∧ Disjoint Δ Θ := by
  classical
  let S : Set (Set (Formula Pr)) := { Θ | Γ ⊆ Θ ∧ IndependentL C Θ Δ }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ⟨Set.Subset.trans (hcS hs₀).1 (Set.subset_sUnion_of_mem hs₀), ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro ⟨φ, l₁, ψ, l₂, h₁, h₂, hprov⟩
    obtain ⟨s, hsc, hs_mem⟩ := chain_mem_of_forall_mem_sUnion hc h₁
    exact (hcS hsc).2 ⟨φ, l₁, ψ, l₂, hs_mem, h₂, hprov⟩
  obtain ⟨Θ, hΓΘ, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hind⟩
  have hΘind : IndependentL C Θ Δ := hmax.prop.2
  have hnot_ind_insert : ∀ {χ : Formula Pr}, χ ∉ Θ → ¬ IndependentL C (insert χ Θ) Δ := by
    intro χ hχ hind_ins
    have hinsS : insert χ Θ ∈ S := ⟨Set.Subset.trans hΓΘ (Set.subset_insert χ Θ), hind_ins⟩
    exact hχ (hmax.le_of_ge hinsS (Set.subset_insert χ Θ) (Set.mem_insert χ Θ))
  have hdisj : Disjoint Δ Θ := Set.disjoint_left.mpr fun δ hδΔ hδΘ =>
    hΘind ⟨δ, [], δ, [],
      fun α hα => by rw [List.mem_singleton] at hα; exact hα ▸ hδΘ,
      fun β hβ => by rw [List.mem_singleton] at hβ; exact hβ ▸ hδΔ,
      hilbertL_imp_refl C δ⟩
  have himp_closed : ∀ {φ ψ : Formula Pr}, φ ∈ Θ → HilbertL C (.imp φ ψ) → ψ ∈ Θ := by
    intro φ ψ hφ himp
    by_contra hψ
    obtain ⟨α, l₁, β, l₂, h₁, h₂, hprov⟩ :=
      not_not.mp ((independentL_iff C (insert ψ Θ) Δ).mp.mt (hnot_ind_insert hψ))
    let l' : List (Formula Pr) := (α :: l₁).filter (fun x => decide (x ≠ ψ))
    have hl'_mem : ∀ z ∈ φ :: l', z ∈ Θ := fun z hz =>
      (List.mem_cons.mp hz).elim (fun h => h ▸ hφ) (mem_of_mem_filter_insert h₁)
    have hconj_imp : HilbertL C (.imp (Formula.conjList1 φ l') (Formula.conjList1 α l₁)) :=
      hilbertL_imp_conjList1 fun x hx =>
        if hxψ : x = ψ then
          hxψ ▸ hilbertL_imp_trans (hilbertL_conjList1_imp_mem List.mem_cons_self) himp
        else
          hilbertL_conjList1_imp_mem (List.mem_cons_of_mem φ
            (List.mem_filter.mpr ⟨hx, decide_eq_true hxψ⟩))
    exact hΘind ⟨φ, l', β, l₂, hl'_mem, h₂, hilbertL_imp_trans hconj_imp hprov⟩
  have hand_mem : ∀ {φ ψ : Formula Pr}, φ ∈ Θ → ψ ∈ Θ → .and φ ψ ∈ Θ := by
    intro φ ψ hφ hψ
    by_contra hand
    obtain ⟨α, l₁, β, l₂, h₁, h₂, hprov⟩ :=
      not_not.mp ((independentL_iff C (insert (.and φ ψ) Θ) Δ).mp.mt (hnot_ind_insert hand))
    let l' : List (Formula Pr) := ψ :: (α :: l₁).filter (fun x => decide (x ≠ .and φ ψ))
    have hl'_mem : ∀ z ∈ φ :: l', z ∈ Θ := fun z hz =>
      (List.mem_cons.mp hz).elim (fun h => h ▸ hφ) fun hz' =>
        (List.mem_cons.mp hz').elim (fun h => h ▸ hψ) (mem_of_mem_filter_insert h₁)
    have hconj_imp : HilbertL C (.imp (Formula.conjList1 φ l') (Formula.conjList1 α l₁)) :=
      hilbertL_imp_conjList1 fun x hx =>
        if hxe : x = .and φ ψ then
          hxe ▸ hilbertL_imp_and (hilbertL_conjList1_imp_mem List.mem_cons_self)
            (hilbertL_conjList1_imp_mem (List.mem_cons_of_mem φ List.mem_cons_self))
        else
          hilbertL_conjList1_imp_mem (List.mem_cons_of_mem φ (List.mem_cons_of_mem ψ
            (List.mem_filter.mpr ⟨hx, decide_eq_true hxe⟩)))
    exact hΘind ⟨φ, l', β, l₂, hl'_mem, h₂, hilbertL_imp_trans hconj_imp hprov⟩
  have hor_mem : ∀ {φ ψ : Formula Pr}, .or φ ψ ∈ Θ → φ ∈ Θ ∨ ψ ∈ Θ := by
    intro φ ψ hor
    by_contra hnor
    push Not at hnor
    obtain ⟨hφ, hψ⟩ := hnor
    obtain ⟨α₁, l₁, β₁, d₁, h₁₁, h₁₂, hprov₁⟩ :=
      not_not.mp ((independentL_iff C (insert φ Θ) Δ).mp.mt (hnot_ind_insert hφ))
    obtain ⟨α₂, l₂, β₂, d₂, h₂₁, h₂₂, hprov₂⟩ :=
      not_not.mp ((independentL_iff C (insert ψ Θ) Δ).mp.mt (hnot_ind_insert hψ))
    let f₁ : List (Formula Pr) := (α₁ :: l₁).filter (fun x => decide (x ≠ φ))
    let f₂ : List (Formula Pr) := (α₂ :: l₂).filter (fun x => decide (x ≠ ψ))
    let rest : List (Formula Pr) := f₁ ++ f₂
    let σ : Formula Pr := Formula.conjList1 (.or φ ψ) rest
    let δ : Formula Pr := Formula.disjList1 β₁ (d₁ ++ β₂ :: d₂)
    have hrest_mem : ∀ z ∈ (.or φ ψ) :: rest, z ∈ Θ := fun z hz =>
      (List.mem_cons.mp hz).elim (fun h => h ▸ hor) fun hz' =>
        (List.mem_append.mp hz').elim (mem_of_mem_filter_insert h₁₁)
          (mem_of_mem_filter_insert h₂₁)
    have hδ_mem : ∀ y ∈ β₁ :: (d₁ ++ β₂ :: d₂), y ∈ Δ := fun y hy =>
      (List.mem_cons.mp hy).elim (fun h => h ▸ h₁₂ β₁ List.mem_cons_self) fun hy' =>
        (List.mem_append.mp hy').elim (fun hyd₁ => h₁₂ y (List.mem_cons_of_mem β₁ hyd₁))
          (h₂₂ y)
    have hleft₁ : HilbertL C (.imp (.and σ φ) (Formula.conjList1 α₁ l₁)) := by
      refine hilbertL_imp_conjList1 fun x hx => ?_
      by_cases hxφ : x = φ
      · subst hxφ; exact hilbertL_and_right C σ x
      · have hxf₁ : x ∈ f₁ := List.mem_filter.mpr ⟨hx, decide_eq_true hxφ⟩
        refine hilbertL_imp_trans (hilbertL_and_left C σ φ) (hilbertL_conjList1_imp_mem ?_)
        exact List.mem_cons_of_mem (.or φ ψ) (List.mem_append_left f₂ hxf₁)
    have hleft₂ : HilbertL C (.imp (.and σ ψ) (Formula.conjList1 α₂ l₂)) := by
      refine hilbertL_imp_conjList1 fun x hx => ?_
      by_cases hxψ : x = ψ
      · subst hxψ; exact hilbertL_and_right C σ x
      · have hxf₂ : x ∈ f₂ := List.mem_filter.mpr ⟨hx, decide_eq_true hxψ⟩
        refine hilbertL_imp_trans (hilbertL_and_left C σ ψ) (hilbertL_conjList1_imp_mem ?_)
        exact List.mem_cons_of_mem (.or φ ψ) (List.mem_append_right f₁ hxf₂)
    have hjoin := hilbertL_or_disjList1_imp_append C β₁ d₁ β₂ d₂
    have hbranch₁ : HilbertL C (.imp (.and σ φ) δ) :=
      hilbertL_imp_trans hleft₁ (hilbertL_imp_trans hprov₁
        (hilbertL_imp_trans
          (hilbertL_or_left C (Formula.disjList1 β₁ d₁) (Formula.disjList1 β₂ d₂)) hjoin))
    have hbranch₂ : HilbertL C (.imp (.and σ ψ) δ) :=
      hilbertL_imp_trans hleft₂ (hilbertL_imp_trans hprov₂
        (hilbertL_imp_trans
          (hilbertL_or_right C (Formula.disjList1 β₁ d₁) (Formula.disjList1 β₂ d₂)) hjoin))
    have hσ_or : HilbertL C (.imp σ (.or (.and σ φ) (.and σ ψ))) :=
      hilbertL_imp_trans
        (hilbertL_imp_and (hilbertL_imp_refl C σ) (hilbertL_conjList1_imp_mem List.mem_cons_self))
        (hilbertL_and_distrib_or C σ φ ψ)
    exact hΘind ⟨.or φ ψ, rest, β₁, d₁ ++ β₂ :: d₂, hrest_mem, hδ_mem,
      hilbertL_imp_trans hσ_or (hilbertL_or_imp hbranch₁ hbranch₂)⟩
  exact ⟨Θ, ⟨⟨hand_mem, himp_closed⟩, hor_mem⟩, hΓΘ, hdisj⟩

/-- Intersection-form statement of `extension_L`: if `(Γ, Δ)` is `L`-independent, there exists a
prime `L`-theory `Θ` with `Γ ⊆ Θ` and `Δ ∩ Θ = ∅`. -/
theorem extension_L_inter_eq_empty {C : Set Condition} {Γ Δ : Set (Formula Pr)}
    (hind : IndependentL C Γ Δ) :
    ∃ Θ : Set (Formula Pr), IsPrimeTheoryL C Θ ∧ Γ ⊆ Θ ∧ Δ ∩ Θ = ∅ := by
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  exact ⟨Θ, hprime, hsub, Set.disjoint_iff_inter_eq_empty.mp hdisj⟩

private lemma independentL_singleton_of_isTheoryL {C : Set Condition}
    {Γ : Set (Formula Pr)} (hΓ : IsTheoryL C Γ) {φ : Formula Pr} (hφ : φ ∉ Γ) :
    IndependentL C Γ {φ} := by
  rintro ⟨α, l₁, β, l₂, hα, hβ, hprov⟩
  have hconj : Formula.conjList1 α l₁ ∈ Γ := hΓ.conjList1_mem hα
  have hdisj : Formula.disjList1 β l₂ ∈ Γ := hΓ.imp_closed hconj hprov
  have himp : HilbertL C (.imp (Formula.disjList1 β l₂) φ) :=
    hilbertL_disjList1_imp fun χ hχ => by
      obtain rfl : χ = φ := Set.mem_singleton_iff.mp (hβ χ hχ)
      exact hilbertL_imp_refl C χ
  exact hφ (hΓ.imp_closed hdisj himp)

/-- If `φ` is not derivable in `HilbertL C`, then `(theoremsL C, {φ})` is `L`-independent. -/
lemma independentL_theoremsL_singleton {C : Set Condition} {φ : Formula Pr}
    (h : ¬ HilbertL C φ) : IndependentL C (theoremsL C) {φ} :=
  independentL_singleton_of_isTheoryL (isTheoryL_theoremsL C) h

end Theories

/-! ### Canonical `L`-States, Canonical Frame, Canonical `L`-Model, and Truth Lemma -/

/-- A canonical `L`-state over `Pr` and `C` is a prime `L`-theory. -/
@[ext]
structure CanonicalLState (Pr : Type u) [Infinite Pr] (C : Set Condition) : Type u where
  /-- Underlying set of formulas of the prime `L`-theory. -/
  carrier : Set (Formula Pr)
  /-- Proof that `carrier` is a prime `L`-theory. -/
  isPrime : IsPrimeTheoryL C carrier

namespace CanonicalLState

variable {Pr : Type u} [Infinite Pr] {C : Set Condition}

/-- Partial order on `CanonicalLState Pr C` ordered by inclusion of underlying carriers. -/
instance instPartialOrder : PartialOrder (CanonicalLState Pr C) where
  le s t := s.carrier ⊆ t.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ hst hts := CanonicalLState.ext (Set.Subset.antisymm hst hts)

/-- Order characterization on `CanonicalLState Pr C`: `s ≤ t ↔ s.carrier ⊆ t.carrier`. -/
@[simp, grind =] lemma le_iff_subset (s t : CanonicalLState Pr C) :
    s ≤ t ↔ s.carrier ⊆ t.carrier := by rfl

/-- Bounded order on `CanonicalLState Pr C` with `⊥ = ∅` and `⊤ = Set.univ`. -/
instance instBoundedOrder : BoundedOrder (CanonicalLState Pr C) where
  bot := ⟨∅, isPrimeTheoryL_empty C⟩
  top := ⟨Set.univ, isPrimeTheoryL_univ C⟩
  bot_le _ := Set.empty_subset _
  le_top _ := Set.subset_univ _

/-- Carrier of the bottom canonical state `⊥`. -/
@[simp, grind =] lemma bot_carrier : (⊥ : CanonicalLState Pr C).carrier = ∅ := by rfl

/-- Carrier of the top canonical state `⊤`. -/
@[simp, grind =] lemma top_carrier : (⊤ : CanonicalLState Pr C).carrier = Set.univ := by rfl

/-- Characterization of equality with `⊥` via carrier emptiness. -/
lemma eq_bot_iff (s : CanonicalLState Pr C) : s = ⊥ ↔ s.carrier = ∅ :=
  ⟨fun h => h ▸ bot_carrier, fun h => CanonicalLState.ext (h.trans bot_carrier.symm)⟩

/-- Characterization of equality with `⊤` via full carrier. -/
lemma eq_top_iff (s : CanonicalLState Pr C) : s = ⊤ ↔ s.carrier = Set.univ :=
  ⟨fun h => h ▸ top_carrier, fun h => CanonicalLState.ext (h.trans top_carrier.symm)⟩

/-- Underlying `L`-theory property of a `CanonicalLState`. -/
lemma isTheoryL (s : CanonicalLState Pr C) : IsTheoryL C s.carrier :=
  s.isPrime.isTheoryL

end CanonicalLState

section CanonicalModel

variable {Pr : Type u} [Infinite Pr]

/-- Canonical ternary accessibility relation `R s t u` on `CanonicalLState Pr C`. -/
def canonicalR {C : Set Condition} (s t u : CanonicalLState Pr C) : Prop :=
  ∀ ⦃φ ψ⦄, .imp φ ψ ∈ s.carrier → φ ∈ t.carrier → ψ ∈ u.carrier

/-- Definitional unfolding of `canonicalR`. -/
lemma canonicalR_def {C : Set Condition} (s t u : CanonicalLState Pr C) :
    canonicalR s t u =
      (∀ ⦃φ ψ⦄, .imp φ ψ ∈ s.carrier → φ ∈ t.carrier → ψ ∈ u.carrier) := by rfl

/-- Characterization of `canonicalR`. -/
lemma canonicalR_iff {C : Set Condition} (s t u : CanonicalLState Pr C) :
    canonicalR s t u ↔
      ∀ ⦃φ ψ⦄, .imp φ ψ ∈ s.carrier → φ ∈ t.carrier → ψ ∈ u.carrier := by rfl

/-- Canonical Routley star `s* = { φ | ¬φ ∉ s }` on `CanonicalLState Pr C`. -/
def canonicalStar {C : Set Condition} (s : CanonicalLState Pr C) : CanonicalLState Pr C where
  carrier := { φ | .neg φ ∉ s.carrier }
  isPrime := by
    refine ⟨⟨fun {φ ψ} hφ hψ hand => ?_, fun {φ ψ} hφ himp hψ => ?_⟩, fun {φ ψ} hor => ?_⟩
    · rcases s.isPrime.or_mem (s.isTheoryL.imp_closed hand (hilbertL_neg_and_imp C φ ψ)) with
        hnφ | hnψ
      · exact hφ hnφ
      · exact hψ hnψ
    · exact hφ (s.isTheoryL.imp_closed hψ (HilbertL.con himp))
    · by_contra hnor
      push Not at hnor
      simp only [Set.mem_ofPred_eq, not_not] at hnor
      exact hor (s.isTheoryL.imp_closed (s.isTheoryL.and_mem hnor.1 hnor.2)
        (hilbertL_and_neg_imp C φ ψ))

/-- Carrier projection of `canonicalStar`. -/
@[simp, grind =] lemma canonicalStar_carrier {C : Set Condition} (s : CanonicalLState Pr C) :
    (canonicalStar s).carrier = { φ | .neg φ ∉ s.carrier } := by rfl

/-- Membership characterization for `(canonicalStar s).carrier`. -/
lemma mem_canonicalStar_iff {C : Set Condition} (s : CanonicalLState Pr C) (φ : Formula Pr) :
    φ ∈ (canonicalStar s).carrier ↔ .neg φ ∉ s.carrier := by rfl

/-- Canonical epistemic accessibility `Q s t` on `CanonicalLState Pr C`. -/
def canonicalQ {C : Set Condition} (s t : CanonicalLState Pr C) : Prop :=
  ∀ ⦃φ⦄, .box φ ∈ s.carrier → φ ∈ t.carrier

/-- Definitional unfolding of `canonicalQ`. -/
lemma canonicalQ_def {C : Set Condition} (s t : CanonicalLState Pr C) :
    canonicalQ s t = (∀ ⦃φ⦄, .box φ ∈ s.carrier → φ ∈ t.carrier) := by rfl

/-- Characterization of `canonicalQ`. -/
lemma canonicalQ_iff {C : Set Condition} (s t : CanonicalLState Pr C) :
    canonicalQ s t ↔ ∀ ⦃φ⦄, .box φ ∈ s.carrier → φ ∈ t.carrier := by rfl

/-- Canonical auxiliary accessibility `Q_L s t` on `CanonicalLState Pr C`. -/
def canonicalQL {C : Set Condition} (s t : CanonicalLState Pr C) : Prop :=
  ∀ ⦃φ⦄, .boxL φ ∈ s.carrier → φ ∈ t.carrier

/-- Definitional unfolding of `canonicalQL`. -/
lemma canonicalQL_def {C : Set Condition} (s t : CanonicalLState Pr C) :
    canonicalQL s t = (∀ ⦃φ⦄, .boxL φ ∈ s.carrier → φ ∈ t.carrier) := by rfl

/-- Characterization of `canonicalQL`. -/
lemma canonicalQL_iff {C : Set Condition} (s t : CanonicalLState Pr C) :
    canonicalQL s t ↔ ∀ ⦃φ⦄, .boxL φ ∈ s.carrier → φ ∈ t.carrier := by rfl

/-- `canonicalStar` maps `⊤` to `⊥`. -/
@[simp, grind =] lemma canonicalStar_top (C : Set Condition) :
    canonicalStar (⊤ : CanonicalLState Pr C) = ⊥ := by
  ext φ
  simp

/-- `canonicalStar` maps `⊥` to `⊤`. -/
@[simp, grind =] lemma canonicalStar_bot (C : Set Condition) :
    canonicalStar (⊥ : CanonicalLState Pr C) = ⊤ := by
  ext φ
  simp

/-- `canonicalQ ⊥ s` holds for every canonical state `s`. -/
lemma canonicalQ_bot_left {C : Set Condition} (s : CanonicalLState Pr C) :
    canonicalQ (⊥ : CanonicalLState Pr C) s := by
  intro φ hφ
  show φ ∈ s.carrier
  exact False.elim (by simp at hφ)

/-- `canonicalQL ⊥ s` holds for every canonical state `s`. -/
lemma canonicalQL_bot_left {C : Set Condition} (s : CanonicalLState Pr C) :
    canonicalQL (⊥ : CanonicalLState Pr C) s := by
  intro φ hφ
  show φ ∈ s.carrier
  exact False.elim (by simp at hφ)

/-- Only `⊤` is `canonicalQ`-accessible from `⊤`. -/
lemma canonicalQ_top_eq {C : Set Condition} {s : CanonicalLState Pr C}
    (h : canonicalQ ⊤ s) : s = ⊤ := by
  ext φ
  exact ⟨fun _ => trivial, fun _ => h trivial⟩

/-- Only `⊤` is `canonicalQL`-accessible from `⊤`. -/
lemma canonicalQL_top_eq {C : Set Condition} {s : CanonicalLState Pr C}
    (h : canonicalQL ⊤ s) : s = ⊤ := by
  ext φ
  exact ⟨fun _ => trivial, fun _ => h trivial⟩

/-- `canonicalR ⊥ s t` holds for all canonical states `s, t`. -/
lemma canonicalR_bot_left {C : Set Condition} (s t : CanonicalLState Pr C) :
    canonicalR (⊥ : CanonicalLState Pr C) s t := by
  intro _ _ h
  simp at h

/-- `canonicalR ⊤ s t` forces `s = ⊥` or `t = ⊤`. -/
lemma canonicalR_top_eq {C : Set Condition} {s t : CanonicalLState Pr C}
    (h : canonicalR ⊤ s t) : s = ⊥ ∨ t = ⊤ := by
  rw [or_iff_not_imp_left]
  intro hs
  have hne : s.carrier.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (mt (CanonicalLState.eq_bot_iff s).mpr hs)
  obtain ⟨φ, hφ⟩ := hne
  ext ψ
  exact ⟨fun _ => trivial, fun _ => h trivial hφ⟩

/-- Canonical Routley–Meyer frame over `CanonicalLState Pr C`. -/
def canonicalFrame (C : Set Condition) : Frame (CanonicalLState Pr C) where
  RSet := { p | canonicalR p.1 p.2.1 p.2.2 }
  star := canonicalStar
  QSet := { p | canonicalQ p.1 p.2 }
  QLSet := { p | canonicalQL p.1 p.2 }
  R_anti_left hs hr _ _ himp ht := hr (hs himp) ht
  R_anti_mid ht hr _ _ himp ht' := hr himp (ht ht')
  R_mono_right hu hr _ _ himp ht := hu (hr himp ht)
  star_anti _ _ hst _ hφ hns := hφ (hst hns)
  Q_anti_left hs hq _ hbox := hq (hs hbox)
  Q_mono_right ht hq _ hbox := ht (hq hbox)
  QL_anti_left hs hq _ hbox := hq (hs hbox)
  QL_mono_right ht hq _ hbox := ht (hq hbox)

/-- Definitional characterization of `canonicalFrame`. -/
lemma canonicalFrame_def (C : Set Condition) :
    (canonicalFrame (Pr := Pr) C).R = canonicalR ∧
      (canonicalFrame (Pr := Pr) C).star = canonicalStar ∧
      (canonicalFrame (Pr := Pr) C).Q = canonicalQ ∧
      (canonicalFrame (Pr := Pr) C).QL = canonicalQL := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Ternary relation projection of `canonicalFrame`. -/
@[simp, grind =] lemma canonicalFrame_R (C : Set Condition) :
    (canonicalFrame (Pr := Pr) C).R = canonicalR := by rfl

/-- Routley star projection of `canonicalFrame`. -/
@[simp, grind =] lemma canonicalFrame_star (C : Set Condition) :
    (canonicalFrame (Pr := Pr) C).star = canonicalStar := by rfl

/-- Epistemic accessibility projection of `canonicalFrame`. -/
@[simp, grind =] lemma canonicalFrame_Q (C : Set Condition) :
    (canonicalFrame (Pr := Pr) C).Q = canonicalQ := by rfl

/-- Auxiliary accessibility projection of `canonicalFrame`. -/
@[simp, grind =] lemma canonicalFrame_QL (C : Set Condition) :
    (canonicalFrame (Pr := Pr) C).QL = canonicalQL := by rfl

private def fstImp : Formula Pr → Formula Pr
  | .imp a _ => a
  | x => x

private def sndImp : Formula Pr → Formula Pr
  | .imp _ b => b
  | x => x

/-- For every canonical state `s`, `(theoremsL C, { φ → ψ | φ ∈ s ∧ ψ ∉ s })` is `L`-independent,
yielding a prime `L`-theory `x` containing `theoremsL C` with `canonicalR x s s`. -/
lemma exists_canonicalR_refl_witness (C : Set Condition) (s : CanonicalLState Pr C) :
    ∃ x : CanonicalLState Pr C, theoremsL C ⊆ x.carrier ∧ canonicalR x s s := by
  let Δ : Set (Formula Pr) := { χ | ∃ φ ψ, χ = .imp φ ψ ∧ φ ∈ s.carrier ∧ ψ ∉ s.carrier }
  have hind : IndependentL C (theoremsL C) Δ := by
    rintro ⟨α, l₁, β, l₂, hα, hβ, hprov⟩
    have hconj : HilbertL C (Formula.conjList1 α l₁) :=
      hilbertL_conjList1_of_forall fun χ hχ => (mem_theoremsL_iff C χ).mp (hα χ hχ)
    have hdisj : HilbertL C (Formula.disjList1 β l₂) := HilbertL.mp hprov hconj
    let p₀ : Formula Pr × Formula Pr := (fstImp β, sndImp β)
    let ps : List (Formula Pr × Formula Pr) := l₂.map (fun y => (fstImp y, sndImp y))
    have hβ_eq : .imp p₀.1 p₀.2 = β := by
      obtain ⟨φ, ψ, rfl, _, _⟩ := hβ β List.mem_cons_self
      rfl
    have hl₂_eq : ps.map (fun p => .imp p.1 p.2) = l₂ := by
      have hmem : ∀ y ∈ l₂, y ∈ Δ := fun y hy => hβ y (List.mem_cons_of_mem β hy)
      dsimp only [ps]
      clear hβ hprov hdisj ps
      induction l₂ with
      | nil => rfl
      | cons y t ih =>
        obtain ⟨φ, ψ, rfl, _, _⟩ := hmem y List.mem_cons_self
        simp only [List.map_cons, fstImp, sndImp]
        exact congrArg (Formula.imp φ ψ :: ·) (ih fun z hz => hmem z (List.mem_cons_of_mem _ hz))
    have himp_list : HilbertL C (.imp (Formula.conjList1 p₀.1 (ps.map Prod.fst))
        (Formula.disjList1 p₀.2 (ps.map Prod.snd))) := by
      have hcomb := hilbertL_disjList1_imp_imp C p₀.1 p₀.2 ps
      rw [hβ_eq, hl₂_eq] at hcomb
      exact HilbertL.mp hcomb hdisj
    have hfst_mem : ∀ φ ∈ p₀.1 :: ps.map Prod.fst, φ ∈ s.carrier := by
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hmap
      · obtain ⟨a, b, rfl, ha, _⟩ := hβ β List.mem_cons_self
        exact ha
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (by simpa [ps] using hmap)
        obtain ⟨a, b, rfl, ha, _⟩ := hβ y (List.mem_cons_of_mem β hy)
        exact ha
    have hsnd_mem : Formula.disjList1 p₀.2 (ps.map Prod.snd) ∈ s.carrier :=
      s.isTheoryL.imp_closed (s.isTheoryL.conjList1_mem hfst_mem) himp_list
    obtain ⟨ψ, hψ_mem, hψs⟩ := s.isPrime.disjList1_mem hsnd_mem
    rcases List.mem_cons.mp hψ_mem with rfl | hmap
    · obtain ⟨a, b, rfl, _, hb⟩ := hβ β List.mem_cons_self
      exact hb hψs
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (by simpa [ps] using hmap)
      obtain ⟨a, b, rfl, _, hb⟩ := hβ y (List.mem_cons_of_mem β hy)
      exact hb hψs
  obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L hind
  refine ⟨⟨Θ, hprime⟩, hsub, fun φ ψ himp hφ => ?_⟩
  by_contra hψ
  exact Set.disjoint_left.mp hdisj ⟨φ, ψ, rfl, hφ, hψ⟩ himp

/-- Canonical `L`-frame `(canonicalFrame C, { s | theoremsL C ⊆ s.carrier })`, unconditionally a
valid `LFrame` for every `C : Set Condition`. -/
def canonicalLFrame (C : Set Condition) : LFrame (CanonicalLState Pr C) where
  toFrame := canonicalFrame C
  L := { s | theoremsL C ⊆ s.carrier }
  L_upper _ _ hst hs := Set.Subset.trans hs hst
  L_refl_witness s := exists_canonicalR_refl_witness C s
  L_order hs hr _ hφ := hr (hs (hilbertL_imp_refl C _)) hφ

/-- Definitional characterization of `canonicalLFrame`. -/
lemma canonicalLFrame_def (C : Set Condition) :
    (canonicalLFrame (Pr := Pr) C).toFrame = canonicalFrame C ∧
      (canonicalLFrame (Pr := Pr) C).L = { s | theoremsL C ⊆ s.carrier } := by
  exact ⟨rfl, rfl⟩

/-- Underlying `Frame` projection of `canonicalLFrame`. -/
@[simp, grind =] lemma canonicalLFrame_toFrame (C : Set Condition) :
    (canonicalLFrame (Pr := Pr) C).toFrame = canonicalFrame C := by rfl

/-- Designated `L` set of `canonicalLFrame`. -/
lemma canonicalLFrame_L (C : Set Condition) :
    (canonicalLFrame (Pr := Pr) C).L = { s | theoremsL C ⊆ s.carrier } := by rfl

/-- Membership characterization for `(canonicalLFrame C).L`. -/
@[simp, grind =] lemma mem_canonicalLFrame_L_iff (C : Set Condition)
    (s : CanonicalLState Pr C) :
    s ∈ (canonicalLFrame C).L ↔ theoremsL C ⊆ s.carrier := by rfl

/-- Canonical `L`-model `(canonicalLFrame C, fun p => { s | .var p ∈ s.carrier })`. -/
def canonicalLModel (C : Set Condition) : LModel (CanonicalLState Pr C) Pr where
  frame := canonicalLFrame C
  val p := { s | .var p ∈ s.carrier }
  val_upper _ _ _ hst hs := hst hs

/-- Definitional unfolding of `canonicalLModel`. -/
lemma canonicalLModel_def (C : Set Condition) :
    canonicalLModel (Pr := Pr) C =
      ⟨canonicalLFrame C, fun p => { s | .var p ∈ s.carrier },
        fun _ _ _ hst hs => hst hs⟩ := by rfl

/-- Frame projection of `canonicalLModel`. -/
@[simp, grind =] lemma canonicalLModel_frame (C : Set Condition) :
    (canonicalLModel (Pr := Pr) C).frame = canonicalLFrame C := by rfl

/-- Valuation projection of `canonicalLModel`. -/
@[simp, grind =] lemma canonicalLModel_val (C : Set Condition) (p : Pr) :
    (canonicalLModel C).val p = { s | .var p ∈ s.carrier } := by rfl

private lemma disjList1_mem_imp_bad {C : Set Condition} (s u : CanonicalLState Pr C)
    {ψ : Formula Pr} {l : List (Formula Pr)}
    (h : ∀ γ ∈ ψ :: l, ∃ χ ∉ u.carrier, .imp γ χ ∈ s.carrier) :
    ∃ χ ∉ u.carrier, .imp (Formula.disjList1 ψ l) χ ∈ s.carrier := by
  induction l generalizing ψ with
  | nil => exact h ψ List.mem_cons_self
  | cons δ t ih =>
    rw [Formula.disjList1_cons]
    obtain ⟨χ₁, hχ₁u, hχ₁s⟩ := h ψ List.mem_cons_self
    obtain ⟨χ₂, hχ₂u, hχ₂s⟩ := ih fun γ hγ => h γ (List.mem_cons_of_mem ψ hγ)
    refine ⟨.or χ₁ χ₂, ?_, ?_⟩
    · intro hor
      rcases u.isPrime.or_mem hor with h1 | h2
      · exact hχ₁u h1
      · exact hχ₂u h2
    · have hs₁ : .imp ψ (.or χ₁ χ₂) ∈ s.carrier :=
        s.isTheoryL.imp_closed hχ₁s
          (HilbertL.aff (hilbertL_imp_refl C ψ) (hilbertL_or_left C χ₁ χ₂))
      have hs₂ : .imp (Formula.disjList1 δ t) (.or χ₁ χ₂) ∈ s.carrier :=
        s.isTheoryL.imp_closed hχ₂s
          (HilbertL.aff (hilbertL_imp_refl C _) (hilbertL_or_right C χ₁ χ₂))
      exact s.isTheoryL.imp_closed (s.isTheoryL.and_mem hs₁ hs₂)
        (hilbertL_or_imp_distrib C ψ (Formula.disjList1 δ t) (.or χ₁ χ₂))

/-- Canonical `L`-model Truth Lemma: for every `C : Set Condition`, canonical state `s`, and
formula `φ`, satisfaction at `s` in `canonicalLModel C` coincides with membership in
`s.carrier`. -/
@[simp] theorem canonicalLModel_satisfies_iff (C : Set Condition)
    (s : CanonicalLState Pr C) (φ : Formula Pr) :
    (canonicalLModel C).toModel.Satisfies s φ ↔ φ ∈ s.carrier := by
  induction φ generalizing s with
  | var p => simp
  | and α β ihα ihβ =>
    rw [Model.satisfies_and, ihα, ihβ]
    exact ⟨fun ⟨hα, hβ⟩ => s.isTheoryL.and_mem hα hβ,
      fun h => ⟨s.isTheoryL.imp_closed h (hilbertL_and_left C α β),
        s.isTheoryL.imp_closed h (hilbertL_and_right C α β)⟩⟩
  | or α β ihα ihβ =>
    rw [Model.satisfies_or, ihα, ihβ]
    exact ⟨fun h => h.elim
        (fun hα => s.isTheoryL.imp_closed hα (hilbertL_or_left C α β))
        (fun hβ => s.isTheoryL.imp_closed hβ (hilbertL_or_right C α β)),
      fun h => s.isPrime.or_mem h⟩
  | neg α ihα =>
    rw [Model.satisfies_neg]
    simp only [LModel.toModel_frame, canonicalLModel_frame, canonicalLFrame_toFrame,
      canonicalFrame_star, ihα, canonicalStar_carrier, Set.mem_ofPred_eq, not_not]
  | imp α β ihα ihβ =>
    rw [Model.satisfies_imp]
    simp only [LModel.toModel_frame, canonicalLModel_frame, canonicalLFrame_toFrame,
      canonicalFrame_R]
    constructor
    · intro hs
      by_contra hnot
      let Γ₁ : Set (Formula Pr) := { χ | .imp α χ ∈ s.carrier }
      have hΓ₁_th : IsTheoryL C Γ₁ :=
        isTheoryL_preimage s.isTheoryL (.imp α)
          (fun a b => hilbertL_imp_and_distrib C α a b)
          (fun h => HilbertL.aff (hilbertL_imp_refl C α) h)
      obtain ⟨Θu, hu_prime, hu_sub, hu_disj⟩ :=
        extension_L (independentL_singleton_of_isTheoryL hΓ₁_th hnot)
      let u : CanonicalLState Pr C := ⟨Θu, hu_prime⟩
      have hβu : β ∉ u.carrier := Set.disjoint_singleton_left.mp hu_disj
      let Δ₂ : Set (Formula Pr) := { γ | ∃ χ ∉ u.carrier, .imp γ χ ∈ s.carrier }
      have hind₂ : IndependentL C {α} Δ₂ := by
        rintro ⟨φ, l₁, ψ, l₂, h₁, h₂, hprov⟩
        have hα_conj : HilbertL C (.imp α (Formula.conjList1 φ l₁)) :=
          hilbertL_imp_conjList1 fun x hx => by
            obtain rfl : x = α := Set.mem_singleton_iff.mp (h₁ x hx)
            exact hilbertL_imp_refl C x
        have hα_disj : HilbertL C (.imp α (Formula.disjList1 ψ l₂)) :=
          hilbertL_imp_trans hα_conj hprov
        obtain ⟨χ, hχu, hχs⟩ := disjList1_mem_imp_bad s u h₂
        have hαχ : .imp α χ ∈ s.carrier :=
          s.isTheoryL.imp_closed hχs (HilbertL.aff hα_disj (hilbertL_imp_refl C χ))
        exact hχu (hu_sub hαχ)
      obtain ⟨Θt, ht_prime, ht_sub, ht_disj⟩ := extension_L hind₂
      let t : CanonicalLState Pr C := ⟨Θt, ht_prime⟩
      have hαt : α ∈ t.carrier := ht_sub (Set.mem_singleton α)
      have hRstu : canonicalR s t u := by
        intro γ χ himp hγt
        by_contra hχu
        exact Set.disjoint_left.mp ht_disj ⟨χ, hχu, himp⟩ hγt
      exact hβu ((ihβ u).mp (hs t u hRstu ((ihα t).mpr hαt)))
    · intro himp t u hRstu hαt
      exact (ihβ u).mpr (hRstu himp ((ihα t).mp hαt))
  | box α ihα =>
    rw [Model.satisfies_box]
    simp only [LModel.toModel_frame, canonicalLModel_frame, canonicalLFrame_toFrame,
      canonicalFrame_Q]
    constructor
    · intro hs
      by_contra hnot
      have hth : IsTheoryL C { χ | .box χ ∈ s.carrier } :=
        isTheoryL_preimage s.isTheoryL .box
          (hilbertL_box_and_imp C) (fun h => HilbertL.boxMon h)
      obtain ⟨Θt, ht_prime, ht_sub, ht_disj⟩ :=
        extension_L (independentL_singleton_of_isTheoryL hth hnot)
      let t : CanonicalLState Pr C := ⟨Θt, ht_prime⟩
      have hαt : α ∉ t.carrier := Set.disjoint_singleton_left.mp ht_disj
      have hQst : canonicalQ s t := fun _ hbox => ht_sub hbox
      exact hαt ((ihα t).mp (hs t hQst))
    · intro hbox t hQst
      exact (ihα t).mpr (hQst hbox)
  | boxL α ihα =>
    rw [Model.satisfies_boxL]
    simp only [LModel.toModel_frame, canonicalLModel_frame, canonicalLFrame_toFrame,
      canonicalFrame_QL]
    constructor
    · intro hs
      by_contra hnot
      have hth : IsTheoryL C { χ | .boxL χ ∈ s.carrier } :=
        isTheoryL_preimage s.isTheoryL .boxL
          (hilbertL_boxL_and_imp C) (fun h => HilbertL.boxLMon h)
      obtain ⟨Θt, ht_prime, ht_sub, ht_disj⟩ :=
        extension_L (independentL_singleton_of_isTheoryL hth hnot)
      let t : CanonicalLState Pr C := ⟨Θt, ht_prime⟩
      have hαt : α ∉ t.carrier := Set.disjoint_singleton_left.mp ht_disj
      have hQLst : canonicalQL s t := fun _ hbox => ht_sub hbox
      exact hαt ((ihα t).mp (hs t hQLst))
    · intro hbox t hQLst
      exact (ihα t).mpr (hQLst hbox)

/-- Truth Lemma transferred to any model over `canonicalFrame C` with canonical variable
valuation `V(p) = { s | .var p ∈ s.carrier }`. -/
theorem canonicalFrame_model_satisfies_iff (C : Set Condition)
    (M : Model (CanonicalLState Pr C) Pr)
    (hF : M.frame = canonicalFrame C)
    (hV : ∀ p, M.val p = { s | .var p ∈ s.carrier })
    (s : CanonicalLState Pr C) (φ : Formula Pr) :
    M.Satisfies s φ ↔ φ ∈ s.carrier := by
  have hM : M = (canonicalLModel C).toModel := by
    refine Model.ext ?_ (funext fun p => ?_)
    · rw [hF, LModel.toModel_frame, canonicalLModel_frame, canonicalLFrame_toFrame]
    · rw [hV p, LModel.toModel_val, canonicalLModel_val]
  rw [hM, canonicalLModel_satisfies_iff C s φ]

/-- For every `C : Set Condition` and formula `φ`, `HilbertL C φ` holds iff `φ` is valid in the
canonical `L`-model `canonicalLModel C`. -/
theorem hilbertL_iff_canonicalLModel_valid (C : Set Condition) (φ : Formula Pr) :
    HilbertL C φ ↔ (canonicalLModel C).Valid φ := by
  rw [LModel.valid_iff]
  constructor
  · intro h s hsL
    rw [canonicalLModel_satisfies_iff]
    rw [canonicalLModel_frame, mem_canonicalLFrame_L_iff] at hsL
    exact hsL ((mem_theoremsL_iff C φ).mpr h)
  · intro hval
    by_contra hnot
    obtain ⟨Θ, hprime, hsub, hdisj⟩ := extension_L (independentL_theoremsL_singleton hnot)
    let s : CanonicalLState Pr C := ⟨Θ, hprime⟩
    have hsL : s ∈ (canonicalLModel C).frame.L := by
      rw [canonicalLModel_frame, mem_canonicalLFrame_L_iff]
      exact hsub
    have hsat := hval s hsL
    rw [canonicalLModel_satisfies_iff] at hsat
    exact Set.disjoint_singleton_left.mp hdisj hsat

end CanonicalModel

end Papers.arxiv_2206_03109
