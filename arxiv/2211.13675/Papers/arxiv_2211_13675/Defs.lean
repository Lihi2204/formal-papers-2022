module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Connor Berson, Hoang Anh Just,
   "On Perfect Bases in Finite Abelian Groups", arXiv:2211.13675,
   https://arxiv.org/abs/2211.13675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card

/-!
# Definitions and Fundamental Counting Identities for Perfect Bases

This module formalizes the foundational definitions and basic structural properties of $h$-fold
sumsets, restricted $h$-fold sumsets, $s$-bases, perfect $s$-bases, additive bases of order $s$,
restricted $s$-bases, and perfect restricted $s$-bases in finite additive abelian groups, following
Sections 1–3 of B. Bajnok, C. Berson, and H. A. Just, *On Perfect Bases in Finite Abelian Groups*,
`arXiv:2211.13675`.

## Main declarations

- `Papers.arxiv_2211_13675.hFoldAddSumset`: the $h$-fold sumset $hA$ of a finite subset $A$.
- `Papers.arxiv_2211_13675.IsAddBasis`: predicate asserting $\bigcup_{h=0}^s hA = G$.
- `Papers.arxiv_2211_13675.IsPerfectAddBasis`: predicate asserting that every element of $G$ has a
  unique representation (up to order of summands) as a sum of at most $s$ elements of $A$.
- `Papers.arxiv_2211_13675.IsAddBasisOfOrder`: predicate asserting $sB = G$.
- `Papers.arxiv_2211_13675.restrictedHFoldAddSumset`: the $h$-fold restricted sumset
  $h\hat{\;}A$ of sums of $h$ pairwise distinct elements of $A$.
- `Papers.arxiv_2211_13675.IsRestrictedAddBasis`: predicate asserting that every element of $G$
  is the sum of at most $s$ pairwise distinct elements of $A$.
- `Papers.arxiv_2211_13675.IsPerfectRestrictedAddBasis`: predicate asserting that every element of
  $G$ has a unique representation as the sum of at most $s$ pairwise distinct elements of $A$.
- `Papers.arxiv_2211_13675.IsPerfectAddBasis.card_group_eq` and
  `Papers.arxiv_2211_13675.IsPerfectRestrictedAddBasis.card_group_eq`: exact group-order
  formulas $|G| = \binom{|A| + s}{s}$ and $|G| = \sum_{h=0}^s \binom{|A|}{h}$.

## Source correspondence

- `main.tex` (Section 1, lines 83–116):
  - $h$-fold sumset $hA$: `hFoldAddSumset`.
  - $s$-basis: `IsAddBasis`.
  - Perfect $s$-basis: `IsPerfectAddBasis`.
  - Additive basis of order $s$: `IsAddBasisOfOrder`.
  - Restricted $h$-fold sumset $h\hat{\;}A$: `restrictedHFoldAddSumset`.
  - Restricted $s$-basis and perfect restricted $s$-basis: `IsRestrictedAddBasis`,
    `IsPerfectRestrictedAddBasis`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2211_13675

section Definitions

variable {G : Type*} [AddCommMonoid G]

/-- The $h$-fold sumset $hA$ of a finite subset $A$ of an additive commutative monoid, consisting
of all sums of $h$ (not necessarily distinct) elements of $A$. -/
def hFoldAddSumset [DecidableEq G] (A : Finset G) (h : ℕ) : Finset G :=
  (A.sym h).image fun m : Sym G h ↦ (m : Multiset G).sum

/-- A finite subset $A$ of an additive commutative monoid $G$ is an *$s$-basis* if every element
of $G$ can be written as a sum of at most $s$ (not necessarily distinct) elements of $A$. -/
def IsAddBasis (A : Finset G) (s : ℕ) : Prop :=
  ∀ g : G, ∃ h ≤ s, ∃ m : Sym G h, (∀ a ∈ m, a ∈ A) ∧ (m : Multiset G).sum = g

/-- A finite subset $A$ of an additive commutative monoid $G$ is a *perfect $s$-basis* if every
element of $G$ can be written uniquely (up to permutation of summands) as a sum of at most $s$
(not necessarily distinct) elements of $A$. -/
def IsPerfectAddBasis (A : Finset G) (s : ℕ) : Prop :=
  ∀ g : G, ∃! p : Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A },
    (p.2.1 : Multiset G).sum = g

/-- A finite subset $B$ of an additive commutative monoid $G$ is an *additive basis of order $s$*
if every element of $G$ can be written as a sum of exactly $s$ (not necessarily distinct) elements
of $B$. -/
def IsAddBasisOfOrder (B : Finset G) (s : ℕ) : Prop :=
  ∀ g : G, ∃ m : Sym G s, (∀ a ∈ m, a ∈ B) ∧ (m : Multiset G).sum = g

/-- The $h$-fold restricted sumset $h\hat{\;}A$ of a finite subset $A$, consisting of all sums of
$h$ pairwise distinct elements of $A$. -/
def restrictedHFoldAddSumset [DecidableEq G] (A : Finset G) (h : ℕ) : Finset G :=
  (A.powersetCard h).image fun S ↦ ∑ x ∈ S, x

/-- A finite subset $A$ of an additive commutative monoid $G$ is a *restricted $s$-basis* if every
element of $G$ can be written as a sum of at most $s$ pairwise distinct elements of $A$. -/
def IsRestrictedAddBasis (A : Finset G) (s : ℕ) : Prop :=
  ∀ g : G, ∃ S ⊆ A, S.card ≤ s ∧ ∑ x ∈ S, x = g

/-- A finite subset $A$ of an additive commutative monoid $G$ is a *perfect restricted $s$-basis*
if every element of $G$ can be written uniquely as a sum of at most $s$ pairwise distinct elements
of $A$. -/
def IsPerfectRestrictedAddBasis (A : Finset G) (s : ℕ) : Prop :=
  ∀ g : G, ∃! S : { S : Finset G // S ⊆ A ∧ S.card ≤ s }, ∑ x ∈ S.1, x = g

end Definitions

section BasicAPI

variable {G : Type*} [AddCommMonoid G]

/-- Definitional unfolding of `hFoldAddSumset`. -/
theorem hFoldAddSumset_def [DecidableEq G] (A : Finset G) (h : ℕ) :
    hFoldAddSumset A h = (A.sym h).image fun m : Sym G h ↦ (m : Multiset G).sum :=
  rfl

/-- Membership characterization for `hFoldAddSumset`. -/
@[simp]
theorem mem_hFoldAddSumset_iff [DecidableEq G] {A : Finset G} {h : ℕ} {g : G} :
    g ∈ hFoldAddSumset A h ↔ ∃ m : Sym G h, (∀ a ∈ m, a ∈ A) ∧ (m : Multiset G).sum = g := by
  simp [hFoldAddSumset, Finset.mem_sym_iff]

/-- The $0$-fold sumset of any subset $A$ is $\{0\}$. -/
@[simp]
theorem hFoldAddSumset_zero [DecidableEq G] (A : Finset G) :
    hFoldAddSumset A 0 = {0} := by
  ext g
  simp only [mem_hFoldAddSumset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨m, _, rfl⟩
    rw [Sym.eq_nil_of_card_zero m]
    simp
  · rintro rfl
    exact ⟨Sym.nil, by simp, by simp⟩

/-- The $1$-fold sumset of $A$ is $A$ itself. -/
@[simp]
theorem hFoldAddSumset_one [DecidableEq G] (A : Finset G) :
    hFoldAddSumset A 1 = A := by
  ext g
  simp only [mem_hFoldAddSumset_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a, s, rfl⟩ := Sym.exists_eq_cons_of_succ m
    rw [Sym.eq_nil_of_card_zero s]
    simpa [Sym.coe_cons, Sym.coe_nil] using hm a (Sym.mem_cons_self a _)
  · intro hg
    refine ⟨g ::ₛ Sym.nil, fun a ha ↦ ?_, by simp [Sym.coe_cons, Sym.coe_nil]⟩
    simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at ha
    rwa [ha]

/-- Monotonicity of $h$-fold sumsets in the base set. -/
theorem hFoldAddSumset_mono [DecidableEq G] {A B : Finset G} (hAB : A ⊆ B) (h : ℕ) :
    hFoldAddSumset A h ⊆ hFoldAddSumset B h := by
  intro g hg
  rcases mem_hFoldAddSumset_iff.mp hg with ⟨m, hm, rfl⟩
  exact mem_hFoldAddSumset_iff.mpr ⟨m, fun a ha ↦ hAB (hm a ha), rfl⟩

/-- Recursive decomposition $(h+1)A = hA + A$ of $h$-fold sumsets. -/
theorem hFoldAddSumset_succ [DecidableEq G] (A : Finset G) (h : ℕ) :
    hFoldAddSumset A (h + 1) = hFoldAddSumset A h + A := by
  ext g
  simp only [mem_hFoldAddSumset_iff, Finset.mem_add]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a, s, rfl⟩ := Sym.exists_eq_cons_of_succ m
    refine ⟨(s : Multiset G).sum, ⟨s, fun b hb ↦ hm b (Sym.mem_cons_of_mem hb), rfl⟩,
      a, hm a (Sym.mem_cons_self a s), ?_⟩
    simp [Sym.coe_cons, add_comm]
  · rintro ⟨x, ⟨s, hs, rfl⟩, a, ha, rfl⟩
    refine ⟨a ::ₛ s, fun b hb ↦ ?_, ?_⟩
    · rcases Sym.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hs b hb'
    · simp [Sym.coe_cons, add_comm]

/-- Definitional unfolding of `restrictedHFoldAddSumset`. -/
theorem restrictedHFoldAddSumset_def [DecidableEq G] (A : Finset G) (h : ℕ) :
    restrictedHFoldAddSumset A h = (A.powersetCard h).image fun S ↦ ∑ x ∈ S, x :=
  rfl

/-- Membership characterization for `restrictedHFoldAddSumset`. -/
@[simp]
theorem mem_restrictedHFoldAddSumset_iff [DecidableEq G] {A : Finset G} {h : ℕ} {g : G} :
    g ∈ restrictedHFoldAddSumset A h ↔ ∃ S ⊆ A, S.card = h ∧ ∑ x ∈ S, x = g := by
  simp [restrictedHFoldAddSumset, Finset.mem_powersetCard, and_assoc]

/-- The $0$-fold restricted sumset of any subset $A$ is $\{0\}$. -/
@[simp]
theorem restrictedHFoldAddSumset_zero [DecidableEq G] (A : Finset G) :
    restrictedHFoldAddSumset A 0 = {0} := by
  ext g
  simp only [mem_restrictedHFoldAddSumset_iff, Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨S, _, rfl, rfl⟩; simp
  · rintro rfl; exact ⟨∅, Finset.empty_subset A, rfl, Finset.sum_empty⟩

/-- The $1$-fold restricted sumset of $A$ is $A$ itself. -/
@[simp]
theorem restrictedHFoldAddSumset_one [DecidableEq G] (A : Finset G) :
    restrictedHFoldAddSumset A 1 = A := by
  ext g
  simp only [mem_restrictedHFoldAddSumset_iff, Finset.card_eq_one]
  constructor
  · rintro ⟨S, hSA, ⟨a, rfl⟩, rfl⟩
    simpa using hSA
  · intro hg
    exact ⟨{g}, Finset.singleton_subset_iff.mpr hg, ⟨g, rfl⟩, Finset.sum_singleton _ _⟩

/-- Every perfect $s$-basis is an $s$-basis. -/
theorem IsPerfectAddBasis.isAddBasis {A : Finset G} {s : ℕ} (hA : IsPerfectAddBasis A s) :
    IsAddBasis A s := by
  intro g
  rcases hA g with ⟨⟨h, m, hm⟩, hsum, _⟩
  exact ⟨h.1, Nat.le_of_lt_succ h.2, m, hm, hsum⟩

/-- Every perfect restricted $s$-basis is a restricted $s$-basis. -/
theorem IsPerfectRestrictedAddBasis.isRestrictedAddBasis {A : Finset G} {s : ℕ}
    (hA : IsPerfectRestrictedAddBasis A s) : IsRestrictedAddBasis A s := by
  intro g
  rcases hA g with ⟨⟨S, hSA, hScard⟩, hsum, _⟩
  exact ⟨S, hSA, hScard, hsum⟩

/-- If $A$ is a perfect $s$-basis for $s \ge 1$, then $0 \notin A$. -/
theorem IsPerfectAddBasis.zero_notMem {A : Finset G} {s : ℕ} (hs : 0 < s)
    (hA : IsPerfectAddBasis A s) : (0 : G) ∉ A := by
  intro h0
  let p₀ : Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A } :=
    ⟨⟨0, Nat.zero_lt_succ s⟩, ⟨Sym.nil, by simp⟩⟩
  let p₁ : Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A } :=
    ⟨⟨1, Nat.succ_lt_succ hs⟩, ⟨(0 : G) ::ₛ Sym.nil, fun a ha ↦ by
      simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at ha; rwa [ha]⟩⟩
  have hp : p₀ = p₁ :=
    (hA 0).unique (by simp [p₀, Sym.coe_nil]) (by simp [p₁, Sym.coe_cons, Sym.coe_nil])
  have h01 : (0 : ℕ) = 1 := congrArg (fun p ↦ p.1.1) hp
  omega

/-- If $A$ is a perfect restricted $s$-basis for $s \ge 1$, then $0 \notin A$. -/
theorem IsPerfectRestrictedAddBasis.zero_notMem {A : Finset G} {s : ℕ} (hs : 0 < s)
    (hA : IsPerfectRestrictedAddBasis A s) : (0 : G) ∉ A := by
  intro h0
  let S₀ : { S : Finset G // S ⊆ A ∧ S.card ≤ s } := ⟨∅, Finset.empty_subset A, by simp⟩
  let S₁ : { S : Finset G // S ⊆ A ∧ S.card ≤ s } :=
    ⟨{0}, Finset.singleton_subset_iff.mpr h0, by simp; omega⟩
  have hS : S₀ = S₁ := (hA 0).unique (by simp [S₀]) (by simp [S₁])
  have h01 : (∅ : Finset G) = {0} := congrArg Subtype.val hS
  exact Finset.singleton_ne_empty 0 h01.symm

/-- If $A$ is a perfect $s$-basis, then $A$ is a $B_h$ set (`Set.IsAddSidonOfOrder (A : Set G) h 1`)
for every $0 \le h \le s$. -/
theorem IsPerfectAddBasis.isAddSidonOfOrder {A : Finset G} {s : ℕ} (hA : IsPerfectAddBasis A s)
    {h : ℕ} (hh : h ≤ s) : Set.IsAddSidonOfOrder (A : Set G) h 1 := by
  intro g F hF
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  let p₁ : Σ k : Fin (s + 1), { m : Sym G k.1 // ∀ a ∈ m, a ∈ A } :=
    ⟨⟨h, Nat.lt_succ_of_le hh⟩, ⟨m₁, fun a ha ↦ Finset.mem_coe.mp ((hF m₁ hm₁).1 a ha)⟩⟩
  let p₂ : Σ k : Fin (s + 1), { m : Sym G k.1 // ∀ a ∈ m, a ∈ A } :=
    ⟨⟨h, Nat.lt_succ_of_le hh⟩, ⟨m₂, fun a ha ↦ Finset.mem_coe.mp ((hF m₂ hm₂).1 a ha)⟩⟩
  have hp : p₁ = p₂ := (hA g).unique (hF m₁ hm₁).2 (hF m₂ hm₂).2
  have hsub : (⟨m₁, p₁.2.2⟩ : { m : Sym G h // ∀ a ∈ m, a ∈ A }) = ⟨m₂, p₂.2.2⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  exact congrArg Subtype.val hsub

/-- For a perfect $s$-basis $A$, the $h$-fold sumsets $hA$ ($0 \le h \le s$) are pairwise
disjoint. -/
theorem IsPerfectAddBasis.disjoint_hFoldAddSumset [DecidableEq G] {A : Finset G} {s : ℕ}
    (hA : IsPerfectAddBasis A s) {h₁ h₂ : ℕ} (hh₁ : h₁ ≤ s) (hh₂ : h₂ ≤ s) (hne : h₁ ≠ h₂) :
    Disjoint (hFoldAddSumset A h₁) (hFoldAddSumset A h₂) := by
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  rcases mem_hFoldAddSumset_iff.mp hg₁ with ⟨m₁, hm₁, rfl⟩
  rcases mem_hFoldAddSumset_iff.mp hg₂ with ⟨m₂, hm₂, hsum⟩
  let p₁ : Σ k : Fin (s + 1), { m : Sym G k.1 // ∀ a ∈ m, a ∈ A } :=
    ⟨⟨h₁, Nat.lt_succ_of_le hh₁⟩, ⟨m₁, hm₁⟩⟩
  let p₂ : Σ k : Fin (s + 1), { m : Sym G k.1 // ∀ a ∈ m, a ∈ A } :=
    ⟨⟨h₂, Nat.lt_succ_of_le hh₂⟩, ⟨m₂, hm₂⟩⟩
  have hp : p₁ = p₂ :=
    (hA (m₁ : Multiset G).sum).unique (y₁ := p₁) (y₂ := p₂) rfl (by dsimp [p₁, p₂]; exact hsum)
  exact hne (congrArg (fun p ↦ p.1.1) hp)

/-- For a perfect $s$-basis $A$ and $0 \le h \le s$, $|hA| = |(A.\mathrm{sym}\,h)|$. -/
theorem IsPerfectAddBasis.card_hFoldAddSumset [DecidableEq G] {A : Finset G} {s : ℕ}
    (hA : IsPerfectAddBasis A s) {h : ℕ} (hh : h ≤ s) :
    (hFoldAddSumset A h).card = (A.sym h).card := by
  rw [hFoldAddSumset_def, Finset.card_image_of_injOn]
  intro m₁ hm₁ m₂ hm₂ hsum
  have hsid := hA.isAddSidonOfOrder hh
  have hm₁' : (∀ a ∈ m₁, a ∈ (A : Set G)) ∧ (m₁ : Multiset G).sum = (m₁ : Multiset G).sum :=
    ⟨fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hm₁ a ha), rfl⟩
  have hm₂' : (∀ a ∈ m₂, a ∈ (A : Set G)) ∧ (m₂ : Multiset G).sum = (m₁ : Multiset G).sum :=
    ⟨fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hm₂ a ha), hsum.symm⟩
  by_contra hne
  have h2 : ({m₁, m₂} : Finset (Sym G h)).card = 2 := Finset.card_pair hne
  have hle := hsid (m₁ : Multiset G).sum {m₁, m₂} fun m hm ↦
    (Finset.mem_insert.mp hm).elim (· ▸ hm₁') fun hm' ↦ (Finset.mem_singleton.mp hm') ▸ hm₂'
  omega

private noncomputable def symSubtypeEquiv (A : Finset G) (h : ℕ) :
    Sym A h ≃ { m : Sym G h // ∀ a ∈ m, a ∈ A } :=
  Equiv.ofBijective
    (fun s ↦ ⟨s.map Subtype.val, fun a ha ↦ by
      rcases Sym.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.2⟩)
    ⟨fun s₁ s₂ heq ↦ Sym.map_injective Subtype.val_injective h (congrArg Subtype.val heq), by
      rintro ⟨m, hm⟩
      induction h with
      | zero =>
        exact ⟨Sym.nil, Subtype.ext (Sym.eq_nil_of_card_zero m).symm⟩
      | succ h ih =>
        obtain ⟨a, t, rfl⟩ := Sym.exists_eq_cons_of_succ m
        have ha : a ∈ A := hm a (Sym.mem_cons_self a t)
        obtain ⟨s, hs⟩ := ih t fun b hb ↦ hm b (Sym.mem_cons_of_mem hb)
        have hs' : s.map Subtype.val = t := congrArg Subtype.val hs
        refine ⟨⟨a, ha⟩ ::ₛ s, Subtype.ext ?_⟩
        simp [Sym.map_cons, hs']⟩

omit [AddCommMonoid G] in
/-- Stars-and-bars cardinality for `Finset.sym`: $|A.\mathrm{sym}\,h| = \binom{|A| + h - 1}{h}$. -/
theorem card_sym_eq_choose [DecidableEq G] (A : Finset G) (h : ℕ) :
    (A.sym h).card = (A.card + h - 1).choose h := by
  have heqv : A.sym h ≃ Sym A h :=
    ((Equiv.subtypeEquivRight fun m ↦ Finset.mem_sym_iff.symm).symm).trans
      (symSubtypeEquiv A h).symm
  rw [← Fintype.card_coe, Fintype.card_congr heqv, Sym.card_sym_eq_choose, Fintype.card_coe]

/-- **Group order identity for perfect $s$-bases**: if $A$ is a perfect $s$-basis of a finite
additive commutative monoid $G$, then $|G| = \binom{|A| + s}{s}$. -/
theorem IsPerfectAddBasis.card_group_eq [Fintype G] {A : Finset G} {s : ℕ}
    (hA : IsPerfectAddBasis A s) :
    Fintype.card G = (A.card + s).choose s := by
  classical
  let α := Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A }
  let f : α → G := fun p ↦ (p.2.1 : Multiset G).sum
  have hbij : Function.Bijective f :=
    ⟨fun p₁ p₂ h ↦ (hA (f p₁)).unique rfl h.symm, fun g ↦ by
      rcases hA g with ⟨p, hp, _⟩; exact ⟨p, hp⟩⟩
  have hcard : Fintype.card α = Fintype.card G := Fintype.card_of_bijective hbij
  rw [← hcard]
  dsimp only [α]
  rw [Fintype.card_sigma]
  have hsum : (∑ h : Fin (s + 1), Fintype.card { m : Sym G h.1 // ∀ a ∈ m, a ∈ A }) =
      ∑ h ∈ Finset.range (s + 1), (A.card + h - 1).choose h := by
    rw [Fin.sum_univ_eq_sum_range (fun h ↦ Fintype.card { m : Sym G h // ∀ a ∈ m, a ∈ A }) (s + 1)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Fintype.card_congr (symSubtypeEquiv A h), Sym.card_sym_eq_choose, Fintype.card_coe]
  rw [hsum]
  clear hA α f hbij hcard hsum
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : A.card + (s + 1) - 1 = A.card + s := by omega
    rw [h1]
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using (Nat.choose_succ_succ (A.card + s) s).symm

/-- For a perfect restricted $s$-basis $A$, the restricted sumsets $h\hat{\;}A$ ($0 \le h \le s$)
are pairwise disjoint. -/
theorem IsPerfectRestrictedAddBasis.disjoint_restrictedHFoldAddSumset [DecidableEq G]
    {A : Finset G} {s : ℕ} (hA : IsPerfectRestrictedAddBasis A s) {h₁ h₂ : ℕ}
    (hh₁ : h₁ ≤ s) (hh₂ : h₂ ≤ s) (hne : h₁ ≠ h₂) :
    Disjoint (restrictedHFoldAddSumset A h₁) (restrictedHFoldAddSumset A h₂) := by
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  rcases mem_restrictedHFoldAddSumset_iff.mp hg₁ with ⟨S₁, hS₁A, hS₁c, rfl⟩
  rcases mem_restrictedHFoldAddSumset_iff.mp hg₂ with ⟨S₂, hS₂A, hS₂c, hsum⟩
  let p₁ : { S : Finset G // S ⊆ A ∧ S.card ≤ s } := ⟨S₁, hS₁A, hS₁c ▸ hh₁⟩
  let p₂ : { S : Finset G // S ⊆ A ∧ S.card ≤ s } := ⟨S₂, hS₂A, hS₂c ▸ hh₂⟩
  have hp : p₁ = p₂ :=
    (hA (∑ x ∈ S₁, x)).unique (y₁ := p₁) (y₂ := p₂) rfl (by dsimp [p₁, p₂]; exact hsum)
  exact hne (hS₁c.symm.trans ((congrArg (fun p : { S : Finset G // S ⊆ A ∧ S.card ≤ s } ↦
    p.1.card) hp).trans hS₂c))

/-- For a perfect restricted $s$-basis $A$ and $0 \le h \le s$, $|h\hat{\;}A| = \binom{|A|}{h}$. -/
theorem IsPerfectRestrictedAddBasis.card_restrictedHFoldAddSumset [DecidableEq G]
    {A : Finset G} {s : ℕ} (hA : IsPerfectRestrictedAddBasis A s) {h : ℕ} (hh : h ≤ s) :
    (restrictedHFoldAddSumset A h).card = A.card.choose h := by
  rw [restrictedHFoldAddSumset_def, Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro S₁ hS₁ S₂ hS₂ hsum
  have hS₁' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)
  have hS₂' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)
  let p₁ : { S : Finset G // S ⊆ A ∧ S.card ≤ s } := ⟨S₁, hS₁'.1, hS₁'.2 ▸ hh⟩
  let p₂ : { S : Finset G // S ⊆ A ∧ S.card ≤ s } := ⟨S₂, hS₂'.1, hS₂'.2 ▸ hh⟩
  exact congrArg Subtype.val
    ((hA (∑ x ∈ S₁, x)).unique (y₁ := p₁) (y₂ := p₂) rfl (by dsimp [p₁, p₂]; exact hsum.symm))

omit [AddCommMonoid G] in
private lemma card_filter_powerset_le (A : Finset G) (s : ℕ) :
    (A.powerset.filter fun S ↦ S.card ≤ s).card = ∑ h ∈ Finset.range (s + 1), A.card.choose h := by
  classical
  let P : Finset (Finset G) := A.powerset.filter fun S ↦ S.card ≤ s
  have hP_eq : P = (Finset.range (s + 1)).biUnion fun h ↦ A.powersetCard h := by
    ext S
    simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hSA, hSc⟩; exact ⟨S.card, hSc, hSA, rfl⟩
    · rintro ⟨h, hh, hSA, rfl⟩; exact ⟨hSA, hh⟩
  change P.card = _
  rw [hP_eq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun h _ ↦ Finset.card_powersetCard h A
  · intro h₁ _ h₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)

/-- **Group order identity for perfect restricted $s$-bases**: if $A$ is a perfect restricted
$s$-basis of a finite additive commutative monoid $G$, then
$|G| = \sum_{h=0}^s \binom{|A|}{h}$. -/
theorem IsPerfectRestrictedAddBasis.card_group_eq [Fintype G] {A : Finset G} {s : ℕ}
    (hA : IsPerfectRestrictedAddBasis A s) :
    Fintype.card G = ∑ h ∈ Finset.range (s + 1), A.card.choose h := by
  classical
  let α := { S : Finset G // S ⊆ A ∧ S.card ≤ s }
  let f : α → G := fun S ↦ ∑ x ∈ S.1, x
  have hbij : Function.Bijective f :=
    ⟨fun S₁ S₂ h ↦ (hA (f S₁)).unique rfl h.symm, fun g ↦ by
      rcases hA g with ⟨S, hS, _⟩; exact ⟨S, hS⟩⟩
  have hcard : Fintype.card α = Fintype.card G := Fintype.card_of_bijective hbij
  let P : Finset (Finset G) := A.powerset.filter fun S ↦ S.card ≤ s
  have heqv : α ≃ P :=
    Equiv.subtypeEquivRight fun S ↦ by simp [P, Finset.mem_powerset]
  rw [← hcard, Fintype.card_congr heqv, Fintype.card_coe]
  exact card_filter_powerset_le A s

/-- **Pigeonhole criterion for perfect restricted $s$-bases**: if $A$ is a restricted $s$-basis
of a finite additive commutative monoid $G$ and $|G| = \sum_{h=0}^s \binom{|A|}{h}$, then $A$ is a
perfect restricted $s$-basis of $G$. -/
theorem IsPerfectRestrictedAddBasis.of_card_group_eq [Fintype G] {A : Finset G} {s : ℕ}
    (hA : IsRestrictedAddBasis A s)
    (hcard : Fintype.card G = ∑ h ∈ Finset.range (s + 1), A.card.choose h) :
    IsPerfectRestrictedAddBasis A s := by
  classical
  let α := { S : Finset G // S ⊆ A ∧ S.card ≤ s }
  let f : α → G := fun S ↦ ∑ x ∈ S.1, x
  have hsurj : Function.Surjective f := fun g ↦ by
    rcases hA g with ⟨S, hSA, hSc, hsum⟩
    exact ⟨⟨S, hSA, hSc⟩, hsum⟩
  let P : Finset (Finset G) := A.powerset.filter fun S ↦ S.card ≤ s
  have heqv : α ≃ P :=
    Equiv.subtypeEquivRight fun S ↦ by simp [P, Finset.mem_powerset]
  have hα_card : Fintype.card α = Fintype.card G := by
    rw [Fintype.card_congr heqv, Fintype.card_coe, card_filter_powerset_le A s, ← hcard]
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hα_card⟩).1
  intro g
  rcases hsurj g with ⟨S, rfl⟩
  exact ⟨S, rfl, fun S' hS' ↦ hinj hS'⟩

/-- Logical equivalence characterizing `IsPerfectRestrictedAddBasis A s` via finite-set cardinality
of the restricted subset-sum image, providing decidability when `G` is finite with decidable
equality. -/
theorem isPerfectRestrictedAddBasis_iff_card_image [Fintype G] [DecidableEq G]
    (A : Finset G) (s : ℕ) :
    IsPerfectRestrictedAddBasis A s ↔
      Fintype.card G = ∑ h ∈ Finset.range (s + 1), A.card.choose h ∧
        ((A.powerset.filter fun S ↦ S.card ≤ s).image fun S ↦ ∑ x ∈ S, x).card =
          Fintype.card G := by
  let P : Finset (Finset G) := A.powerset.filter fun S ↦ S.card ≤ s
  constructor
  · intro hA
    refine ⟨hA.card_group_eq, ?_⟩
    have himg : P.image (fun S ↦ ∑ x ∈ S, x) = Finset.univ := by
      ext g
      simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ,
        iff_true]
      rcases hA.isRestrictedAddBasis g with ⟨S, hSA, hSc, hsum⟩
      exact ⟨S, ⟨hSA, hSc⟩, hsum⟩
    rw [himg, Finset.card_univ]
  · rintro ⟨hcard, himg_card⟩
    refine IsPerfectRestrictedAddBasis.of_card_group_eq (fun g ↦ ?_) hcard
    have himg : P.image (fun S ↦ ∑ x ∈ S, x) = Finset.univ :=
      Finset.eq_univ_of_card _ himg_card
    have hg : g ∈ P.image (fun S ↦ ∑ x ∈ S, x) := himg ▸ Finset.mem_univ g
    rcases Finset.mem_image.mp hg with ⟨S, hS, hsum⟩
    simp only [P, Finset.mem_filter, Finset.mem_powerset] at hS
    exact ⟨S, hS.1, hS.2, hsum⟩

/-- Decidability of `IsPerfectRestrictedAddBasis A s` in a finite additive commutative monoid. -/
instance instDecidableIsPerfectRestrictedAddBasis [Fintype G] [DecidableEq G]
    (A : Finset G) (s : ℕ) : Decidable (IsPerfectRestrictedAddBasis A s) :=
  decidable_of_iff _ (isPerfectRestrictedAddBasis_iff_card_image A s).symm

/-- Transport of `IsPerfectRestrictedAddBasis` along an additive equivalence. -/
theorem IsPerfectRestrictedAddBasis.addEquiv_congr {H : Type*} [AddCommMonoid H]
    (e : G ≃+ H) {A : Finset G} {s : ℕ} (hA : IsPerfectRestrictedAddBasis A s) :
    IsPerfectRestrictedAddBasis (A.map e.toEquiv.toEmbedding) s := by
  intro y
  rcases hA (e.symm y) with ⟨⟨S, hSA, hSc⟩, hsum, huniq⟩
  refine ⟨⟨S.map e.toEquiv.toEmbedding, Finset.map_subset_map.mpr hSA,
    by simpa using hSc⟩, ?_, ?_⟩
  · dsimp only
    rw [Finset.sum_map]
    have hmap : (∑ x ∈ S, e.toEquiv.toEmbedding x) = e (∑ x ∈ S, x) :=
      (map_sum e (fun x ↦ x) S).symm
    rw [hmap, hsum, e.apply_symm_apply]
  · rintro ⟨T, hTA, hTc⟩ hTsum
    let T' : Finset G := T.map e.symm.toEquiv.toEmbedding
    have hT'A : T' ⊆ A := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases Finset.mem_map.mp (hTA hz) with ⟨a, ha, hae⟩
      have hza : e.symm z = a := e.symm_apply_eq.mpr hae.symm
      change e.symm z ∈ A
      rwa [hza]
    have hT'c : T'.card ≤ s := by simpa [T'] using hTc
    have hT'sum : ∑ x ∈ T', x = e.symm y := by
      dsimp only [T']
      rw [Finset.sum_map]
      have hmap : (∑ x ∈ T, e.symm.toEquiv.toEmbedding x) = e.symm (∑ x ∈ T, x) :=
        (map_sum e.symm (fun x ↦ x) T).symm
      rw [hmap, hTsum]
    have hEq : (⟨T', hT'A, hT'c⟩ : { S : Finset G // S ⊆ A ∧ S.card ≤ s }) = ⟨S, hSA, hSc⟩ :=
      huniq ⟨T', hT'A, hT'c⟩ hT'sum
    have hT'eq : T.map e.symm.toEquiv.toEmbedding = S := congrArg Subtype.val hEq
    ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [← hT'eq, Finset.mem_map]
      exact ⟨z, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hT'eq, Finset.mem_map] at hx
      rcases hx with ⟨w, hw, hwe⟩
      have hwe' : w = e x := e.symm_apply_eq.mp hwe
      change e x ∈ T
      rwa [← hwe']

/-- Existence of a perfect restricted $s$-basis is invariant under additive group isomorphism. -/
theorem exists_isPerfectRestrictedAddBasis_congr {H : Type*} [AddCommMonoid H]
    (e : G ≃+ H) (s : ℕ) :
    (∃ A : Finset G, IsPerfectRestrictedAddBasis A s) ↔
      (∃ B : Finset H, IsPerfectRestrictedAddBasis B s) :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨A.map e.toEquiv.toEmbedding, hA.addEquiv_congr e⟩,
   fun ⟨B, hB⟩ ↦ ⟨B.map e.symm.toEquiv.toEmbedding, hB.addEquiv_congr e.symm⟩⟩

end BasicAPI

end Papers.arxiv_2211_13675
