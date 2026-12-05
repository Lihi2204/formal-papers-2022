module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, Nikita Slezkin, "CNF Encodings of Parity", arXiv:2203.01082,
   https://arxiv.org/abs/2203.01082. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01082.Defs
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Clean Clause-Set Machinery for CNF Encodings

Helper infrastructure for Section 3.3 (`parity_cnf_encodings.tex:632-741`) of `arXiv:2203.01082`:
non-tautological clause sets (`IsClean`), clause-set encodings (`EncodesCS`), literal occurrence
counts (`litCount`), parity coordinate prescription (`exists_shifted_parity_agree_on`), variable
assignment (`assignDet`, `assignAux`), forced-variable elimination (`forced_aux_eliminates_clause`,
`substAuxLit`), Davis--Putnam resolution elimination (`elim_zero_aux`, `elim_one_aux`), and
criticality for parity encodings (`exists_critical_det`).
-/

public section

namespace Papers.arxiv_2203_01082

open Finset Cslib Cslib.Logic.PL

/-! ### Clean clause sets and encoding semantics -/

/-- A clause (set of literals) is non-tautological if it does not contain complementary literals. -/
def IsNonTaut {V : Type*} (C : Finset (Literal V)) : Prop :=
  ∀ l ∈ C, l.negate ∉ C

/-- Non-tautologicality of a finite clause is decidable. -/
instance instDecidableIsNonTaut {V : Type*} [DecidableEq V] (C : Finset (Literal V)) :
    Decidable (IsNonTaut C) :=
  decidable_of_iff (∀ l ∈ C, l.negate ∉ C) (by rfl)

/-- A clause set is clean if every clause in it is non-tautological. -/
def IsClean {V : Type*} (F : ClauseSet V) : Prop :=
  ∀ C ∈ F, IsNonTaut C

/-- In a clean clause set, no clause contains complementary literals. -/
theorem IsClean.notMem_negate {V : Type*} {F : ClauseSet V} (hF : IsClean F)
    {C : Finset (Literal V)} (hC : C ∈ F) {l : Literal V} (hl : l ∈ C) : l.negate ∉ C :=
  hF C hC l hl

/-- Remove all tautological clauses from a clause set. -/
def cleanCS {V : Type*} [DecidableEq V] (F : ClauseSet V) : ClauseSet V :=
  F.filter IsNonTaut

/-- `cleanCS F` is clean. -/
theorem isClean_cleanCS {V : Type*} [DecidableEq V] (F : ClauseSet V) :
    IsClean (cleanCS F) :=
  fun _ hC => (mem_filter.1 hC).2

/-- Dropping tautological clauses does not increase clause count. -/
theorem card_cleanCS_le {V : Type*} [DecidableEq V] (F : ClauseSet V) :
    (cleanCS F).card ≤ F.card :=
  card_filter_le _ _

/-- Dropping tautological clauses preserves satisfaction. -/
theorem sat_cleanCS_iff {V : Type*} [DecidableEq V] (F : ClauseSet V) (σ : V → Bool) :
    (cleanCS F).Sat σ ↔ F.Sat σ := by
  constructor
  · intro h C hC
    by_cases hnt : IsNonTaut C
    · exact h C (mem_filter.2 ⟨hC, hnt⟩)
    · unfold IsNonTaut at hnt
      push Not at hnt
      obtain ⟨⟨v, b⟩, hl, hneg⟩ := hnt
      by_cases hv : σ v = b
      · exact ⟨(v, b), hl, hv⟩
      · refine ⟨(v, !b), hneg, ?_⟩
        cases hσ : σ v <;> cases b <;> simp_all
  · intro h C hC
    exact h C (mem_filter.1 hC).1

/-- Clause-set version of `Encodes`. -/
def EncodesCS {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s)) (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, F.Sat (Sum.elim x y)

/-- Semantic characterization of `EncodesCS`. -/
theorem encodesCS_iff {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)} {f : BooleanFunction n} :
    EncodesCS F f ↔
      ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, F.Sat (Sum.elim x y) := by
  rfl

/-- Converting a CNF encoding to its cleaned clause set preserves encoding semantics. -/
theorem encodesCS_clean_toClauseSet {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    {f : BooleanFunction n} (h : Encodes φ f) :
    EncodesCS (cleanCS φ.toClauseSet) f := by
  rw [encodesCS_iff]
  intro x
  rw [encodes_iff.1 h x]
  refine exists_congr fun y => ?_
  rw [sat_cleanCS_iff, CNF.sat_toClauseSet_iff]

/-- The cleaned clause set of `φ` has at most `φ.length` clauses. -/
theorem card_clean_toClauseSet_le {V : Type*} [DecidableEq V] (φ : CNF V) :
    (cleanCS φ.toClauseSet).card ≤ φ.length := by
  calc (cleanCS φ.toClauseSet).card
      ≤ φ.toClauseSet.card := card_cleanCS_le _
    _ ≤ (φ.map List.toFinset).length := List.toFinset_card_le _
    _ = φ.length := List.length_map _

/-- Number of clauses in `F` containing the literal `l`. -/
def litCount {V : Type*} [DecidableEq V] (F : ClauseSet V) (l : Literal V) : ℕ :=
  (F.filter fun C => l ∈ C).card

/-- `litCount F l` equals `#(F.filter (l ∈ ·))`. -/
theorem litCount_eq_card_filter {V : Type*} [DecidableEq V] (F : ClauseSet V) (l : Literal V) :
    litCount F l = (F.filter fun C => l ∈ C).card := by rfl

/-- `0 < litCount F l` iff `l` occurs in some clause of `F`. -/
theorem litCount_pos_iff {V : Type*} [DecidableEq V] {F : ClauseSet V} {l : Literal V} :
    0 < litCount F l ↔ ∃ C ∈ F, l ∈ C := by
  simp [litCount, card_pos, Finset.Nonempty]

/-! ### Parity coordinate prescription -/

/-- Given any proper subset `S` of `Fin n`, any prescribed values `v` on `S`, and any target bit
`t`, there exists `x : BitString n` agreeing with `v` on `S` with `parity n x = t`. -/
theorem exists_parity_agree_on {n : ℕ} (S : Finset (Fin n)) (hS : #S < n)
    (v : Fin n → Bool) (t : Bool) :
    ∃ x : BitString n, (∀ i ∈ S, x i = v i) ∧ parity n x = t := by
  have hne : (univ \ S).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := hne
  have hkS : k ∉ S := (mem_sdiff.1 hk).2
  by_cases h : parity n v = t
  · exact ⟨v, fun _ _ => rfl, h⟩
  · refine ⟨Function.update v k (!v k), fun i hi =>
      Function.update_of_ne (fun he => hkS (by rwa [← he])) _ v, ?_⟩
    rw [parity_update_not]
    cases hp : parity n v <;> cases t <;> simp_all

/-- Prescribing strictly fewer than `n` coordinates of `x : BitString n` with
`b ^^ parity n x = true`. -/
theorem exists_shifted_parity_agree_on {n : ℕ} (b : Bool) (S : Finset (Fin n))
    (hS : #S < n) (v : Fin n → Bool) :
    ∃ x : BitString n, (∀ i ∈ S, x i = v i) ∧ (b ^^ parity n x) = true := by
  obtain ⟨x, hx, hpar⟩ := exists_parity_agree_on S hS v (!b)
  exact ⟨x, hx, by rw [hpar]; cases b <;> rfl⟩

/-! ### Relabeling and index-shrinking equivalences -/

/-- Relabel all variables in a clause set along an equivalence `e : V ≃ W`. -/
def relabelCS {V W : Type*} [DecidableEq W]
    (e : V ≃ W) (F : ClauseSet V) : ClauseSet W :=
  F.image fun C => C.image fun l => (e l.1, l.2)

/-- Relabeling along an equivalence preserves clause count. -/
theorem relabelCS_card {V W : Type*} [DecidableEq W]
    (e : V ≃ W) (F : ClauseSet V) : (relabelCS e F).card = F.card := by
  refine card_image_of_injective F fun C₁ C₂ h => ?_
  ext ⟨v, b⟩
  have hiff : (e v, b) ∈ C₁.image (fun l => (e l.1, l.2)) ↔
      (e v, b) ∈ C₂.image (fun l => (e l.1, l.2)) := by rw [h]
  simp only [mem_image, Prod.mk.injEq, e.injective.eq_iff] at hiff
  simpa using hiff

/-- Every clause in `relabelCS e F` is the image of some clause in `F`. -/
theorem exists_mem_of_mem_relabelCS {V W : Type*} [DecidableEq W]
    {e : V ≃ W} {F : ClauseSet V} {C' : Finset (Literal W)} (hC' : C' ∈ relabelCS e F) :
    ∃ C ∈ F, C' = C.image fun l => (e l.1, l.2) := by
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
  exact ⟨C, hC, rfl⟩

/-- Relabeling preserves cleanliness. -/
theorem isClean_relabelCS {V W : Type*} [DecidableEq W]
    (e : V ≃ W) {F : ClauseSet V} (hF : IsClean F) : IsClean (relabelCS e F) := by
  intro C' hC' l' hl' hneg'
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
  obtain ⟨⟨v₁, b₁⟩, hl₁, rfl⟩ := mem_image.1 hl'
  obtain ⟨⟨v₂, b₂⟩, hl₂, hneg_eq⟩ := mem_image.1 hneg'
  have hv : v₂ = v₁ := e.injective (Prod.mk.inj hneg_eq).1
  have hb : b₂ = !b₁ := (Prod.mk.inj hneg_eq).2
  rw [hv, hb] at hl₂
  exact hF C hC (v₁, b₁) hl₁ hl₂

/-- Satisfaction of a relabeled clause set. -/
theorem sat_relabelCS_iff {V W : Type*} [DecidableEq W]
    (e : V ≃ W) (F : ClauseSet V) (σ : W → Bool) :
    (relabelCS e F).Sat σ ↔ F.Sat (σ ∘ e) := by
  simp only [ClauseSet.Sat, relabelCS, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h C hC
    obtain ⟨_, ⟨l, hl, rfl⟩, hsat⟩ := h C hC
    exact ⟨l, hl, hsat⟩
  · intro h C hC
    obtain ⟨l, hl, hsat⟩ := h C hC
    exact ⟨(e l.1, l.2), ⟨l, hl, rfl⟩, hsat⟩

/-- Canonical equivalence `{a : Fin n // a ≠ i} ≃ Fin (n - 1)`. -/
noncomputable def dropFinEquiv {n : ℕ} (i : Fin n) : {a : Fin n // a ≠ i} ≃ Fin (n - 1) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])

/-- Canonical equivalence `{u : Fin n ⊕ Fin s // u ≠ Sum.inl i} ≃ Fin (n - 1) ⊕ Fin s`. -/
noncomputable def dropDetSumEquiv {n s : ℕ} (i : Fin n) :
    {u : Fin n ⊕ Fin s // u ≠ Sum.inl i} ≃ Fin (n - 1) ⊕ Fin s where
  toFun u :=
    match u.1, u.2 with
    | Sum.inl a, h => Sum.inl (dropFinEquiv i ⟨a, fun ha => h (congrArg Sum.inl ha)⟩)
    | Sum.inr k, _ => Sum.inr k
  invFun w :=
    match w with
    | Sum.inl k => ⟨Sum.inl ((dropFinEquiv i).symm k).1,
        fun h => ((dropFinEquiv i).symm k).2 (Sum.inl.inj h)⟩
    | Sum.inr k => ⟨Sum.inr k, by simp⟩
  left_inv := fun ⟨u, hu⟩ => by cases u <;> simp
  right_inv := fun w => by cases w <;> simp

/-- Canonical equivalence `{u : Fin n ⊕ Fin s // u ≠ Sum.inr j} ≃ Fin n ⊕ Fin (s - 1)`. -/
noncomputable def dropAuxSumEquiv {n s : ℕ} (j : Fin s) :
    {u : Fin n ⊕ Fin s // u ≠ Sum.inr j} ≃ Fin n ⊕ Fin (s - 1) where
  toFun u :=
    match u.1, u.2 with
    | Sum.inl a, _ => Sum.inl a
    | Sum.inr k, h => Sum.inr (dropFinEquiv j ⟨k, fun hk => h (congrArg Sum.inr hk)⟩)
  invFun w :=
    match w with
    | Sum.inl a => ⟨Sum.inl a, by simp⟩
    | Sum.inr k => ⟨Sum.inr ((dropFinEquiv j).symm k).1,
        fun h => ((dropFinEquiv j).symm k).2 (Sum.inr.inj h)⟩
  left_inv := fun ⟨u, hu⟩ => by cases u <;> simp
  right_inv := fun w => by cases w <;> simp

/-- Action of `dropDetSumEquiv` on deterministic variables. -/
theorem dropDetSumEquiv_inl {n s : ℕ} (i a : Fin n) (ha : a ≠ i) :
    dropDetSumEquiv (s := s) i ⟨Sum.inl a, fun h => ha (Sum.inl.inj h)⟩ =
      Sum.inl (dropFinEquiv i ⟨a, ha⟩) := by rfl

/-- Action of `dropDetSumEquiv` on auxiliary variables. -/
theorem dropDetSumEquiv_inr {n s : ℕ} (i : Fin n) (k : Fin s) :
    dropDetSumEquiv i ⟨Sum.inr k, by simp⟩ = Sum.inr k := by rfl

/-- Action of `dropAuxSumEquiv` on deterministic variables. -/
theorem dropAuxSumEquiv_inl {n s : ℕ} (j : Fin s) (a : Fin n) :
    dropAuxSumEquiv j ⟨Sum.inl a, by simp⟩ = Sum.inl a := by rfl

/-- Action of `dropAuxSumEquiv` on auxiliary variables. -/
theorem dropAuxSumEquiv_inr {n s : ℕ} (j k : Fin s) (hk : k ≠ j) :
    dropAuxSumEquiv (n := n) j ⟨Sum.inr k, fun h => hk (Sum.inr.inj h)⟩ =
      Sum.inr (dropFinEquiv j ⟨k, hk⟩) := by rfl

/-! ### Variable assignment on clean clause sets -/

/-- Drop all literals on variable `v` from clause `C`, shrinking to `{u : V // u ≠ v}`. -/
def dropVarClause {V : Type*} [DecidableEq V] (v : V) (C : Finset (Literal V)) :
    Finset (Literal {u : V // u ≠ v}) :=
  (C.filter fun l => l.1 ≠ v).attach.image fun ⟨l, hl⟩ =>
    (⟨l.1, (mem_filter.1 hl).2⟩, l.2)

/-- Membership in `dropVarClause v C`. -/
theorem mem_dropVarClause {V : Type*} [DecidableEq V] {v : V}
    {C : Finset (Literal V)} {l : Literal {u : V // u ≠ v}} :
    l ∈ dropVarClause v C ↔ (l.1.1, l.2) ∈ C := by
  obtain ⟨⟨u, hu⟩, b⟩ := l
  simp only [dropVarClause, mem_image, mem_attach, true_and, Subtype.exists, mem_filter]
  constructor
  · rintro ⟨⟨u', b'⟩, ⟨hmem, hne⟩, heq⟩
    have h1 := Prod.mk.inj heq
    have hu' : u' = u := congrArg Subtype.val h1.1
    have hb' : b' = b := h1.2
    subst hu'; subst hb'
    exact hmem
  · intro hmem
    exact ⟨(u, b), ⟨hmem, hu⟩, rfl⟩

/-- `dropVarClause` preserves non-tautologicality. -/
theorem isNonTaut_dropVarClause {V : Type*} [DecidableEq V] {v : V}
    {C : Finset (Literal V)} (hC : IsNonTaut C) : IsNonTaut (dropVarClause v C) := by
  intro l hl hneg
  rw [mem_dropVarClause] at hl hneg
  exact hC (l.1.1, l.2) hl hneg

/-- Assign variable `v : V` to `bval : Bool` in `F`: drop clauses containing `(v, bval)` and strip
literals on `v` from surviving clauses. -/
def assignVar {V : Type*} [DecidableEq V] (F : ClauseSet V) (v : V) (bval : Bool) :
    ClauseSet {u : V // u ≠ v} :=
  (F.filter fun C => (v, bval) ∉ C).image (dropVarClause v)

/-- `assignVar` preserves cleanliness. -/
theorem isClean_assignVar {V : Type*} [DecidableEq V] {F : ClauseSet V}
    (hF : IsClean F) (v : V) (bval : Bool) : IsClean (assignVar F v bval) := by
  intro C' hC'
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
  exact isNonTaut_dropVarClause (hF C (mem_filter.1 hC).1)

/-- Assigning `v ↦ bval` removes at least `litCount F (v, bval)` clauses. -/
theorem card_assignVar_add_litCount_le {V : Type*} [DecidableEq V]
    (F : ClauseSet V) (v : V) (bval : Bool) :
    (assignVar F v bval).card + litCount F (v, bval) ≤ F.card := by
  have h1 : (assignVar F v bval).card ≤ (F.filter fun C => (v, bval) ∉ C).card := card_image_le
  have h2 := card_filter_add_card_filter_not (s := F) (fun C => (v, bval) ∈ C)
  rw [litCount]
  omega

/-- Satisfaction of `assignVar F v bval`. -/
theorem sat_assignVar_iff {V : Type*} [DecidableEq V] (F : ClauseSet V) (v : V)
    (bval : Bool) (σ : {u : V // u ≠ v} → Bool) :
    (assignVar F v bval).Sat σ ↔ F.Sat (fun u => if h : u = v then bval else σ ⟨u, h⟩) := by
  let τ : V → Bool := fun u => if h : u = v then bval else σ ⟨u, h⟩
  constructor
  · intro hsat C hC
    by_cases hmem : (v, bval) ∈ C
    · exact ⟨(v, bval), hmem, by simp⟩
    · obtain ⟨l, hl, hlv⟩ := hsat (dropVarClause v C)
        (mem_image.2 ⟨C, mem_filter.2 ⟨hC, hmem⟩, rfl⟩)
      refine ⟨(l.1.1, l.2), mem_dropVarClause.1 hl, ?_⟩
      simpa [τ, l.1.2] using hlv
  · intro hsat C' hC'
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    obtain ⟨hCF, hnotmem⟩ := mem_filter.1 hC
    obtain ⟨⟨u, b⟩, hl, hlb⟩ := hsat C hCF
    by_cases huv : u = v
    · subst huv
      have hbv : b = bval := by simpa using hlb.symm
      subst hbv
      exact absurd hl hnotmem
    · refine ⟨(⟨u, huv⟩, b), mem_dropVarClause.2 hl, ?_⟩
      simpa [τ, huv] using hlb

/-- Restrict a clause `C` on `Fin n ⊕ Fin s` by dropping deterministic variable `i`. -/
noncomputable def restrictDetClause {n s : ℕ} (i : Fin n) (C : Finset (Literal (Fin n ⊕ Fin s))) :
    Finset (Literal (Fin (n - 1) ⊕ Fin s)) :=
  (dropVarClause (Sum.inl i) C).image fun l => (dropDetSumEquiv i l.1, l.2)

/-- Restrict a clause set on `Fin n ⊕ Fin s` by assigning deterministic variable `i ↦ bval`. -/
noncomputable def assignDet {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (i : Fin n) (bval : Bool) : ClauseSet (Fin (n - 1) ⊕ Fin s) :=
  relabelCS (dropDetSumEquiv i) (assignVar F (Sum.inl i) bval)

/-- `assignDet` preserves cleanliness. -/
theorem isClean_assignDet {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    (hF : IsClean F) (i : Fin n) (bval : Bool) : IsClean (assignDet F i bval) :=
  isClean_relabelCS _ (isClean_assignVar hF (Sum.inl i) bval)

/-- Assigning `i ↦ bval` drops at least `litCount F (Sum.inl i, bval)` clauses. -/
theorem card_assignDet_add_litCount_le {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (i : Fin n) (bval : Bool) :
    (assignDet F i bval).card + litCount F (Sum.inl i, bval) ≤ F.card := by
  rw [assignDet, relabelCS_card]
  exact card_assignVar_add_litCount_le F (Sum.inl i) bval

/-- A clause `C ∈ F` not containing `(Sum.inl i, bval)` survives as `restrictDetClause i C` in
`assignDet F i bval`. -/
theorem mem_assignDet_of_notMem {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    {i : Fin n} {bval : Bool} {C : Finset (Literal (Fin n ⊕ Fin s))}
    (hCF : C ∈ F) (hnot : (Sum.inl i, bval) ∉ C) :
    restrictDetClause i C ∈ assignDet F i bval :=
  mem_image.2 ⟨dropVarClause (Sum.inl i) C,
    mem_image.2 ⟨C, mem_filter.2 ⟨hCF, hnot⟩, rfl⟩, rfl⟩

/-- Every clause of `assignDet F i bval` has the form `restrictDetClause i C` for some `C ∈ F`
not containing `(Sum.inl i, bval)`. -/
theorem exists_mem_of_mem_assignDet {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    {i : Fin n} {bval : Bool} {C' : Finset (Literal (Fin (n - 1) ⊕ Fin s))}
    (hC' : C' ∈ assignDet F i bval) :
    ∃ C ∈ F, (Sum.inl i, bval) ∉ C ∧ restrictDetClause i C = C' := by
  obtain ⟨D, hD, rfl⟩ := mem_image.1 hC'
  obtain ⟨C, hC, rfl⟩ := mem_image.1 hD
  obtain ⟨hCF, hnot⟩ := mem_filter.1 hC
  exact ⟨C, hCF, hnot, rfl⟩

/-- Auxiliary literals survive unchanged in `restrictDetClause i C`. -/
theorem mem_restrictDetClause_inr {n s : ℕ} {i : Fin n}
    {C : Finset (Literal (Fin n ⊕ Fin s))} {k : Fin s} {pol : Bool}
    (h : (Sum.inr k, pol) ∈ C) : (Sum.inr k, pol) ∈ restrictDetClause i C :=
  mem_image.2 ⟨(⟨Sum.inr k, by simp⟩, pol), mem_dropVarClause.2 h, rfl⟩

/-- Other deterministic literals map through `dropFinEquiv i` in `restrictDetClause i C`. -/
theorem mem_restrictDetClause_inl {n s : ℕ} {i a : Fin n} (ha : a ≠ i)
    {C : Finset (Literal (Fin n ⊕ Fin s))} {pol : Bool}
    (h : (Sum.inl a, pol) ∈ C) :
    (Sum.inl (dropFinEquiv i ⟨a, ha⟩), pol) ∈ restrictDetClause i C :=
  mem_image.2 ⟨(⟨Sum.inl a, fun h' => ha (Sum.inl.inj h')⟩, pol), mem_dropVarClause.2 h, rfl⟩

/-- Satisfaction of `assignDet F i bval` lifts back to `F` with `x i = bval`. -/
theorem sat_assignDet_iff {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (i : Fin n) (bval : Bool) (x' : BitString (n - 1)) (y : BitString s) :
    (assignDet F i bval).Sat (Sum.elim x' y) ↔
      F.Sat (Sum.elim (fun a => if h : a = i then bval else x' (dropFinEquiv i ⟨a, h⟩)) y) := by
  rw [assignDet, sat_relabelCS_iff, sat_assignVar_iff]
  have hfun : (fun u : Fin n ⊕ Fin s =>
      if h : u = Sum.inl i then bval else (Sum.elim x' y ∘ dropDetSumEquiv i) ⟨u, h⟩) =
      Sum.elim (fun a => if h : a = i then bval else x' (dropFinEquiv i ⟨a, h⟩)) y := by
    funext u
    cases u with
    | inl a =>
      by_cases ha : a = i
      · subst ha; simp
      · have hne : (Sum.inl a : Fin n ⊕ Fin s) ≠ Sum.inl i := fun h => ha (Sum.inl.inj h)
        simp [ha, hne, dropDetSumEquiv]
    | inr k => simp [dropDetSumEquiv]
  rw [hfun]

/-- Assigning `i ↦ bval` in an encoding of `b ^^ parity n` yields an encoding of
`(b ^^ bval) ^^ parity (n - 1)`. -/
theorem encodesCS_assignDet {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    {b : Bool} (hEnc : EncodesCS F (fun x => b ^^ parity n x)) (i : Fin n) (bval : Bool) :
    EncodesCS (assignDet F i bval) (fun x' => (b ^^ bval) ^^ parity (n - 1) x') := by
  rw [encodesCS_iff]
  intro x'
  let x : BitString n := fun a => if h : a = i then bval else x' (dropFinEquiv i ⟨a, h⟩)
  have hpar : parity n x = (bval ^^ parity (n - 1) x') := by
    change parityOn univ x = (bval ^^ parityOn univ x')
    rw [parityOn_eq_xor_erase (mem_univ i), show x i = bval by simp [x]]
    congr 1
    rw [parityOn_eq_sum, parityOn_eq_sum]
    have hsum1 : ∑ a ∈ univ.erase i, x a = ∑ a : {a : Fin n // a ≠ i}, x a.1 := by
      have hfilt : (univ.erase i : Finset (Fin n)) = univ.filter (fun a : Fin n => a ≠ i) := by
        ext a; simp
      rw [hfilt, ← Finset.sum_subtype (univ.filter fun a : Fin n => a ≠ i) (by simp) x]
    rw [hsum1]
    refine Fintype.sum_equiv (dropFinEquiv i) _ _ fun ⟨a, ha⟩ => ?_
    simp [x, ha]
  have hxor : ((b ^^ bval) ^^ parity (n - 1) x') = (b ^^ parity n x) := by
    rw [hpar]
    cases b <;> cases bval <;> cases parity (n - 1) x' <;> rfl
  rw [hxor, encodesCS_iff.1 hEnc x]
  refine exists_congr fun y => ?_
  exact (sat_assignDet_iff F i bval x' y).symm

/-- Assign one auxiliary variable `j : Fin s` to `bval : Bool`, shrinking `Fin s` to
`Fin (s - 1)`. -/
noncomputable def assignAux {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (j : Fin s) (bval : Bool) : ClauseSet (Fin n ⊕ Fin (s - 1)) :=
  relabelCS (dropAuxSumEquiv j) (assignVar F (Sum.inr j) bval)

/-- `assignAux` preserves cleanliness. -/
theorem isClean_assignAux {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    (hF : IsClean F) (j : Fin s) (bval : Bool) : IsClean (assignAux F j bval) :=
  isClean_relabelCS _ (isClean_assignVar hF (Sum.inr j) bval)

/-- Assigning `y j ↦ bval` removes at least `litCount F (Sum.inr j, bval)` clauses. -/
theorem card_assignAux_add_litCount_le {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (j : Fin s) (bval : Bool) :
    (assignAux F j bval).card + litCount F (Sum.inr j, bval) ≤ F.card := by
  rw [assignAux, relabelCS_card]
  exact card_assignVar_add_litCount_le F (Sum.inr j) bval

/-- The clause count of `assignAux F j bval` is at most the number of clauses of `F` not
containing `(Sum.inr j, bval)`. -/
theorem card_assignAux_le_card_filter {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (j : Fin s) (bval : Bool) :
    (assignAux F j bval).card ≤ (F.filter fun C => (Sum.inr j, bval) ∉ C).card := by
  rw [assignAux, relabelCS_card, assignVar]
  exact card_image_le

/-- Satisfaction of `assignAux F j bval` lifts back to `F` with `y j = bval`. -/
theorem sat_assignAux_iff {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (j : Fin s) (bval : Bool) (x : BitString n) (y' : BitString (s - 1)) :
    (assignAux F j bval).Sat (Sum.elim x y') ↔
      ∃ y : BitString s, y j = bval ∧
        (∀ u (hu : u ≠ j), y u = y' (dropFinEquiv j ⟨u, hu⟩)) ∧
        F.Sat (Sum.elim x y) := by
  rw [assignAux, sat_relabelCS_iff, sat_assignVar_iff]
  let y₀ : BitString s := fun u => if h : u = j then bval else y' (dropFinEquiv j ⟨u, h⟩)
  have hfun : (fun u : Fin n ⊕ Fin s =>
      if h : u = Sum.inr j then bval else (Sum.elim x y' ∘ dropAuxSumEquiv j) ⟨u, h⟩) =
      Sum.elim x y₀ := by
    funext u
    cases u with
    | inl a => simp [dropAuxSumEquiv]
    | inr k =>
      by_cases hk : k = j
      · subst hk; simp [y₀]
      · have hne : (Sum.inr k : Fin n ⊕ Fin s) ≠ Sum.inr j := fun h => hk (Sum.inr.inj h)
        simp [y₀, hk, hne, dropAuxSumEquiv]
  rw [hfun]
  constructor
  · intro hsat
    exact ⟨y₀, by simp [y₀], fun u hu => by simp [y₀, hu], hsat⟩
  · rintro ⟨y, hyj, hyu, hsat⟩
    have hy_eq : y = y₀ := by
      funext u
      by_cases hu : u = j
      · subst hu; simp [y₀, hyj]
      · simp [y₀, hu, hyu u hu]
    rwa [← hy_eq]

/-- Assigning a forced auxiliary variable preserves encoding semantics. -/
theorem encodesCS_assignAux_of_forced {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    {f : BooleanFunction n} (hEnc : EncodesCS F f) (j : Fin s) (bval : Bool)
    (hforced : ∀ x y, F.Sat (Sum.elim x y) → y j = bval) :
    EncodesCS (assignAux F j bval) f := by
  rw [encodesCS_iff]
  intro x
  rw [encodesCS_iff.1 hEnc x]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun k => y ((dropFinEquiv j).symm k).1, (sat_assignAux_iff F j bval x _).2
      ⟨y, hforced x y hy, fun u hu => by simp, hy⟩⟩
  · rintro ⟨y', hy'⟩
    obtain ⟨y, -, -, hsat⟩ := (sat_assignAux_iff F j bval x y').1 hy'
    exact ⟨y, hsat⟩

/-! ### Forced auxiliary variable elimination and literal substitution -/

/-- If `F` is satisfied by at least one assignment and every satisfying assignment forces
`y j = bval`, then `F` must contain at least one clause with `(Sum.inr j, bval)`. -/
theorem forced_aux_eliminates_clause {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    (hsat_ex : ∃ x y, F.Sat (Sum.elim x y)) (j : Fin s) (bval : Bool)
    (hforced : ∀ x y, F.Sat (Sum.elim x y) → y j = bval) :
    1 ≤ litCount F (Sum.inr j, bval) := by
  by_contra h0
  have hnone : ∀ C ∈ F, (Sum.inr j, bval) ∉ C := by
    intro C hC hmem
    have hpos : 0 < litCount F (Sum.inr j, bval) := litCount_pos_iff.2 ⟨C, hC, hmem⟩
    omega
  obtain ⟨x, y, hxy⟩ := hsat_ex
  have hyj : y j = bval := hforced x y hxy
  let y' : BitString s := Function.update y j (!bval)
  have hxy' : F.Sat (Sum.elim x y') := by
    intro C hC
    obtain ⟨⟨v, b⟩, hl, hlb⟩ := hxy C hC
    cases v with
    | inl a => exact ⟨(Sum.inl a, b), hl, hlb⟩
    | inr k =>
      by_cases hkj : k = j
      · subst hkj
        have hbv : b = bval := hlb.symm.trans hyj
        subst hbv
        exact absurd hl (hnone C hC)
      · exact ⟨(Sum.inr k, b), hl, by simpa [y', hkj] using hlb⟩
  have hcontra : y' j = bval := hforced x y' hxy'
  have hy'j : y' j = !bval := Function.update_self j (!bval) y
  rw [hy'j] at hcontra
  cases bval <;> simp at hcontra

/-- Replace auxiliary variable `j` by deterministic literal `L` (sending `(Sum.inr j, true) ↦ L`
and `(Sum.inr j, false) ↦ L.negate`) and drop tautological clauses. -/
noncomputable def substAuxLit {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (j : Fin s) (L : Literal (Fin n)) : ClauseSet (Fin n ⊕ Fin (s - 1)) :=
  let mapLit : Literal (Fin n ⊕ Fin s) → Literal (Fin n ⊕ Fin (s - 1)) := fun l =>
    match l.1 with
    | Sum.inl a => (Sum.inl a, l.2)
    | Sum.inr k =>
      if h : k = j then
        (Sum.inl L.1, if l.2 then L.2 else !L.2)
      else
        (Sum.inr (dropFinEquiv j ⟨k, h⟩), l.2)
  cleanCS (F.image fun C => C.image mapLit)

/-- `substAuxLit` produces a clean clause set. -/
theorem isClean_substAuxLit {n s : ℕ} (F : ClauseSet (Fin n ⊕ Fin s))
    (j : Fin s) (L : Literal (Fin n)) : IsClean (substAuxLit F j L) :=
  isClean_cleanCS _

/-- Substituting a forced auxiliary variable `y j = Literal.eval x L` preserves encoding
semantics. -/
theorem encodesCS_substAuxLit {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    {f : BooleanFunction n} (hEnc : EncodesCS F f) (j : Fin s) (L : Literal (Fin n))
    (hforced : ∀ x y, F.Sat (Sum.elim x y) → y j = Literal.eval x L) :
    EncodesCS (substAuxLit F j L) f := by
  let mapLit : Literal (Fin n ⊕ Fin s) → Literal (Fin n ⊕ Fin (s - 1)) := fun l =>
    match l.1 with
    | Sum.inl a => (Sum.inl a, l.2)
    | Sum.inr k =>
      if h : k = j then
        (Sum.inl L.1, if l.2 then L.2 else !L.2)
      else
        (Sum.inr (dropFinEquiv j ⟨k, h⟩), l.2)
  have heval_mapLit (x : BitString n) (y : BitString s) (y' : BitString (s - 1))
      (hyj : y j = Literal.eval x L)
      (hyu : ∀ k (hk : k ≠ j), y k = y' (dropFinEquiv j ⟨k, hk⟩))
      (l : Literal (Fin n ⊕ Fin s)) :
      Sum.elim x y' (mapLit l).1 = (mapLit l).2 ↔ Sum.elim x y l.1 = l.2 := by
    obtain ⟨v, b⟩ := l
    cases v with
    | inl a => simp [mapLit]
    | inr k =>
      by_cases hkj : k = j
      · subst hkj
        simp only [mapLit, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr, hyj, Literal.eval]
        cases b <;> cases x L.1 <;> cases L.2 <;> simp
      · simp [mapLit, hkj, hyu k hkj]
  rw [encodesCS_iff]
  intro x
  rw [encodesCS_iff.1 hEnc x]
  constructor
  · rintro ⟨y, hy⟩
    let y' : BitString (s - 1) := fun k => y ((dropFinEquiv j).symm k).1
    have hyj : y j = Literal.eval x L := hforced x y hy
    have hyu : ∀ k (hk : k ≠ j), y k = y' (dropFinEquiv j ⟨k, hk⟩) := fun k hk => by simp [y']
    refine ⟨y', (sat_cleanCS_iff _ _).2 ?_⟩
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hC'
    obtain ⟨l, hl, hlv⟩ := hy C hC
    exact ⟨mapLit l, mem_image.2 ⟨l, hl, rfl⟩, (heval_mapLit x y y' hyj hyu l).2 hlv⟩
  · rintro ⟨y', hy'⟩
    have hy'' := (sat_cleanCS_iff _ _).1 hy'
    let y : BitString s := fun k =>
      if h : k = j then Literal.eval x L else y' (dropFinEquiv j ⟨k, h⟩)
    have hyj : y j = Literal.eval x L := by simp [y]
    have hyu : ∀ k (hk : k ≠ j), y k = y' (dropFinEquiv j ⟨k, hk⟩) := fun k hk => by simp [y, hk]
    refine ⟨y, fun C hC => ?_⟩
    obtain ⟨l', hl', hlv'⟩ := hy'' (C.image mapLit) (mem_image.2 ⟨C, hC, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hl'
    exact ⟨l, hl, (heval_mapLit x y y' hyj hyu l).1 hlv'⟩

/-- If some clause `C₀ ∈ F` becomes tautological under `substAuxLit F j L`, then the clause count
strictly drops by at least `1`. -/
theorem card_substAuxLit_add_one_le {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)}
    {j : Fin s} {L : Literal (Fin n)} {C₀ : Finset (Literal (Fin n ⊕ Fin s))}
    (hC₀ : C₀ ∈ F) {pol : Bool}
    (haux : (Sum.inr j, pol) ∈ C₀)
    (hdet : (Sum.inl L.1, !(if pol then L.2 else !L.2)) ∈ C₀) :
    (substAuxLit F j L).card + 1 ≤ F.card := by
  let mapLit : Literal (Fin n ⊕ Fin s) → Literal (Fin n ⊕ Fin (s - 1)) := fun l =>
    match l.1 with
    | Sum.inl a => (Sum.inl a, l.2)
    | Sum.inr k =>
      if h : k = j then
        (Sum.inl L.1, if l.2 then L.2 else !L.2)
      else
        (Sum.inr (dropFinEquiv j ⟨k, h⟩), l.2)
  have hsub : substAuxLit F j L ⊆ (F.erase C₀).image fun C => C.image mapLit := by
    intro C' hC'
    obtain ⟨himg, hnt⟩ := mem_filter.1 hC'
    obtain ⟨C, hC, rfl⟩ := mem_image.1 himg
    refine mem_image.2 ⟨C, mem_erase.2 ⟨?_, hC⟩, rfl⟩
    intro hEq
    subst hEq
    have h1 : (Sum.inl L.1, if pol then L.2 else !L.2) ∈ C.image mapLit :=
      mem_image.2 ⟨(Sum.inr j, pol), haux, by simp [mapLit]⟩
    have h2 : (Sum.inl L.1, !(if pol then L.2 else !L.2)) ∈ C.image mapLit :=
      mem_image.2 ⟨(Sum.inl L.1, !(if pol then L.2 else !L.2)), hdet, by simp [mapLit]⟩
    exact hnt _ h1 h2
  have hcard : (substAuxLit F j L).card ≤ (F.erase C₀).card :=
    (card_le_card hsub).trans card_image_le
  rw [card_erase_of_mem hC₀] at hcard
  have hpos : 1 ≤ F.card := card_pos.2 ⟨C₀, hC₀⟩
  omega

/-! ### Davis--Putnam resolution elimination of `(0, t)` and `(1, t)` auxiliary variables -/

/-- Eliminating a `(0, t)` auxiliary variable decreases `s` without increasing the clause count. -/
theorem elim_zero_aux {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (hClean : IsClean F) (hEnc : EncodesCS F f) (j : Fin s) (bval : Bool)
    (h0 : litCount F (Sum.inr j, bval) = 0) :
    ∃ F' : ClauseSet (Fin n ⊕ Fin (s - 1)),
      IsClean F' ∧ EncodesCS F' f ∧ F'.card ≤ F.card := by
  have hnone : ∀ C ∈ F, (Sum.inr j, bval) ∉ C := by
    intro C hC hmem
    have : 0 < litCount F (Sum.inr j, bval) := litCount_pos_iff.2 ⟨C, hC, hmem⟩
    omega
  refine ⟨assignAux F j (!bval), isClean_assignAux hClean j (!bval), ?_, ?_⟩
  · rw [encodesCS_iff]
    intro x
    rw [encodesCS_iff.1 hEnc x]
    constructor
    · rintro ⟨y, hy⟩
      let y' : BitString (s - 1) := fun k => y ((dropFinEquiv j).symm k).1
      let y₁ : BitString s := Function.update y j (!bval)
      have hy₁ : F.Sat (Sum.elim x y₁) := by
        intro C hC
        obtain ⟨⟨v, b⟩, hl, hlb⟩ := hy C hC
        cases v with
        | inl a => exact ⟨(Sum.inl a, b), hl, hlb⟩
        | inr k =>
          by_cases hkj : k = j
          · subst hkj
            by_cases hbv : b = bval
            · subst hbv; exact absurd hl (hnone C hC)
            · refine ⟨(Sum.inr k, b), hl, ?_⟩
              have hb' : b = !bval := by cases b <;> cases bval <;> simp_all
              simp [y₁, hb']
          · exact ⟨(Sum.inr k, b), hl, by simpa [y₁, hkj] using hlb⟩
      refine ⟨y', (sat_assignAux_iff F j (!bval) x y').2
        ⟨y₁, Function.update_self _ _ _, fun u hu => by simp [y₁, hu, y'], hy₁⟩⟩
    · rintro ⟨y', hy'⟩
      obtain ⟨y, -, -, hsat⟩ := (sat_assignAux_iff F j (!bval) x y').1 hy'
      exact ⟨y, hsat⟩
  · have := card_assignAux_add_litCount_le F j (!bval)
    omega

/-- Eliminating a `(1, t)` auxiliary variable via Davis--Putnam resolution strictly decreases the
clause count (`parity_cnf_encodings.tex:660-664`). -/
theorem elim_one_aux {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (hClean : IsClean F) (hEnc : EncodesCS F f) (j : Fin s) (bval : Bool)
    (h1 : litCount F (Sum.inr j, bval) = 1) :
    ∃ F' : ClauseSet (Fin n ⊕ Fin (s - 1)),
      IsClean F' ∧ EncodesCS F' f ∧ F'.card + 1 ≤ F.card := by
  let v : Fin n ⊕ Fin s := Sum.inr j
  obtain ⟨C₁, hC₁_eq⟩ := card_eq_one.1 h1
  have hC₁_mem : C₁ ∈ F ∧ (v, bval) ∈ C₁ := by
    have : C₁ ∈ F.filter (fun C => (v, bval) ∈ C) := hC₁_eq.symm ▸ mem_singleton_self C₁
    exact mem_filter.1 this
  have hC₁_uniq : ∀ C ∈ F, (v, bval) ∈ C → C = C₁ := by
    intro C hC hm
    have : C ∈ ({C₁} : ClauseSet _) := hC₁_eq ▸ mem_filter.2 ⟨hC, hm⟩
    exact mem_singleton.1 this
  let Fneg : ClauseSet (Fin n ⊕ Fin s) := F.filter fun C => (v, !bval) ∈ C
  let Frest : ClauseSet (Fin n ⊕ Fin s) := F.filter fun C => (v, bval) ∉ C ∧ (v, !bval) ∉ C
  let resClause :
      Finset (Literal (Fin n ⊕ Fin s)) → Finset (Literal {u : Fin n ⊕ Fin s // u ≠ v}) :=
    fun C₀ => dropVarClause v ((C₀.erase (v, !bval)) ∪ (C₁.erase (v, bval)))
  let Fraw : ClauseSet {u : Fin n ⊕ Fin s // u ≠ v} :=
    Frest.image (dropVarClause v) ∪ cleanCS (Fneg.image resClause)
  let eSum : {u : Fin n ⊕ Fin s // u ≠ v} ≃ Fin n ⊕ Fin (s - 1) := dropAuxSumEquiv j
  let F' : ClauseSet (Fin n ⊕ Fin (s - 1)) := relabelCS eSum Fraw
  have hClean_raw : IsClean Fraw := by
    intro C' hC'
    rcases mem_union.1 hC' with hR | hN
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hR
      exact isNonTaut_dropVarClause (hClean C (mem_filter.1 hC).1)
    · exact isClean_cleanCS _ C' hN
  have hcard_F : F.card = 1 + Fneg.card + Frest.card := by
    have hC₁_not_neg : C₁ ∉ Fneg := fun h =>
      hClean C₁ hC₁_mem.1 (v, bval) hC₁_mem.2 (mem_filter.1 h).2
    have hC₁_not_rest : C₁ ∉ Frest := fun h => (mem_filter.1 h).2.1 hC₁_mem.2
    have hdisj_nr : Disjoint Fneg Frest :=
      disjoint_left.2 fun C h1 h2 => (mem_filter.1 h2).2.2 (mem_filter.1 h1).2
    have hunion : F = insert C₁ (Fneg ∪ Frest) := by
      ext C
      constructor
      · intro hCF
        by_cases hp : (v, bval) ∈ C
        · rw [hC₁_uniq C hCF hp]; exact mem_insert_self _ _
        · by_cases hn : (v, !bval) ∈ C
          · exact mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨hCF, hn⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_filter.2 ⟨hCF, hp, hn⟩))
      · intro h
        rcases mem_insert.1 h with rfl | hu
        · exact hC₁_mem.1
        · rcases mem_union.1 hu with h1 | h2
          · exact (mem_filter.1 h1).1
          · exact (mem_filter.1 h2).1
    rw [hunion, card_insert_of_notMem (by simp [hC₁_not_neg, hC₁_not_rest]),
      card_union_of_disjoint hdisj_nr]
    omega
  have hcard_F' : F'.card + 1 ≤ F.card := by
    have h1 : F'.card = Fraw.card := relabelCS_card eSum Fraw
    have h2 : Fraw.card ≤ Frest.card + Fneg.card := by
      calc Fraw.card
          ≤ (Frest.image (dropVarClause v)).card + (cleanCS (Fneg.image resClause)).card :=
            card_union_le _ _
        _ ≤ Frest.card + (Fneg.image resClause).card :=
            add_le_add card_image_le (card_cleanCS_le _)
        _ ≤ Frest.card + Fneg.card := add_le_add le_rfl card_image_le
    omega
  have hEnc_F' : EncodesCS F' f := by
    rw [encodesCS_iff]
    intro x
    rw [encodesCS_iff.1 hEnc x]
    constructor
    · rintro ⟨y, hy⟩
      let y' : BitString (s - 1) := fun k => y ((dropFinEquiv j).symm k).1
      refine ⟨y', (sat_relabelCS_iff eSum Fraw _).2 ?_⟩
      have hσ (u : {u : Fin n ⊕ Fin s // u ≠ v}) :
          (Sum.elim x y' ∘ eSum) u = Sum.elim x y u.1 := by
        obtain ⟨u, hu⟩ := u
        cases u with
        | inl a => rfl
        | inr k => simp [eSum, dropAuxSumEquiv, y']
      intro C' hC'
      rcases mem_union.1 hC' with hR | hN
      · obtain ⟨C, hC, rfl⟩ := mem_image.1 hR
        obtain ⟨hCF, hnp, hnn⟩ := mem_filter.1 hC
        obtain ⟨⟨u, b⟩, hl, hlb⟩ := hy C hCF
        have huv : u ≠ v := by
          rintro rfl
          by_cases hbv : b = bval
          · subst hbv; exact hnp hl
          · have : b = !bval := by cases b <;> cases bval <;> simp_all
            subst this; exact hnn hl
        exact ⟨(⟨u, huv⟩, b), mem_dropVarClause.2 hl, (hσ ⟨u, huv⟩).trans hlb⟩
      · obtain ⟨C₀, hC₀, rfl⟩ := mem_image.1 (mem_filter.1 hN).1
        obtain ⟨hC₀F, hC₀neg⟩ := mem_filter.1 hC₀
        by_cases hyj : y j = bval
        · obtain ⟨⟨u, b⟩, hl, hlb⟩ := hy C₀ hC₀F
          have hne_lit : (u, b) ≠ (v, !bval) := by
            rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            simp [v, hyj] at hlb
          have huv : u ≠ v := by
            rintro rfl
            have hbv : b = bval := by simpa [v, hyj] using hlb.symm
            rw [hbv] at hl
            exact hClean C₀ hC₀F (v, bval) hl hC₀neg
          refine ⟨(⟨u, huv⟩, b), mem_dropVarClause.2
            (mem_union_left _ (mem_erase.2 ⟨hne_lit, hl⟩)), (hσ ⟨u, huv⟩).trans hlb⟩
        · obtain ⟨⟨u, b⟩, hl, hlb⟩ := hy C₁ hC₁_mem.1
          have hne_lit : (u, b) ≠ (v, bval) := by
            rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact hyj hlb
          have huv : u ≠ v := by
            rintro rfl
            have hbv : b = !bval := by
              have : y j = b := hlb
              cases b <;> cases bval <;> simp_all
            subst hbv
            exact hClean C₁ hC₁_mem.1 (v, bval) hC₁_mem.2 hl
          refine ⟨(⟨u, huv⟩, b), mem_dropVarClause.2
            (mem_union_right _ (mem_erase.2 ⟨hne_lit, hl⟩)), (hσ ⟨u, huv⟩).trans hlb⟩
    · rintro ⟨y', hy'⟩
      have hsat_raw : Fraw.Sat (Sum.elim x y' ∘ eSum) := (sat_relabelCS_iff eSum Fraw _).1 hy'
      let σ : {u : Fin n ⊕ Fin s // u ≠ v} → Bool := Sum.elim x y' ∘ eSum
      let extY : Bool → BitString s := fun bval' k =>
        if h : k = j then bval' else y' (dropFinEquiv j ⟨k, h⟩)
      have hext (bval' : Bool) (u : Fin n ⊕ Fin s) (hu : u ≠ v) :
          Sum.elim x (extY bval') u = σ ⟨u, hu⟩ := by
        cases u with
        | inl a => rfl
        | inr k =>
          have hkj : k ≠ j := fun hk => hu (congrArg Sum.inr hk)
          simp [extY, hkj, σ, eSum, dropAuxSumEquiv]
      have hrest_sat (bval' : Bool) :
          ∀ C ∈ Frest, ∃ l ∈ C, Sum.elim x (extY bval') l.1 = l.2 := by
        intro C hC
        obtain ⟨l, hl, hlv⟩ := hsat_raw (dropVarClause v C)
          (mem_union_left _ (mem_image.2 ⟨C, hC, rfl⟩))
        exact ⟨(l.1.1, l.2), mem_dropVarClause.1 hl, (hext bval' l.1.1 l.1.2).trans hlv⟩
      by_cases hC₁_other : ∃ l ∈ C₁.erase (v, bval),
          ∃ (hlv : l.1 ≠ v), σ ⟨l.1, hlv⟩ = l.2
      · obtain ⟨l, hl, hlv, hsat_l⟩ := hC₁_other
        refine ⟨extY (!bval), fun C hCF => ?_⟩
        by_cases hp : (v, bval) ∈ C
        · rw [hC₁_uniq C hCF hp]
          exact ⟨l, (mem_erase.1 hl).2, (hext (!bval) l.1 hlv).trans hsat_l⟩
        · by_cases hn : (v, !bval) ∈ C
          · exact ⟨(v, !bval), hn, by simp [v, extY]⟩
          · exact hrest_sat (!bval) C (mem_filter.2 ⟨hCF, hp, hn⟩)
      · push Not at hC₁_other
        refine ⟨extY bval, fun C hCF => ?_⟩
        by_cases hp : (v, bval) ∈ C
        · exact ⟨(v, bval), hp, by simp [v, extY]⟩
        · by_cases hn : (v, !bval) ∈ C
          · have hCneg : C ∈ Fneg := mem_filter.2 ⟨hCF, hn⟩
            by_cases hnt : IsNonTaut (resClause C)
            · obtain ⟨l, hl, hlv⟩ := hsat_raw (resClause C)
                (mem_union_right _ (mem_filter.2 ⟨mem_image.2 ⟨C, hCneg, rfl⟩, hnt⟩))
              have hmemU := mem_dropVarClause.1 hl
              rcases mem_union.1 hmemU with hL | hR
              · exact ⟨(l.1.1, l.2), (mem_erase.1 hL).2, (hext bval l.1.1 l.1.2).trans hlv⟩
              · exact absurd hlv (hC₁_other (l.1.1, l.2) hR l.1.2)
            · unfold IsNonTaut at hnt
              push Not at hnt
              obtain ⟨l, hl, hneg⟩ := hnt
              have h1 := mem_dropVarClause.1 hl
              have h2 := mem_dropVarClause.1 hneg
              rcases mem_union.1 h1 with h1C | h1C₁
              · rcases mem_union.1 h2 with h2C | h2C₁
                · exact absurd (mem_erase.1 h2C).2 (hClean C hCF _ (mem_erase.1 h1C).2)
                · have hf : σ l.1 ≠ !l.2 := hC₁_other (l.1.1, !l.2) h2C₁ l.1.2
                  have ht : σ l.1 = l.2 := by cases hs : σ l.1 <;> cases hb : l.2 <;> simp_all
                  exact ⟨(l.1.1, l.2), (mem_erase.1 h1C).2, (hext bval l.1.1 l.1.2).trans ht⟩
              · rcases mem_union.1 h2 with h2C | h2C₁
                · have hf : σ l.1 ≠ l.2 := hC₁_other (l.1.1, l.2) h1C₁ l.1.2
                  have ht : σ l.1 = !l.2 := by cases hs : σ l.1 <;> cases hb : l.2 <;> simp_all
                  exact ⟨(l.1.1, !l.2), (mem_erase.1 h2C).2, (hext bval l.1.1 l.1.2).trans ht⟩
                · exact absurd (mem_erase.1 h2C₁).2 (hClean C₁ hC₁_mem.1 _ (mem_erase.1 h1C₁).2)
          · exact hrest_sat bval C (mem_filter.2 ⟨hCF, hp, hn⟩)
  exact ⟨F', isClean_relabelCS eSum hClean_raw, hEnc_F', hcard_F'⟩

/-! ### Criticality for clean clause-set encodings of parity -/

/-- If `F` encodes `b ^^ parity n`, `(x, y)` satisfies `F`, and we flip deterministic bit `i`,
then some clause `C ∈ F` contains `(Sum.inl i, x i)` and every other literal of `C` evaluates to
`false` under `(x, y)`. -/
theorem exists_critical_det {n s : ℕ} {F : ClauseSet (Fin n ⊕ Fin s)} {b : Bool}
    (hClean : IsClean F) (hEnc : EncodesCS F (fun x => b ^^ parity n x))
    {x : BitString n} {y : BitString s} (hsat : F.Sat (Sum.elim x y)) (i : Fin n) :
    ∃ C ∈ F, (Sum.inl i, x i) ∈ C ∧
      ∀ l ∈ C, l ≠ (Sum.inl i, x i) → Sum.elim x y l.1 ≠ l.2 := by
  let x' := Function.update x i (!x i)
  have hparx : (b ^^ parity n x) = true := (encodesCS_iff.1 hEnc x).2 ⟨y, hsat⟩
  have hparx' : (b ^^ parity n x') = false := by
    rw [show parity n x' = !parity n x from parity_update_not x i]
    cases b <;> cases hp : parity n x <;> simp_all
  have hunsat : ¬ F.Sat (Sum.elim x' y) := fun h =>
    Bool.false_ne_true (hparx'.symm.trans ((encodesCS_iff.1 hEnc x').2 ⟨y, h⟩))
  unfold ClauseSet.Sat at hunsat
  push Not at hunsat
  obtain ⟨C, hCF, hCfalse⟩ := hunsat
  obtain ⟨l₀, hl₀, hl₀sat⟩ := hsat C hCF
  have hl₀eq : l₀ = (Sum.inl i, x i) := by
    obtain ⟨v, bv⟩ := l₀
    cases v with
    | inr k => exact absurd hl₀sat (hCfalse (Sum.inr k, bv) hl₀)
    | inl a =>
      by_cases hai : a = i
      · subst hai; exact Prod.ext rfl hl₀sat.symm
      · exact absurd (by simpa [x', hai] using hl₀sat) (hCfalse (Sum.inl a, bv) hl₀)
  refine ⟨C, hCF, hl₀eq ▸ hl₀, fun l hl hne => ?_⟩
  obtain ⟨v, bv⟩ := l
  cases v with
  | inr k => exact hCfalse (Sum.inr k, bv) hl
  | inl a =>
    by_cases hai : a = i
    · subst hai
      have hbv : bv = !x a := by
        have hne' : bv ≠ x a := fun h => hne (Prod.ext rfl h)
        cases bv <;> cases hxa : x a <;> simp_all
      subst hbv
      exact absurd hl (hClean C hCF (Sum.inl a, x a) (hl₀eq ▸ hl₀))
    · simpa [x', hai] using hCfalse (Sum.inl a, bv) hl

/-- Every deterministic literal `(Sum.inl i, bval)` appears at least once in any clean encoding of
`b ^^ parity n` when `n ≥ 2`. -/
theorem one_le_litCount_det {n s : ℕ} (hn : 2 ≤ n) {F : ClauseSet (Fin n ⊕ Fin s)}
    {b : Bool} (hClean : IsClean F) (hEnc : EncodesCS F (fun x => b ^^ parity n x))
    (i : Fin n) (bval : Bool) : 1 ≤ litCount F (Sum.inl i, bval) := by
  obtain ⟨x, hx, hpar⟩ := exists_shifted_parity_agree_on b {i} (by simp; omega) (fun _ => bval)
  have hxi : x i = bval := hx i (mem_singleton_self i)
  obtain ⟨y, hy⟩ := (encodesCS_iff.1 hEnc x).1 hpar
  obtain ⟨C, hCF, hmem, -⟩ := exists_critical_det hClean hEnc hy i
  rw [hxi] at hmem
  exact litCount_pos_iff.2 ⟨C, hCF, hmem⟩

end Papers.arxiv_2203_01082
