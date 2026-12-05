module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, and Nikita Slezkin, "CNF Encodings of Parity", lipics-mfcs-2022-47, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.47. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Clause-Set Operations for Minimal Parity Encodings

Internal clause-set toolkit supporting the Section 3.3 inductive lower bound `3n - 9` of
*CNF Encodings of Parity* (`doi:10.4230/LIPIcs.MFCS.2022.47`): simultaneous literal restriction,
deterministic/auxiliary coordinate elimination, auxiliary-literal substitution, and minimality
invariants (absence of tautologies and `≥ 2` occurrences of every auxiliary literal).
-/

public section

namespace Papers.lipics_mfcs_2022_47

open Cslib Cslib.Logic.PL Finset

/-! ### Basic clause-set predicates -/

/-- Shorthand for clause sets over `n` deterministic and `s` auxiliary variables. -/
abbrev ParityCS (n s : ℕ) := ClauseSet (Fin n ⊕ Fin s)

/-- A clause set `ψ` over `Fin n ⊕ Fin s` encodes `PARₙ = b`. -/
def EncodesParity (n s : ℕ) (b : Bool) (ψ : ParityCS n s) : Prop :=
  ∀ x : BitString n, parity n x = b ↔ ∃ y : BitString s, ψ.Sat (Sum.elim x y)

/-- Characterization of `EncodesParity`. -/
theorem encodesParity_iff {n s : ℕ} {b : Bool} {ψ : ParityCS n s} :
    EncodesParity n s b ψ ↔
      ∀ x : BitString n, parity n x = b ↔ ∃ y : BitString s, ψ.Sat (Sum.elim x y) :=
  Iff.rfl

/-- Negation of a propositional literal. -/
@[expose] def negLit {V : Type*} (l : Literal V) : Literal V :=
  (l.1, !l.2)

/-- Explicit formula for `negLit` on a pair `(v, b)`. -/
theorem negLit_mk {V : Type*} (v : V) (b : Bool) : negLit (v, b) = (v, !b) := by
  rfl

/-- Double negation of a literal. -/
@[simp] theorem negLit_negLit {V : Type*} (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

/-- A literal differs from its negation. -/
theorem negLit_ne_self {V : Type*} (l : Literal V) : negLit l ≠ l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [negLit]

/-- A clause is tautological when it contains a literal and its negation. -/
def IsTaut {V : Type*} (C : Finset (Literal V)) : Prop :=
  ∃ l ∈ C, negLit l ∈ C

/-- Characterization of `IsTaut`. -/
theorem isTaut_iff {V : Type*} {C : Finset (Literal V)} :
    IsTaut C ↔ ∃ l ∈ C, negLit l ∈ C :=
  Iff.rfl

/-- Decidability of `IsTaut`. -/
instance instDecidableIsTaut {V : Type*} [DecidableEq V] (C : Finset (Literal V)) :
    Decidable (IsTaut C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, negLit l ∈ C))

/-- Drop all tautological clauses from a clause set. -/
def dropTaut {V : Type*} [DecidableEq V] (ψ : ClauseSet V) : ClauseSet V :=
  ψ.filter fun C ↦ ¬ IsTaut C

/-- Dropping tautological clauses preserves satisfaction. -/
theorem sat_dropTaut_iff {V : Type*} [DecidableEq V] (ψ : ClauseSet V) (α : V → Bool) :
    (dropTaut ψ).Sat α ↔ ψ.Sat α := by
  constructor
  · intro h C hC
    by_cases ht : IsTaut C
    · obtain ⟨⟨v, b⟩, hl, hnl⟩ := isTaut_iff.mp ht
      cases hv : α v
      · cases b
        · exact ⟨(v, false), hl, hv⟩
        · exact ⟨(v, false), hnl, hv⟩
      · cases b
        · exact ⟨(v, true), hnl, hv⟩
        · exact ⟨(v, true), hl, hv⟩
    · exact h C (Finset.mem_filter.mpr ⟨hC, ht⟩)
  · intro h C hC
    exact h C (Finset.mem_filter.mp hC).1

/-- Number of clauses in `ψ` containing the literal `l`. -/
def litCount {V : Type*} [DecidableEq V] (ψ : ClauseSet V) (l : Literal V) : ℕ :=
  (ψ.filter fun C ↦ l ∈ C).card

/-- Definition unfolding lemma for `litCount`. -/
theorem litCount_eq {V : Type*} [DecidableEq V] (ψ : ClauseSet V) (l : Literal V) :
    litCount ψ l = (ψ.filter fun C ↦ l ∈ C).card := by
  unfold litCount; rfl

/-- Auxiliary literals appearing in a clause `C`. -/
def auxLits {n s : ℕ} (C : Finset (Literal (Fin n ⊕ Fin s))) : Finset (Literal (Fin s)) :=
  (Finset.univ : Finset (Literal (Fin s))).filter fun q ↦ (Sum.inr q.1, q.2) ∈ C

/-- Membership in `auxLits C`. -/
@[simp] theorem mem_auxLits {n s : ℕ} {C : Finset (Literal (Fin n ⊕ Fin s))}
    {q : Literal (Fin s)} :
    q ∈ auxLits C ↔ (Sum.inr q.1, q.2) ∈ C := by
  simp [auxLits]

/-! ### Constructing parity inputs with prescribed coordinates -/

/-- Given any strict subset `T ⊂ Fin n`, prescribed values `g`, and target parity `b`, there
exists `x : BitString n` with `parity n x = b` agreeing with `g` on `T`. -/
theorem exists_bitString_parity_agree {n : ℕ} {T : Finset (Fin n)} (hT : #T < n)
    (g : BitString n) (b : Bool) :
    ∃ x : BitString n, parity n x = b ∧ ∀ i ∈ T, x i = g i := by
  have hne : (Finset.univ \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard : n ≤ #T := by simpa using Finset.card_le_card hsub
    omega
  obtain ⟨w, hw⟩ := hne
  have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
  by_cases hpar : parity n g = b
  · exact ⟨g, hpar, fun _ _ ↦ rfl⟩
  · refine ⟨Function.update g w (!g w), ?_, fun i hi ↦ ?_⟩
    · rw [parity_update_not]
      cases h : parity n g <;> cases b <;> simp_all
    · exact Function.update_of_ne (fun h ↦ hwT (by rwa [← h])) _ g

/-- Fixing 1 coordinate when `2 ≤ n`. -/
theorem exists_parity_fix1 {n : ℕ} (hn : 2 ≤ n) (b : Bool) (i : Fin n) (vi : Bool) :
    ∃ x : BitString n, parity n x = b ∧ x i = vi := by
  obtain ⟨x, hx, hag⟩ := exists_bitString_parity_agree (T := {i}) (by simp; omega)
    (fun _ ↦ vi) b
  exact ⟨x, hx, hag i (Finset.mem_singleton_self i)⟩

/-- Fixing 2 distinct coordinates when `3 ≤ n`. -/
theorem exists_parity_fix2 {n : ℕ} (hn : 3 ≤ n) (b : Bool)
    {i j : Fin n} (hij : i ≠ j) (vi vj : Bool) :
    ∃ x : BitString n, parity n x = b ∧ x i = vi ∧ x j = vj := by
  let g : BitString n := fun k ↦ if k = i then vi else vj
  have hcard : #({i, j} : Finset (Fin n)) < n := by
    have : #({i, j} : Finset (Fin n)) ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x, hx, hag⟩ := exists_bitString_parity_agree (T := {i, j}) hcard g b
  refine ⟨x, hx, ?_, ?_⟩
  · simpa [g] using hag i (Finset.mem_insert_self i {j})
  · simpa [g, hij.symm] using hag j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))

/-- Fixing 3 pairwise distinct coordinates when `4 ≤ n`. -/
theorem exists_parity_fix3 {n : ℕ} (hn : 4 ≤ n) (b : Bool)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (vi vj vk : Bool) :
    ∃ x : BitString n, parity n x = b ∧ x i = vi ∧ x j = vj ∧ x k = vk := by
  let g : BitString n := fun u ↦ if u = i then vi else if u = j then vj else vk
  have hcard : #({i, j, k} : Finset (Fin n)) < n := by
    have : #({i, j, k} : Finset (Fin n)) ≤ 3 :=
      (Finset.card_insert_le i {j, k}).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  obtain ⟨x, hx, hag⟩ := exists_bitString_parity_agree (T := {i, j, k}) hcard g b
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · simpa [g] using hag i (by simp)
  · simpa [g, hij.symm] using hag j (by simp)
  · simpa [g, hik.symm, hjk.symm] using hag k (by simp)

/-! ### Criticality for a deterministic variable -/

/-- If `ψ` encodes `PARₙ = b`, `(x, y)` satisfies `ψ`, and `i : Fin n`, then there is a clause
`C ∈ ψ` containing `(Sum.inl i, x i)` whose every other literal is false under `(x, y)`. -/
theorem exists_critical_det {n s : ℕ} {b : Bool} {ψ : ParityCS n s}
    (hψ : EncodesParity n s b ψ) {x : BitString n} {y : BitString s}
    (hsat : ψ.Sat (Sum.elim x y)) (i : Fin n) :
    ∃ C ∈ ψ, (Sum.inl i, x i) ∈ C ∧
      ∀ l ∈ C, l ≠ (Sum.inl i, x i) → Sum.elim x y l.1 ≠ l.2 := by
  have hpar : parity n x = b := (encodesParity_iff.mp hψ x).2 ⟨y, hsat⟩
  have hflip_par : parity n (Function.update x i (!x i)) ≠ b := by
    rw [parity_update_not, hpar]
    cases b <;> decide
  have hunsat : ¬ ψ.Sat (Sum.elim (Function.update x i (!x i)) y) := fun h ↦
    hflip_par ((encodesParity_iff.mp hψ _).2 ⟨y, h⟩)
  unfold ClauseSet.Sat at hunsat
  push Not at hunsat
  obtain ⟨C, hC, hCfalse⟩ := hunsat
  obtain ⟨l, hl, hval⟩ := hsat C hC
  have hl_eq : l = (Sum.inl i, x i) := by
    rcases l with ⟨k | r, pol⟩
    · by_cases hki : k = i
      · subst hki
        have : pol = x k := hval.symm
        subst this; rfl
      · exfalso
        exact hCfalse (Sum.inl k, pol) hl (by simpa [Function.update_of_ne hki] using hval)
    · exfalso
      exact hCfalse (Sum.inr r, pol) hl hval
  refine ⟨C, hC, hl_eq ▸ hl, fun l' hl' hne htrue ↦ ?_⟩
  rcases l' with ⟨k | r, pol⟩
  · by_cases hki : k = i
    · subst hki
      have hpol : pol = x k := htrue.symm
      exact hne (by rw [hpol])
    · exact hCfalse (Sum.inl k, pol) hl' (by simpa [Function.update_of_ne hki] using htrue)
  · exact hCfalse (Sum.inr r, pol) hl' htrue

/-- Every deterministic literal appears at least once in any parity encoding (`n ≥ 2`). -/
theorem one_le_litCount_det {n s : ℕ} (hn : 2 ≤ n) {b : Bool} {ψ : ParityCS n s}
    (hψ : EncodesParity n s b ψ) (i : Fin n) (pol : Bool) :
    1 ≤ litCount ψ (Sum.inl i, pol) := by
  obtain ⟨x, hx, hxi⟩ := exists_parity_fix1 hn b i pol
  obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x).1 hx
  obtain ⟨C, hC, hmem, _⟩ := exists_critical_det hψ hy i
  rw [hxi] at hmem
  exact Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hmem⟩⟩

/-! ### Simultaneous literal restriction `restrictLits` -/

/-- A set of literals is consistent if it contains no complementary pair. -/
def Consistent {V : Type*} (L : Finset (Literal V)) : Prop :=
  ∀ l ∈ L, negLit l ∉ L

/-- Characterization of `Consistent`. -/
theorem consistent_iff {V : Type*} {L : Finset (Literal V)} :
    Consistent L ↔ ∀ l ∈ L, negLit l ∉ L := Iff.rfl

/-- Override an assignment `α` to satisfy every literal in `L`. -/
private def override {V : Type*} [DecidableEq V] (α : V → Bool) (L : Finset (Literal V)) :
    V → Bool :=
  fun v ↦ if (v, true) ∈ L then true else if (v, false) ∈ L then false else α v

private theorem override_eq_of_mem {V : Type*} [DecidableEq V] (α : V → Bool)
    {L : Finset (Literal V)} (hL : Consistent L) {l : Literal V} (hl : l ∈ L) :
    override α L l.1 = l.2 := by
  rcases l with ⟨v, b⟩
  cases b
  · have hnt : (v, true) ∉ L := fun ht ↦ consistent_iff.mp hL (v, false) hl ht
    simp [override, hnt, hl]
  · simp [override, hl]

private theorem override_eq_self_of_not_mem {V : Type*} [DecidableEq V] {α : V → Bool}
    {L : Finset (Literal V)} {v : V} (ht : (v, true) ∉ L) (hf : (v, false) ∉ L) :
    override α L v = α v := by
  simp [override, ht, hf]

private theorem override_eq_of_sat {V : Type*} [DecidableEq V] {α : V → Bool}
    {L : Finset (Literal V)} (hα : ∀ l ∈ L, α l.1 = l.2) :
    override α L = α := by
  funext v
  by_cases ht : (v, true) ∈ L
  · simp [override, ht, hα (v, true) ht]
  · by_cases hf : (v, false) ∈ L
    · simp [override, ht, hf, hα (v, false) hf]
    · simp [override, ht, hf]

/-- Restrict a clause set `ψ` by setting every literal in `L` to `true`: drop clauses intersecting
`L` and delete negations of literals in `L` from surviving clauses. -/
def restrictLits {V : Type*} [DecidableEq V] (ψ : ClauseSet V)
    (L : Finset (Literal V)) : ClauseSet V :=
  (ψ.filter fun C ↦ Disjoint C L).image (fun C ↦ C.filter fun l ↦ negLit l ∉ L)

/-- Cardinality bound for `restrictLits`: every clause intersecting `L` is eliminated. -/
theorem card_restrictLits {V : Type*} [DecidableEq V] (ψ : ClauseSet V)
    (L : Finset (Literal V)) :
    (restrictLits ψ L).card + (ψ.filter fun C ↦ ∃ l ∈ L, l ∈ C).card ≤ ψ.card := by
  have h1 : (restrictLits ψ L).card ≤ (ψ.filter fun C ↦ Disjoint C L).card :=
    Finset.card_image_le
  have h2 : (ψ.filter fun C ↦ Disjoint C L).card =
      (ψ.filter fun C ↦ ¬ ∃ l ∈ L, l ∈ C).card := by
    congr 1
    ext C
    simp only [Finset.mem_filter, Finset.disjoint_left, not_exists, not_and]
    exact and_congr_right fun _ ↦ ⟨fun h l hlL hlC ↦ h hlC hlL, fun h l hlC hlL ↦ h l hlL hlC⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := ψ) (p := fun C ↦ ∃ l ∈ L, l ∈ C)
  omega

/-- No literal of `L` or its negation survives in `restrictLits ψ L`. -/
theorem not_mem_of_mem_restrictLits {V : Type*} [DecidableEq V] {ψ : ClauseSet V}
    {L : Finset (Literal V)} {C' : Finset (Literal V)} (hC' : C' ∈ restrictLits ψ L)
    {l : Literal V} (hl : l ∈ L) : l ∉ C' ∧ negLit l ∉ C' := by
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
  have hdisj : Disjoint C L := (Finset.mem_filter.mp hC).2
  refine ⟨fun h ↦ Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h).1 hl,
    fun h ↦ (Finset.mem_filter.mp h).2 (by rw [negLit_negLit]; exact hl)⟩

private theorem sat_restrictLits_iff_override {V : Type*} [DecidableEq V] (ψ : ClauseSet V)
    {L : Finset (Literal V)} (hL : Consistent L) (α : V → Bool) :
    (restrictLits ψ L).Sat α ↔ ψ.Sat (override α L) := by
  constructor
  · intro h C hC
    by_cases hdisj : Disjoint C L
    · obtain ⟨l, hl, hval⟩ := h _ (Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hdisj⟩, rfl⟩)
      obtain ⟨hlC, hnl⟩ := Finset.mem_filter.mp hl
      have hlL : l ∉ L := fun hm ↦ Finset.disjoint_left.mp hdisj hlC hm
      have hov : override α L l.1 = α l.1 := by
        rcases l with ⟨v, b⟩
        cases b
        · exact override_eq_self_of_not_mem hnl hlL
        · exact override_eq_self_of_not_mem hlL hnl
      exact ⟨l, hlC, hov.trans hval⟩
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨l, hlC, hlL⟩ := hdisj
      exact ⟨l, hlC, override_eq_of_mem α hL hlL⟩
  · intro h C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨hCψ, hdisj⟩ := Finset.mem_filter.mp hC
    obtain ⟨l, hlC, hval⟩ := h C hCψ
    have hlL : l ∉ L := fun hm ↦ Finset.disjoint_left.mp hdisj hlC hm
    have hnl : negLit l ∉ L := by
      intro hmem
      have hov := override_eq_of_mem α hL hmem
      have hne : l.2 ≠ !l.2 := by cases l.2 <;> decide
      exact hne (hval.symm.trans hov)
    have hov : override α L l.1 = α l.1 := by
      rcases l with ⟨v, b⟩
      cases b
      · exact override_eq_self_of_not_mem hnl hlL
      · exact override_eq_self_of_not_mem hlL hnl
    exact ⟨l, Finset.mem_filter.mpr ⟨hlC, hnl⟩, hov.symm.trans hval⟩

/-- Witnessing a clause disjoint from `L` containing `negLit q`: if `(x, y)` satisfies `ψ` and
every literal of `L`, `q` is not on a variable of `L`, and flipping `y q.1` to `q.2` falsifies
`ψ`, then some clause of `ψ` disjoint from `L` contains `(Sum.inr q.1, !q.2)`. -/
theorem exists_clause_disjoint_mem_negLit {n s : ℕ} {ψ : ParityCS n s}
    {L : Finset (Literal (Fin n ⊕ Fin s))} (hL : Consistent L)
    {q : Literal (Fin s)}
    (hqL : (Sum.inr q.1, true) ∉ L ∧ (Sum.inr q.1, false) ∉ L)
    {x : BitString n} {y : BitString s}
    (hsat : ψ.Sat (Sum.elim x y))
    (hαL : ∀ l ∈ L, Sum.elim x y l.1 = l.2)
    (hforced : ¬ ψ.Sat (Sum.elim x (Function.update y q.1 q.2))) :
    ∃ D ∈ ψ, Disjoint D L ∧ (Sum.inr q.1, !q.2) ∈ D := by
  let y' : BitString s := Function.update y q.1 q.2
  have hov : override (Sum.elim x y') L = Sum.elim x y' := by
    refine override_eq_of_sat fun l hl ↦ ?_
    rcases l with ⟨i | r, pol⟩
    · exact hαL (Sum.inl i, pol) hl
    · have hne : r ≠ q.1 := by
        rintro rfl
        cases pol
        · exact hqL.2 hl
        · exact hqL.1 hl
      simpa [y', Function.update_of_ne hne] using hαL (Sum.inr r, pol) hl
  have hunsat : ¬ (restrictLits ψ L).Sat (Sum.elim x y') := by
    rw [sat_restrictLits_iff_override ψ hL, hov]
    exact hforced
  unfold ClauseSet.Sat at hunsat
  push Not at hunsat
  obtain ⟨C', hC', hC'false⟩ := hunsat
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC'
  obtain ⟨hDψ, hDdisj⟩ := Finset.mem_filter.mp hD
  have hsat' : (restrictLits ψ L).Sat (Sum.elim x y) := by
    rw [sat_restrictLits_iff_override ψ hL, override_eq_of_sat hαL]
    exact hsat
  obtain ⟨l, hl, hval⟩ := hsat' _ (Finset.mem_image.mpr ⟨D, hD, rfl⟩)
  have hlD : l ∈ D := (Finset.mem_filter.mp hl).1
  rcases l with ⟨i | r, pol⟩
  · exfalso
    exact hC'false (Sum.inl i, pol) hl hval
  · by_cases hr : r = q.1
    · have hpol : pol = !q.2 := by
        by_cases hp : pol = q.2
        · exfalso
          exact hC'false (Sum.inr r, pol) hl (by rw [hr, hp]; simp [y'])
        · cases pol <;> cases hq2 : q.2
          · exact absurd hq2.symm hp
          · rfl
          · rfl
          · exact absurd hq2.symm hp
      exact ⟨D, hDψ, hDdisj, by rw [← hr, ← hpol]; exact hlD⟩
    · exfalso
      exact hC'false (Sum.inr r, pol) hl (by simpa [y', Function.update_of_ne hr] using hval)

/-! ### Dropping deterministic and auxiliary coordinates -/

/-- Parity of `Fin.insertNth i val x` equals `val ^^ parity m x`. -/
private theorem parity_insertNth {m : ℕ} (i : Fin (m + 1)) (val : Bool) (x : BitString m) :
    parity (m + 1) (Fin.insertNth i val x) = (val ^^ parity m x) := by
  change parityOn Finset.univ (Fin.insertNth i val x) = (val ^^ parityOn Finset.univ x)
  simp only [parityOn_eq_sum, ← Bool.add_eq_xor]
  rw [Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Map `Fin (m + 1) → Fin m` retracting `i.succAbove` (defined when `1 ≤ m`). -/
private def retractFin {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) (k : Fin (m + 1)) : Fin m :=
  if h : k.val < i.val then ⟨k.val, by omega⟩
  else if h' : 0 < k.val then ⟨k.val - 1, by omega⟩
  else ⟨0, hm⟩

private theorem retractFin_succAbove {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) (k : Fin m) :
    retractFin hm i (i.succAbove k) = k := by
  ext
  by_cases hk : k.castSucc < i
  · have hlt : k.val < i.val := hk
    have hval : (i.succAbove k).val = k.val := by simp [Fin.succAbove, hk]
    dsimp only [retractFin]
    split_ifs <;> dsimp only <;> omega
  · have hik : i.val ≤ k.val := Nat.le_of_not_lt hk
    have hval : (i.succAbove k).val = k.val + 1 := by simp [Fin.succAbove, hk]
    dsimp only [retractFin]
    split_ifs <;> dsimp only <;> omega

/-- Drop deterministic variable `i : Fin (m + 1)` from a clause set `ψ`. -/
def dropDetCoord {m s : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) (ψ : ParityCS (m + 1) s) :
    ParityCS m s :=
  ψ.image fun C ↦ C.image fun l ↦
    match l.1 with
    | Sum.inl k => (Sum.inl (retractFin hm i k), l.2)
    | Sum.inr r => (Sum.inr r, l.2)

/-- `dropDetCoord` does not increase the clause count. -/
theorem card_dropDetCoord_le {m s : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1))
    (ψ : ParityCS (m + 1) s) : (dropDetCoord hm i ψ).card ≤ ψ.card :=
  Finset.card_image_le

private theorem sat_dropDetCoord_iff {m s : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) (val : Bool)
    {ψ : ParityCS (m + 1) s} (hno : ∀ C ∈ ψ, ∀ pol : Bool, (Sum.inl i, pol) ∉ C)
    (x : BitString m) (y : BitString s) :
    (dropDetCoord hm i ψ).Sat (Sum.elim x y) ↔
      ψ.Sat (Sum.elim (Fin.insertNth i val x) y) := by
  let f : Literal (Fin (m + 1) ⊕ Fin s) → Literal (Fin m ⊕ Fin s) := fun l ↦
    match l.1 with
    | Sum.inl k => (Sum.inl (retractFin hm i k), l.2)
    | Sum.inr r => (Sum.inr r, l.2)
  have heval_lit : ∀ {C : Finset (Literal (Fin (m + 1) ⊕ Fin s))}, C ∈ ψ →
      ∀ l ∈ C,
        (Sum.elim x y (f l).1 = (f l).2) ↔
        (Sum.elim (Fin.insertNth i val x) y l.1 = l.2) := by
    rintro C hC ⟨k | r, pol⟩ hl
    · have hne : k ≠ i := fun h ↦ hno C hC pol (h ▸ hl)
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hne
      simp [f, retractFin_succAbove, Fin.insertNth_apply_succAbove]
    · simp [f]
  constructor
  · intro h C hC
    obtain ⟨l', hl', hval⟩ := h _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
    obtain ⟨l, hlC, rfl⟩ := Finset.mem_image.mp hl'
    exact ⟨l, hlC, (heval_lit hC l hlC).1 hval⟩
  · intro h C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨l, hlC, hval⟩ := h C hC
    exact ⟨f l, Finset.mem_image.mpr ⟨l, hlC, rfl⟩, (heval_lit hC l hlC).2 hval⟩

/-- Restricting a consistent literal set `L` that fixes `(Sum.inl i, val)` plus forced auxiliary
literals, and then dropping `i`, produces a parity encoding on `m` variables. -/
theorem encodesParity_dropDet1_restrictLits {m s : ℕ} (hm : 1 ≤ m) {b : Bool}
    {ψ : ParityCS (m + 1) s} (hψ : EncodesParity (m + 1) s b ψ)
    (i : Fin (m + 1)) (val : Bool) (L : Finset (Literal (Fin (m + 1) ⊕ Fin s)))
    (hL : Consistent L) (hiL : (Sum.inl i, val) ∈ L)
    (hL_aux : ∀ l ∈ L, l = (Sum.inl i, val) ∨ ∃ r : Fin s, l.1 = Sum.inr r)
    (hforced : ∀ x : BitString (m + 1), ∀ y : BitString s,
      ψ.Sat (Sum.elim x y) → x i = val → ∀ l ∈ L, Sum.elim x y l.1 = l.2) :
    EncodesParity m s (b ^^ val) (dropDetCoord hm i (restrictLits ψ L)) := by
  have hno : ∀ C ∈ restrictLits ψ L, ∀ pol : Bool, (Sum.inl i, pol) ∉ C := by
    intro C hC pol
    have hboth := not_mem_of_mem_restrictLits hC hiL
    cases pol <;> cases val <;> simp_all [negLit]
  rw [encodesParity_iff]
  intro x
  constructor
  · intro hx
    have hpar : parity (m + 1) (Fin.insertNth i val x) = b := by
      rw [parity_insertNth, hx]
      cases b <;> cases val <;> decide
    obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ _).1 hpar
    have hsatL : ∀ l ∈ L, Sum.elim (Fin.insertNth i val x) y l.1 = l.2 :=
      hforced _ y hy (by simp [Fin.insertNth_apply_same])
    refine ⟨y, (sat_dropDetCoord_iff hm i val hno x y).2 ?_⟩
    rw [sat_restrictLits_iff_override ψ hL, override_eq_of_sat hsatL]
    exact hy
  · rintro ⟨y, hy⟩
    have h1 := (sat_dropDetCoord_iff hm i val hno x y).1 hy
    rw [sat_restrictLits_iff_override ψ hL] at h1
    let y' : BitString s := fun r ↦ override (Sum.elim (Fin.insertNth i val x) y) L (Sum.inr r)
    have hov : override (Sum.elim (Fin.insertNth i val x) y) L =
        Sum.elim (Fin.insertNth i val x) y' := by
      funext v
      rcases v with k | r
      · by_cases hki : k = i
        · subst hki
          simpa [Fin.insertNth_apply_same] using override_eq_of_mem _ hL hiL
        · have ht : (Sum.inl k, true) ∉ L := fun hm ↦ by
            rcases hL_aux _ hm with h | ⟨_, h⟩
            · exact hki (Sum.inl.inj (congrArg Prod.fst h))
            · cases h
          have hf : (Sum.inl k, false) ∉ L := fun hm ↦ by
            rcases hL_aux _ hm with h | ⟨_, h⟩
            · exact hki (Sum.inl.inj (congrArg Prod.fst h))
            · cases h
          exact override_eq_self_of_not_mem ht hf
      · rfl
    rw [hov] at h1
    have hpar := (encodesParity_iff.mp hψ _).2 ⟨y', h1⟩
    rw [parity_insertNth] at hpar
    cases hpx : parity m x <;> cases b <;> cases val <;> simp_all

/-- Restricting a consistent literal set `L` that fixes TWO distinct deterministic literals
`(Sum.inl i, vi)` and `(Sum.inl j, vj)` (`i ≠ j`) plus forced auxiliary literals, and then
dropping both `i` and `j`, produces a parity encoding on `m` variables (`1 ≤ m`). -/
theorem encodesParity_dropDet2_restrictLits {m s : ℕ} (hm : 1 ≤ m) {b : Bool}
    {ψ : ParityCS (m + 2) s} (hψ : EncodesParity (m + 2) s b ψ)
    {i j : Fin (m + 2)} (hij : i ≠ j) (vi vj : Bool)
    (L : Finset (Literal (Fin (m + 2) ⊕ Fin s)))
    (hL : Consistent L) (hiL : (Sum.inl i, vi) ∈ L) (hjL : (Sum.inl j, vj) ∈ L)
    (hL_aux : ∀ l ∈ L, l = (Sum.inl i, vi) ∨ l = (Sum.inl j, vj) ∨ ∃ r : Fin s, l.1 = Sum.inr r)
    (hforced : ∀ x : BitString (m + 2), ∀ y : BitString s,
      ψ.Sat (Sum.elim x y) → x i = vi → x j = vj → ∀ l ∈ L, Sum.elim x y l.1 = l.2) :
    ∃ (b' : Bool) (ψ' : ParityCS m s), EncodesParity m s b' ψ' ∧
      ψ'.card ≤ (restrictLits ψ L).card := by
  have hm1 : 1 ≤ m + 1 := by omega
  let j' : Fin (m + 1) := retractFin hm1 i j
  have hj_succ : i.succAbove j' = j := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    have : j' = k := by simp [j', ← hk, retractFin_succAbove]
    rw [this, hk]
  let ψ1 : ParityCS (m + 1) s := dropDetCoord hm1 i (restrictLits ψ L)
  let ψ2 : ParityCS m s := dropDetCoord hm j' ψ1
  have hno_i : ∀ C ∈ restrictLits ψ L, ∀ pol : Bool, (Sum.inl i, pol) ∉ C := by
    intro C hC pol
    have hboth := not_mem_of_mem_restrictLits hC hiL
    cases pol <;> cases vi <;> simp_all [negLit]
  have hno_j : ∀ C ∈ restrictLits ψ L, ∀ pol : Bool, (Sum.inl j, pol) ∉ C := by
    intro C hC pol
    have hboth := not_mem_of_mem_restrictLits hC hjL
    cases pol <;> cases vj <;> simp_all [negLit]
  have hno_j' : ∀ C ∈ ψ1, ∀ pol : Bool, (Sum.inl j', pol) ∉ C := by
    intro C hC pol hmem
    obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨⟨k | r, pol'⟩, hlC₀, heq⟩ := Finset.mem_image.mp hmem
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at heq
      obtain ⟨hret, hpol⟩ := heq
      subst hpol
      have hki : k ≠ i := fun h ↦ hno_i C₀ hC₀ pol' (h ▸ hlC₀)
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
      rw [retractFin_succAbove] at hret
      subst hret
      rw [hj_succ] at hlC₀
      exact hno_j C₀ hC₀ pol' hlC₀
    · simp at heq
  refine ⟨(b ^^ vi) ^^ vj, ψ2, encodesParity_iff.mpr fun x ↦ ?_,
    (card_dropDetCoord_le hm j' ψ1).trans (card_dropDetCoord_le hm1 i _)⟩
  let x1 : BitString (m + 1) := Fin.insertNth j' vj x
  let x2 : BitString (m + 2) := Fin.insertNth i vi x1
  have hx2i : x2 i = vi := by simp [x2, Fin.insertNth_apply_same]
  have hx2j : x2 j = vj := by
    rw [← hj_succ]
    simp [x2, x1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  have hpar2 : parity (m + 2) x2 = (vi ^^ (vj ^^ parity m x)) := by
    simp [x2, x1, parity_insertNth]
  constructor
  · intro hx
    have hpb : parity (m + 2) x2 = b := by
      rw [hpar2, hx]
      cases b <;> cases vi <;> cases vj <;> decide
    obtain ⟨y, hy⟩ := (encodesParity_iff.mp hψ x2).1 hpb
    have hsatL := hforced x2 y hy hx2i hx2j
    refine ⟨y, (sat_dropDetCoord_iff hm j' vj hno_j' x y).2
      ((sat_dropDetCoord_iff hm1 i vi hno_i x1 y).2 ?_)⟩
    rw [sat_restrictLits_iff_override ψ hL, override_eq_of_sat hsatL]
    exact hy
  · rintro ⟨y, hy⟩
    have h1 := (sat_dropDetCoord_iff hm1 i vi hno_i x1 y).1
      ((sat_dropDetCoord_iff hm j' vj hno_j' x y).1 hy)
    rw [sat_restrictLits_iff_override ψ hL] at h1
    let y' : BitString s := fun r ↦ override (Sum.elim x2 y) L (Sum.inr r)
    have hov : override (Sum.elim x2 y) L = Sum.elim x2 y' := by
      funext v
      rcases v with k | r
      · by_cases hki : k = i
        · subst hki; simpa [hx2i] using override_eq_of_mem _ hL hiL
        · by_cases hkj : k = j
          · subst hkj; simpa [hx2j] using override_eq_of_mem _ hL hjL
          · have ht : (Sum.inl k, true) ∉ L := fun hm ↦ by
              rcases hL_aux _ hm with h | h | ⟨_, h⟩
              · exact hki (Sum.inl.inj (congrArg Prod.fst h))
              · exact hkj (Sum.inl.inj (congrArg Prod.fst h))
              · cases h
            have hf : (Sum.inl k, false) ∉ L := fun hm ↦ by
              rcases hL_aux _ hm with h | h | ⟨_, h⟩
              · exact hki (Sum.inl.inj (congrArg Prod.fst h))
              · exact hkj (Sum.inl.inj (congrArg Prod.fst h))
              · cases h
            exact override_eq_self_of_not_mem ht hf
      · rfl
    rw [hov] at h1
    have hpb := (encodesParity_iff.mp hψ x2).2 ⟨y', h1⟩
    rw [hpar2] at hpb
    cases hpx : parity m x <;> cases b <;> cases vi <;> cases vj <;> simp_all

/-! ### Dropping an auxiliary coordinate and minimality invariants -/

/-- Drop auxiliary variable `r : Fin (t + 1)` from a clause set `ψ`. -/
private def dropAuxCoord {n t : ℕ} (r : Fin (t + 1)) (ψ : ParityCS n (t + 1)) : ParityCS n t :=
  ψ.image fun C ↦
    if ht : 1 ≤ t then
      C.image fun l ↦
        match l.1 with
        | Sum.inl k => (Sum.inl k, l.2)
        | Sum.inr u => (Sum.inr (retractFin ht r u), l.2)
    else
      C.filterMap (fun l ↦ match l.1 with
        | Sum.inl k => some (Sum.inl k, l.2)
        | Sum.inr _ => none)
        (by
          intro a b c ha hb
          rcases a with ⟨ka | ra, ba⟩ <;> rcases b with ⟨kb | rb, bb⟩ <;>
            simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at ha hb
          have heq := ha.trans hb.symm
          simp only [Prod.mk.injEq, Sum.inl.injEq] at heq
          exact Prod.ext (congrArg Sum.inl heq.1) heq.2)

private theorem card_dropAuxCoord_le {n t : ℕ} (r : Fin (t + 1)) (ψ : ParityCS n (t + 1)) :
    (dropAuxCoord r ψ).card ≤ ψ.card :=
  Finset.card_image_le

private theorem sat_dropAuxCoord_iff {n t : ℕ} (r : Fin (t + 1)) {ψ : ParityCS n (t + 1)}
    (hno : ∀ C ∈ ψ, ∀ pol : Bool, (Sum.inr r, pol) ∉ C)
    (x : BitString n) (y : BitString t) (val : Bool) :
    (dropAuxCoord r ψ).Sat (Sum.elim x y) ↔
      ψ.Sat (Sum.elim x (Fin.insertNth r val y)) := by
  by_cases ht : 1 ≤ t
  · let f : Literal (Fin n ⊕ Fin (t + 1)) → Literal (Fin n ⊕ Fin t) := fun l ↦
      match l.1 with
      | Sum.inl k => (Sum.inl k, l.2)
      | Sum.inr u => (Sum.inr (retractFin ht r u), l.2)
    have heval_lit : ∀ {C : Finset (Literal (Fin n ⊕ Fin (t + 1)))}, C ∈ ψ →
        ∀ l ∈ C,
          (Sum.elim x y (f l).1 = (f l).2) ↔
          (Sum.elim x (Fin.insertNth r val y) l.1 = l.2) := by
      rintro C hC ⟨k | u, pol⟩ hl
      · simp [f]
      · have hne : u ≠ r := fun h ↦ hno C hC pol (h ▸ hl)
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hne
        simp [f, retractFin_succAbove, Fin.insertNth_apply_succAbove]
    constructor
    · intro h C hC
      obtain ⟨l', hl', hval⟩ := h _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
      simp only [ht, ↓reduceDIte] at hl'
      obtain ⟨l, hlC, rfl⟩ := Finset.mem_image.mp hl'
      exact ⟨l, hlC, (heval_lit hC l hlC).1 hval⟩
    · intro h C' hC'
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
      simp only [ht, ↓reduceDIte]
      obtain ⟨l, hlC, hval⟩ := h C hC
      exact ⟨f l, Finset.mem_image.mpr ⟨l, hlC, rfl⟩, (heval_lit hC l hlC).2 hval⟩
  · have ht0 : t = 0 := by omega
    subst ht0
    constructor
    · intro h C hC
      obtain ⟨l', hl', hval⟩ := h _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
      simp only [ht, ↓reduceDIte, Finset.mem_filterMap] at hl'
      obtain ⟨⟨k | u, pol⟩, hlC, heq⟩ := hl'
      · simp only [Option.some.injEq] at heq
        subst heq
        exact ⟨(Sum.inl k, pol), hlC, hval⟩
      · simp at heq
    · intro h C' hC'
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
      simp only [ht, ↓reduceDIte]
      obtain ⟨⟨k | u, pol⟩, hlC, hval⟩ := h C hC
      · refine ⟨(Sum.inl k, pol), ?_, hval⟩
        rw [Finset.mem_filterMap]
        exact ⟨(Sum.inl k, pol), hlC, rfl⟩
      · exfalso
        have hur : u = r := Fin.ext (by omega)
        exact hno C hC pol (hur ▸ hlC)

/-- A parity encoding `(s, ψ)` is minimal for `(n, b)` if no encoding has strictly fewer clauses,
and among encodings with `ψ.card` clauses none has fewer auxiliary variables. -/
def IsMinimalEncoding (n s : ℕ) (b : Bool) (ψ : ParityCS n s) : Prop :=
  EncodesParity n s b ψ ∧
  ∀ (s' : ℕ) (ψ' : ParityCS n s'), EncodesParity n s' b ψ' →
    ψ.card ≤ ψ'.card ∧ (ψ'.card = ψ.card → s ≤ s')

/-- A minimal encoding encodes parity. -/
theorem IsMinimalEncoding.encodes {n s : ℕ} {b : Bool} {ψ : ParityCS n s}
    (hmin : IsMinimalEncoding n s b ψ) : EncodesParity n s b ψ :=
  hmin.1

/-- Existence of a minimal encoding for every `(n, b)` (given any parity encoding). -/
theorem exists_minimal_encoding {n s₀ : ℕ} {b : Bool} {ψ₀ : ParityCS n s₀}
    (hψ₀ : EncodesParity n s₀ b ψ₀) :
    ∃ (s : ℕ) (ψ : ParityCS n s), IsMinimalEncoding n s b ψ ∧ ψ.card ≤ ψ₀.card := by
  let P : ℕ → Prop := fun m ↦ ∃ (s : ℕ) (ψ : ParityCS n s), EncodesParity n s b ψ ∧ ψ.card = m
  have hP : ∃ m, P m := ⟨ψ₀.card, s₀, ψ₀, hψ₀, rfl⟩
  classical
  let m := Nat.find hP
  have hm : P m := Nat.find_spec hP
  have hm_le : m ≤ ψ₀.card := Nat.find_min' hP ⟨s₀, ψ₀, hψ₀, rfl⟩
  let Q : ℕ → Prop := fun s ↦ ∃ ψ : ParityCS n s, EncodesParity n s b ψ ∧ ψ.card = m
  have hQ : ∃ s, Q s := by
    obtain ⟨s, ψ, hψ, hcard⟩ := hm
    exact ⟨s, ψ, hψ, hcard⟩
  let s := Nat.find hQ
  obtain ⟨ψ, hψ, hcard⟩ := Nat.find_spec hQ
  refine ⟨s, ψ, ⟨hψ, fun s' ψ' hψ' ↦ ⟨?_, fun heq ↦ ?_⟩⟩, hcard.le.trans hm_le⟩
  · rw [hcard]
    exact Nat.find_min' hP ⟨s', ψ', hψ', rfl⟩
  · exact Nat.find_min' hQ ⟨ψ', hψ', heq.trans hcard⟩

/-- A minimal parity encoding has no tautological clauses. -/
theorem no_taut_of_minimal {n s : ℕ} {b : Bool} {ψ : ParityCS n s}
    (hmin : IsMinimalEncoding n s b ψ) : ∀ C ∈ ψ, ¬ IsTaut C := by
  intro C hC htaut
  have hdt : EncodesParity n s b (dropTaut ψ) := encodesParity_iff.mpr fun x ↦ by
    rw [encodesParity_iff.mp hmin.1 x]
    exact exists_congr fun y ↦ (sat_dropTaut_iff ψ (Sum.elim x y)).symm
  have hle := (hmin.2 s (dropTaut ψ) hdt).1
  have hlt : (dropTaut ψ).card < ψ.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ ψ, fun heq ↦ by
        have hmem : C ∈ dropTaut ψ := heq.symm ▸ hC
        exact (Finset.mem_filter.mp hmem).2 htaut⟩)
  omega

/-- Every auxiliary literal occurs at least twice in a minimal parity encoding. -/
theorem two_le_litCount_aux_of_minimal {n s : ℕ} {b : Bool} {ψ : ParityCS n s}
    (hmin : IsMinimalEncoding n s b ψ) (r : Fin s) (pol : Bool) :
    2 ≤ litCount ψ (Sum.inr r, pol) := by
  cases s with
  | zero => exact Fin.elim0 r
  | succ t =>
    by_contra hlt
    have hle1 : litCount ψ (Sum.inr r, pol) ≤ 1 := by omega
    by_cases h0 : litCount ψ (Sum.inr r, pol) = 0
    · -- Pure literal: fix `y r := !pol` and drop coordinate `r`.
      have hno_pos : ∀ C ∈ ψ, (Sum.inr r, pol) ∉ C := by
        intro C hC hmem
        have hpos : 0 < litCount ψ (Sum.inr r, pol) :=
          Finset.card_pos.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hmem⟩⟩
        omega
      let L : Finset (Literal (Fin n ⊕ Fin (t + 1))) := {(Sum.inr r, !pol)}
      have hL : Consistent L := consistent_iff.mpr fun l hl hnl ↦ by
        simp only [L, Finset.mem_singleton] at hl hnl
        subst hl; exact negLit_ne_self _ hnl
      let ψ₁ : ParityCS n (t + 1) := restrictLits ψ L
      have hno_r : ∀ C ∈ ψ₁, ∀ p : Bool, (Sum.inr r, p) ∉ C := by
        intro C hC p
        have hboth := not_mem_of_mem_restrictLits hC (Finset.mem_singleton_self _)
        cases p <;> cases pol <;> simp_all [negLit]
      let ψ₂ : ParityCS n t := dropAuxCoord r ψ₁
      have henc : EncodesParity n t b ψ₂ := encodesParity_iff.mpr fun x ↦ by
        rw [encodesParity_iff.mp hmin.1 x]
        constructor
        · rintro ⟨y, hy⟩
          let y' : BitString t := fun u ↦ y (r.succAbove u)
          refine ⟨y', (sat_dropAuxCoord_iff r hno_r x y' (!pol)).2 ?_⟩
          rw [sat_restrictLits_iff_override ψ hL]
          intro C hC
          obtain ⟨l, hlC, hval⟩ := hy C hC
          rcases l with ⟨k | u, p⟩
          · refine ⟨(Sum.inl k, p), hlC, ?_⟩
            have hov : override (Sum.elim x (Fin.insertNth r (!pol) y')) L (Sum.inl k) = x k :=
              override_eq_self_of_not_mem (by simp [L]) (by simp [L])
            exact hov.trans hval
          · by_cases hur : u = r
            · subst hur
              have hp : p = !pol := by cases p <;> cases pol <;> simp_all
              refine ⟨(Sum.inr u, p), hlC, ?_⟩
              rw [hp]
              exact override_eq_of_mem _ hL (Finset.mem_singleton_self _)
            · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hur
              refine ⟨(Sum.inr (r.succAbove u'), p), hlC, ?_⟩
              have ht : (Sum.inr (r.succAbove u'), true) ∉ L := by simp [L, hur]
              have hf : (Sum.inr (r.succAbove u'), false) ∉ L := by simp [L, hur]
              rw [override_eq_self_of_not_mem ht hf]
              simpa [y', Fin.insertNth_apply_succAbove] using hval
        · rintro ⟨y', hy'⟩
          have h1 := (sat_dropAuxCoord_iff r hno_r x y' (!pol)).1 hy'
          rw [sat_restrictLits_iff_override ψ hL] at h1
          refine ⟨Fin.insertNth r (!pol) y', ?_⟩
          have hov : override (Sum.elim x (Fin.insertNth r (!pol) y')) L =
              Sum.elim x (Fin.insertNth r (!pol) y') := by
            refine override_eq_of_sat fun l hl ↦ ?_
            simp only [L, Finset.mem_singleton] at hl
            subst hl
            simp [Fin.insertNth_apply_same]
          rwa [hov] at h1
      have hcard : ψ₂.card ≤ ψ.card := by
        have h1 := card_dropAuxCoord_le r ψ₁
        have h2 := card_restrictLits ψ L
        dsimp only [ψ₂, ψ₁] at h1 ⊢
        omega
      have hmin_res := hmin.2 t ψ₂ henc
      have heq : ψ₂.card = ψ.card := le_antisymm hcard hmin_res.1
      have hsle : t + 1 ≤ t := hmin_res.2 heq
      omega
    · -- 1-occurrence literal: resolve on `r`, strictly decreasing `ψ.card`.
      have h1 : litCount ψ (Sum.inr r, pol) = 1 := by omega
      obtain ⟨C₀, hC₀eq⟩ := Finset.card_eq_one.mp h1
      have hC₀_mem : C₀ ∈ ψ.filter fun C ↦ (Sum.inr r, pol) ∈ C := by
        rw [hC₀eq]; exact Finset.mem_singleton_self C₀
      obtain ⟨hC₀ψ, hC₀pos⟩ := Finset.mem_filter.mp hC₀_mem
      have hC₀_uniq : ∀ C ∈ ψ, (Sum.inr r, pol) ∈ C → C = C₀ := fun C hC hm ↦ by
        have : C ∈ ({C₀} : Finset _) := hC₀eq ▸ Finset.mem_filter.mpr ⟨hC, hm⟩
        exact Finset.mem_singleton.mp this
      have hC₀_nneg : (Sum.inr r, !pol) ∉ C₀ := fun hneg ↦
        no_taut_of_minimal hmin C₀ hC₀ψ (isTaut_iff.mpr ⟨(Sum.inr r, pol), hC₀pos, hneg⟩)
      let S_neither := ψ.filter fun D ↦ (Sum.inr r, pol) ∉ D ∧ (Sum.inr r, !pol) ∉ D
      let S_neg := ψ.filter fun D ↦ (Sum.inr r, !pol) ∈ D
      let ψ₁ : ParityCS n (t + 1) :=
        S_neither ∪ S_neg.image fun D ↦ (C₀.erase (Sum.inr r, pol)) ∪ (D.erase (Sum.inr r, !pol))
      have hno_r : ∀ C ∈ ψ₁, ∀ p : Bool, (Sum.inr r, p) ∉ C := by
        intro C hC p hmem
        rcases Finset.mem_union.mp hC with h1 | h2
        · obtain ⟨_, hnp, hnn⟩ := Finset.mem_filter.mp h1
          cases p <;> cases pol <;> simp_all
        · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h2
          have hDψ := (Finset.mem_filter.mp hD).1
          have hDneg := (Finset.mem_filter.mp hD).2
          have hDpos : (Sum.inr r, pol) ∉ D := fun hp ↦
            no_taut_of_minimal hmin D hDψ (isTaut_iff.mpr ⟨(Sum.inr r, pol), hp, hDneg⟩)
          rcases Finset.mem_union.mp hmem with ha | hb
          · obtain ⟨hne, hmemC₀⟩ := Finset.mem_erase.mp ha
            cases p <;> cases pol <;> simp_all
          · obtain ⟨hne, hmemD⟩ := Finset.mem_erase.mp hb
            cases p <;> cases pol <;> simp_all
      let ψ₂ : ParityCS n t := dropAuxCoord r ψ₁
      have henc : EncodesParity n t b ψ₂ := encodesParity_iff.mpr fun x ↦ by
        rw [encodesParity_iff.mp hmin.1 x]
        constructor
        · rintro ⟨y, hy⟩
          let y' : BitString t := fun u ↦ y (r.succAbove u)
          refine ⟨y', (sat_dropAuxCoord_iff r hno_r x y' (y r)).2 ?_⟩
          have hy_eq : Fin.insertNth r (y r) y' = y := by
            funext u
            by_cases hur : u = r
            · subst hur; simp [Fin.insertNth_apply_same]
            · obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hur
              simp [y', Fin.insertNth_apply_succAbove]
          rw [hy_eq]
          intro C hC
          rcases Finset.mem_union.mp hC with h1 | h2
          · exact hy C (Finset.mem_filter.mp h1).1
          · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h2
            by_cases hyr : y r = pol
            · obtain ⟨l, hlD, hval⟩ := hy D (Finset.mem_filter.mp hD).1
              have hne : l ≠ (Sum.inr r, !pol) := by
                rintro rfl; cases pol <;> simp_all
              exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hlD⟩), hval⟩
            · obtain ⟨l, hlC₀, hval⟩ := hy C₀ hC₀ψ
              have hne : l ≠ (Sum.inr r, pol) := by
                rintro rfl; exact hyr hval
              exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hlC₀⟩), hval⟩
        · rintro ⟨y', hy'⟩
          have h1 := (sat_dropAuxCoord_iff r hno_r x y' false).1 hy'
          by_cases hC₀sat : ∃ l ∈ C₀.erase (Sum.inr r, pol),
              Sum.elim x (Fin.insertNth r false y') l.1 = l.2
          · refine ⟨Fin.insertNth r (!pol) y', fun D hD ↦ ?_⟩
            by_cases hDneg : (Sum.inr r, !pol) ∈ D
            · exact ⟨(Sum.inr r, !pol), hDneg, by simp [Fin.insertNth_apply_same]⟩
            · by_cases hDpos : (Sum.inr r, pol) ∈ D
              · have hDeq : D = C₀ := hC₀_uniq D hD hDpos
                subst hDeq
                obtain ⟨l, hl, hval⟩ := hC₀sat
                obtain ⟨hne, hlC₀⟩ := Finset.mem_erase.mp hl
                refine ⟨l, hlC₀, ?_⟩
                rcases l with ⟨k | u, p⟩
                · exact hval
                · have hur : u ≠ r := by rintro rfl; cases p <;> cases pol <;> simp_all
                  obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hur
                  simpa [Fin.insertNth_apply_succAbove] using hval
              · obtain ⟨l, hlD, hval⟩ := h1 D
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hDpos, hDneg⟩))
                refine ⟨l, hlD, ?_⟩
                rcases l with ⟨k | u, p⟩
                · exact hval
                · have hur : u ≠ r := by rintro rfl; cases p <;> cases pol <;> simp_all
                  obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hur
                  simpa [Fin.insertNth_apply_succAbove] using hval
          · refine ⟨Fin.insertNth r pol y', fun D hD ↦ ?_⟩
            by_cases hDpos : (Sum.inr r, pol) ∈ D
            · exact ⟨(Sum.inr r, pol), hDpos, by simp [Fin.insertNth_apply_same]⟩
            · by_cases hDneg : (Sum.inr r, !pol) ∈ D
              · obtain ⟨l, hl, hval⟩ := h1 _
                  (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hDneg⟩, rfl⟩))
                rcases Finset.mem_union.mp hl with hl1 | hl2
                · exact absurd ⟨l, hl1, hval⟩ hC₀sat
                · obtain ⟨hne, hlD⟩ := Finset.mem_erase.mp hl2
                  refine ⟨l, hlD, ?_⟩
                  rcases l with ⟨k | u, p⟩
                  · exact hval
                  · have hur : u ≠ r := by rintro rfl; cases p <;> cases pol <;> simp_all
                    obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hur
                    simpa [Fin.insertNth_apply_succAbove] using hval
              · obtain ⟨l, hlD, hval⟩ := h1 D
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hDpos, hDneg⟩))
                refine ⟨l, hlD, ?_⟩
                rcases l with ⟨k | u, p⟩
                · exact hval
                · have hur : u ≠ r := by rintro rfl; cases p <;> cases pol <;> simp_all
                  obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hur
                  simpa [Fin.insertNth_apply_succAbove] using hval
      have hcard_lt : ψ₂.card < ψ.card := by
        have hdisj : Disjoint S_neither S_neg := Finset.disjoint_left.mpr fun D h1 h2 ↦
          (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
        have hsub : S_neither ∪ S_neg ⊆ ψ.erase C₀ := by
          intro D hD
          rcases Finset.mem_union.mp hD with h1 | h2
          · obtain ⟨hDψ, hnp, _⟩ := Finset.mem_filter.mp h1
            exact Finset.mem_erase.mpr ⟨fun heq ↦ hnp (heq ▸ hC₀pos), hDψ⟩
          · obtain ⟨hDψ, hnn⟩ := Finset.mem_filter.mp h2
            exact Finset.mem_erase.mpr ⟨fun heq ↦ hC₀_nneg (heq ▸ hnn), hDψ⟩
        have hle1 : ψ₁.card ≤ S_neither.card + S_neg.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
        have hle2 : S_neither.card + S_neg.card ≤ (ψ.erase C₀).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsub
        have hlt3 : (ψ.erase C₀).card < ψ.card := Finset.card_erase_lt_of_mem hC₀ψ
        exact (card_dropAuxCoord_le r ψ₁).trans_lt ((hle1.trans hle2).trans_lt hlt3)
      have hmin_res := (hmin.2 t ψ₂ henc).1
      omega

/-! ### Substituting an auxiliary literal by a deterministic literal -/

/-- Substitute `(Sum.inr r, pol)` with `(Sum.inl d.1, d.2)` across `ψ` and drop tautologies. -/
private def substAuxLit {m s : ℕ} (ψ : ParityCS m s) (r : Fin s) (pol : Bool)
    (d : Literal (Fin m)) : ParityCS m s :=
  dropTaut <| ψ.image fun C ↦ C.image fun l ↦
    if l.1 = Sum.inr r then
      (Sum.inl d.1, if l.2 == pol then d.2 else !d.2)
    else l

private theorem card_substAuxLit_lt {m s : ℕ} {ψ : ParityCS m s} {r : Fin s} {pol : Bool}
    {d : Literal (Fin m)} {C₀ : Finset (Literal (Fin m ⊕ Fin s))}
    (hC₀ : C₀ ∈ ψ) (hq : (Sum.inr r, pol) ∈ C₀) (hd : (Sum.inl d.1, !d.2) ∈ C₀) :
    (substAuxLit ψ r pol d).card + 1 ≤ ψ.card := by
  let σ : Literal (Fin m ⊕ Fin s) → Literal (Fin m ⊕ Fin s) := fun l ↦
    if l.1 = Sum.inr r then (Sum.inl d.1, if l.2 == pol then d.2 else !d.2) else l
  have hC₀_taut : IsTaut (C₀.image σ) :=
    isTaut_iff.mpr ⟨(Sum.inl d.1, d.2),
      Finset.mem_image.mpr ⟨(Sum.inr r, pol), hq, by simp [σ]⟩,
      Finset.mem_image.mpr ⟨(Sum.inl d.1, !d.2), hd, by simp [σ, negLit]⟩⟩
  have hsub : substAuxLit ψ r pol d ⊆ (ψ.erase C₀).image (fun C ↦ C.image σ) := by
    intro C' hC'
    obtain ⟨himg, hnt⟩ := Finset.mem_filter.mp hC'
    obtain ⟨C, hCψ, rfl⟩ := Finset.mem_image.mp himg
    have hne : C ≠ C₀ := fun heq ↦ hnt (heq ▸ hC₀_taut)
    exact Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr ⟨hne, hCψ⟩, rfl⟩
  have hle : (substAuxLit ψ r pol d).card ≤ (ψ.erase C₀).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_erase := Finset.card_erase_add_one hC₀
  omega

private theorem sat_substAuxLit_iff {m s : ℕ} (ψ : ParityCS m s) (r : Fin s) (pol : Bool)
    (d : Literal (Fin m)) (x : BitString m) (y : BitString s) :
    (substAuxLit ψ r pol d).Sat (Sum.elim x y) ↔
      ψ.Sat (Sum.elim x (Function.update y r
        (if pol then (x d.1 == d.2) else !(x d.1 == d.2)))) := by
  let σ : Literal (Fin m ⊕ Fin s) → Literal (Fin m ⊕ Fin s) := fun l ↦
    if l.1 = Sum.inr r then (Sum.inl d.1, if l.2 == pol then d.2 else !d.2) else l
  let v : Bool := if pol then (x d.1 == d.2) else !(x d.1 == d.2)
  have hlit : ∀ l : Literal (Fin m ⊕ Fin s),
      (Sum.elim x y (σ l).1 = (σ l).2) ↔ (Sum.elim x (Function.update y r v) l.1 = l.2) := by
    rintro ⟨k | u, b⟩
    · simp [σ]
    · by_cases hur : u = r
      · subst hur
        simp only [σ, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Function.update_self, v]
        cases b <;> cases pol <;> cases hd : d.2 <;> cases hx : x d.1 <;> simp
      · simp [σ, hur]
  rw [substAuxLit, sat_dropTaut_iff]
  constructor
  · intro h C hC
    obtain ⟨l', hl', hval⟩ := h _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
    obtain ⟨l, hlC, rfl⟩ := Finset.mem_image.mp hl'
    exact ⟨l, hlC, (hlit l).1 hval⟩
  · intro h C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨l, hlC, hval⟩ := h C hC
    exact ⟨σ l, Finset.mem_image.mpr ⟨l, hlC, rfl⟩, (hlit l).2 hval⟩

/-- Restricting `(Sum.inl j, vj)` (dropping `≥ 2` clauses), then substituting auxiliary literal `q`
with `(Sum.inl i, !vi)` when `q` is forced equal to `¬ l_i` on all satisfying assignments with
`x j = vj` and some surviving clause contains `{l_i, q}`, yields a parity encoding on `m` variables
with at least `3` fewer clauses. -/
theorem reduce_restrict_and_subst {m s : ℕ} (hm : 1 ≤ m) {b : Bool}
    {ψ : ParityCS (m + 1) s} (hψ : EncodesParity (m + 1) s b ψ)
    {i j : Fin (m + 1)} (hij : i ≠ j) (vi vj : Bool)
    (hdrop2 : 2 ≤ litCount ψ (Sum.inl j, vj))
    (q : Literal (Fin s))
    {C₂ : Finset (Literal (Fin (m + 1) ⊕ Fin s))}
    (hC₂ψ : C₂ ∈ ψ) (hC₂nj : (Sum.inl j, vj) ∉ C₂)
    (hC₂i : (Sum.inl i, vi) ∈ C₂) (hC₂q : (Sum.inr q.1, q.2) ∈ C₂)
    (hforced : ∀ x : BitString (m + 1), ∀ y : BitString s,
      ψ.Sat (Sum.elim x y) → x j = vj →
        y q.1 = (if q.2 then (x i == !vi) else !(x i == !vi))) :
    ∃ ψ' : ParityCS m s, EncodesParity m s (b ^^ vj) ψ' ∧ ψ'.card + 3 ≤ ψ.card := by
  let L : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := {(Sum.inl j, vj)}
  have hL : Consistent L := consistent_iff.mpr fun l hl hnl ↦ by
    simp only [L, Finset.mem_singleton] at hl hnl
    subst hl; exact negLit_ne_self _ hnl
  let ψ₁ : ParityCS (m + 1) s := restrictLits ψ L
  have hcard1 : ψ₁.card + 2 ≤ ψ.card := by
    have hc := card_restrictLits ψ L
    have hcnt : (ψ.filter fun C ↦ ∃ l ∈ L, l ∈ C).card = litCount ψ (Sum.inl j, vj) := by
      rw [litCount_eq]; congr 1; ext C; simp [L]
    dsimp only [ψ₁]
    omega
  have hψ₁_enc : EncodesParity m s (b ^^ vj) (dropDetCoord hm j ψ₁) :=
    encodesParity_dropDet1_restrictLits hm hψ j vj L hL (Finset.mem_singleton_self _)
      (fun l hl ↦ Or.inl (Finset.mem_singleton.mp hl))
      (fun x y _ hxj l hl ↦ by rw [Finset.mem_singleton.mp hl]; exact hxj)
  let i' : Fin m := retractFin hm j i
  have hi_succ : j.succAbove i' = i := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    have : i' = k := by simp [i', ← hk, retractFin_succAbove]
    rw [this, hk]
  let ψ₂ : ParityCS m s := dropDetCoord hm j ψ₁
  let ψ₃ : ParityCS m s := substAuxLit ψ₂ q.1 q.2 (i', !vi)
  have hno_j : ∀ C ∈ ψ₁, ∀ pol : Bool, (Sum.inl j, pol) ∉ C := by
    intro C hC pol
    have hboth := not_mem_of_mem_restrictLits hC (Finset.mem_singleton_self _)
    cases pol <;> cases vj <;> simp_all [negLit]
  let C₂' : Finset (Literal (Fin (m + 1) ⊕ Fin s)) := C₂.filter fun l ↦ negLit l ∉ L
  have hC₂'_mem : C₂' ∈ ψ₁ :=
    Finset.mem_image.mpr ⟨C₂, Finset.mem_filter.mpr ⟨hC₂ψ, by simp [L, hC₂nj]⟩, rfl⟩
  have hC₂'_i : (Sum.inl i, vi) ∈ C₂' := Finset.mem_filter.mpr ⟨hC₂i, by simp [L, negLit, hij]⟩
  have hC₂'_q : (Sum.inr q.1, q.2) ∈ C₂' := Finset.mem_filter.mpr ⟨hC₂q, by simp [L, negLit]⟩
  let C₂'' : Finset (Literal (Fin m ⊕ Fin s)) :=
    C₂'.image fun l ↦ match l.1 with
      | Sum.inl k => (Sum.inl (retractFin hm j k), l.2)
      | Sum.inr r => (Sum.inr r, l.2)
  have hC₂''_mem : C₂'' ∈ ψ₂ := Finset.mem_image.mpr ⟨C₂', hC₂'_mem, rfl⟩
  have hC₂''_i : (Sum.inl i', !!vi) ∈ C₂'' := by
    rw [Bool.not_not]
    exact Finset.mem_image.mpr ⟨(Sum.inl i, vi), hC₂'_i, rfl⟩
  have hC₂''_q : (Sum.inr q.1, q.2) ∈ C₂'' :=
    Finset.mem_image.mpr ⟨(Sum.inr q.1, q.2), hC₂'_q, rfl⟩
  have hcard3 : ψ₃.card + 1 ≤ ψ₂.card := card_substAuxLit_lt hC₂''_mem hC₂''_q hC₂''_i
  have hcard2 : ψ₂.card ≤ ψ₁.card := card_dropDetCoord_le hm j ψ₁
  refine ⟨ψ₃, encodesParity_iff.mpr fun x ↦ ?_, by omega⟩
  rw [encodesParity_iff.mp hψ₁_enc x]
  constructor
  · rintro ⟨y, hy⟩
    have hy1 := (sat_dropDetCoord_iff hm j vj hno_j x y).1 hy
    rw [sat_restrictLits_iff_override ψ hL] at hy1
    have hov : override (Sum.elim (Fin.insertNth j vj x) y) L =
        Sum.elim (Fin.insertNth j vj x) y :=
      override_eq_of_sat fun l hl ↦ by
        rw [Finset.mem_singleton.mp hl]; simp [Fin.insertNth_apply_same]
    rw [hov] at hy1
    have hyq := hforced (Fin.insertNth j vj x) y hy1 (by simp [Fin.insertNth_apply_same])
    have hxi : (Fin.insertNth j vj x : BitString (m + 1)) i = x i' := by
      rw [← hi_succ, Fin.insertNth_apply_succAbove]
    rw [hxi] at hyq
    refine ⟨y, (sat_substAuxLit_iff ψ₂ q.1 q.2 (i', !vi) x y).2 ?_⟩
    rwa [← hyq, Function.update_eq_self]
  · rintro ⟨y, hy⟩
    rw [sat_substAuxLit_iff] at hy
    exact ⟨_, hy⟩

end Papers.lipics_mfcs_2022_47

end
