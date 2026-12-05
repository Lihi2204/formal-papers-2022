module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Dołęga, Jonathan Novak, "Procesi's
   Conjecture on the Formanek-Weingarten Function is False", arXiv:2203.08714,
   https://arxiv.org/abs/2203.08714, DOI: https://doi.org/10.5802/crmath.391. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Nondecreasing Lexicographic Order on Partitions and Dictionary Successors

Combinatorial theory of nondecreasing-parts dictionary order on `d.Partition` for the disproof of
Procesi's monotonicity conjecture on the Formanek--Weingarten function:
1. **Ascending parts and constructors**: `ascParts`, `ascPartsEquiv`, `ofAscParts`, and values on
   `TauCeti.Nat.Partition.ones` and `Nat.Partition.indiscrete`.
2. **Dictionary order and Procesi's convention**: `DictLT`, `DictLE`, `ProcesiGT`, strict total
   order instances, and decidable boolean list comparators `lexLtBool` and `lexLeBool`.
3. **Extremal partitions and immediate dictionary successor**: extremal bounds `ones_dictLE` and
   `dictLE_indiscrete`, covering relation `IsDictSucc`, greedy tail `minAscTail`, linear-time
   successor `nextAscParts` and `dictSucc?`, and uniqueness `existsUnique_isDictSucc`.

## Main declarations

- `Papers.arxiv_2203_08714.ascParts`, `Papers.arxiv_2203_08714.ascPartsEquiv`,
  `Papers.arxiv_2203_08714.ofAscParts`.
- `Papers.arxiv_2203_08714.DictLT`, `Papers.arxiv_2203_08714.DictLE`,
  `Papers.arxiv_2203_08714.ProcesiGT`, `Papers.arxiv_2203_08714.lexLtBool`,
  `Papers.arxiv_2203_08714.lexLeBool`.
- `Papers.arxiv_2203_08714.IsDictSucc`, `Papers.arxiv_2203_08714.dictSucc?`,
  `Papers.arxiv_2203_08714.existsUnique_isDictSucc`.

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
-  and Section 2 dictionary convention (lines 197--212): `ascParts`,
  `DictLT`, `DictLE`, `ProcesiGT`.
- Section 3 dictionary successor $\alpha^+$ (line 305): `IsDictSucc`, `dictSucc?`,
  `existsUnique_isDictSucc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08714

/-! ### 1. Ascending parts representation and constructor -/

/-- The parts of a partition `α : d.Partition` sorted in nondecreasing (`≤`) order. -/
@[expose] def ascParts {d : ℕ} (α : d.Partition) : List ℕ := α.parts.sort (· ≤ ·)
/-- Defining formula for `ascParts`. -/
theorem ascParts_def {d : ℕ} (α : d.Partition) : ascParts α = α.parts.sort (· ≤ ·) := by rfl
@[simp, grind =] theorem coe_ascParts {d : ℕ} (α : d.Partition) :
    (ascParts α : Multiset ℕ) = α.parts := Multiset.sort_eq α.parts (· ≤ ·)
@[simp, grind =] theorem mem_ascParts {d : ℕ} {α : d.Partition} {x : ℕ} :
    x ∈ ascParts α ↔ x ∈ α.parts := Multiset.mem_sort (· ≤ ·)
@[simp] theorem ascParts_sorted {d : ℕ} (α : d.Partition) : (ascParts α).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort α.parts (· ≤ ·)
@[simp, grind =] theorem ascParts_sum {d : ℕ} (α : d.Partition) : (ascParts α).sum = d := by
  rw [← Multiset.sum_coe, coe_ascParts, α.parts_sum]
@[simp, grind =] theorem ascParts_length {d : ℕ} (α : d.Partition) :
    (ascParts α).length = α.parts.card := Multiset.length_sort (· ≤ ·)
/-- Every entry in `ascParts α` is strictly positive. -/
theorem pos_of_mem_ascParts {d : ℕ} {α : d.Partition} {x : ℕ} (hx : x ∈ ascParts α) : 0 < x :=
  α.parts_pos (mem_ascParts.mp hx)
/-- Two partitions of `d` with the same nondecreasing part list are equal. -/
theorem ascParts_injective {d : ℕ} : Function.Injective (ascParts (d := d)) :=
  fun α β h ↦ Nat.Partition.ext <| by rw [← coe_ascParts α, ← coe_ascParts β, h]
@[simp, grind =] theorem ascParts_inj {d : ℕ} {α β : d.Partition} :
    ascParts α = ascParts β ↔ α = β := ascParts_injective.eq_iff
@[simp] theorem ascParts_eq_nil_iff {d : ℕ} {α : d.Partition} : ascParts α = [] ↔ d = 0 := by
  refine ⟨fun h ↦ by rw [← ascParts_sum α, h, List.sum_nil], fun hd ↦ ?_⟩
  subst hd; rw [ascParts_def, Nat.Partition.partition_zero_parts, Multiset.sort_zero]

/-- Bundled equivalence between `d.Partition` and nondecreasing positive lists summing to `d`. -/
@[expose] def ascPartsEquiv (d : ℕ) :
    d.Partition ≃ {l : List ℕ // (∀ x ∈ l, 0 < x) ∧ l.sum = d ∧ l.Pairwise (· ≤ ·)} where
  toFun α := ⟨ascParts α, fun _ hx ↦ pos_of_mem_ascParts hx, ascParts_sum α, ascParts_sorted α⟩
  invFun s := ⟨s.1, fun hx ↦ s.2.1 _ (Multiset.mem_coe.mp hx), by rw [Multiset.sum_coe, s.2.2.1]⟩
  left_inv α := Nat.Partition.ext (coe_ascParts α)
  right_inv s := Subtype.ext <| by
    change Multiset.sort (s.1 : Multiset ℕ) (· ≤ ·) = s.1
    have hp : (Multiset.sort (s.1 : Multiset ℕ) (· ≤ ·)).Perm s.1 :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq (s := (s.1 : Multiset ℕ)) (· ≤ ·))
    exact hp.eq_of_pairwise' (Multiset.pairwise_sort (s.1 : Multiset ℕ) (· ≤ ·)) s.2.2.2

/-- Construct a partition of `d` from a nondecreasing list of positive integers summing to `d`. -/
@[expose] def ofAscParts (d : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = d)
    (hsort : l.Pairwise (· ≤ ·)) : d.Partition := (ascPartsEquiv d).symm ⟨l, hpos, hsum, hsort⟩
/-- Defining formula for `ofAscParts`. -/
theorem ofAscParts_def (d : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = d)
    (hsort : l.Pairwise (· ≤ ·)) :
    ofAscParts d l hpos hsum hsort = (ascPartsEquiv d).symm ⟨l, hpos, hsum, hsort⟩ := by rfl
@[simp, grind =] theorem ascParts_ofAscParts (d : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = d) (hsort : l.Pairwise (· ≤ ·)) :
    ascParts (ofAscParts d l hpos hsum hsort) = l :=
  congrArg Subtype.val ((ascPartsEquiv d).apply_symm_apply ⟨l, hpos, hsum, hsort⟩)
@[simp, grind =] theorem parts_ofAscParts (d : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = d) (hsort : l.Pairwise (· ≤ ·)) :
    (ofAscParts d l hpos hsum hsort).parts = l := by rfl
/-- The part count of `ofAscParts d l ...` equals `l.length`. -/
@[grind =] theorem card_parts_ofAscParts (d : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum = d) (hsort : l.Pairwise (· ≤ ·)) :
    (ofAscParts d l hpos hsum hsort).parts.card = l.length := by
  rw [parts_ofAscParts, Multiset.coe_card]
@[simp] theorem ofAscParts_ascParts {d : ℕ} (α : d.Partition) :
    ofAscParts d (ascParts α) (fun _ hx ↦ pos_of_mem_ascParts hx) (ascParts_sum α)
      (ascParts_sorted α) = α := (ascPartsEquiv d).symm_apply_apply α
@[simp, grind =] theorem ascParts_ones (d : ℕ) :
    ascParts (TauCeti.Nat.Partition.ones d) = List.replicate d 1 := by
  have heq : TauCeti.Nat.Partition.ones d = ofAscParts d (List.replicate d 1)
      (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact zero_lt_one) (by simp)
      (List.pairwise_replicate.mpr (Or.inr (le_refl 1))) :=
    Nat.Partition.ext (by rw [TauCeti.Nat.Partition.ones_parts, parts_ofAscParts,
      Multiset.coe_replicate])
  rw [heq, ascParts_ofAscParts]
@[simp, grind =] theorem ascParts_indiscrete {d : ℕ} (hd : d ≠ 0) :
    ascParts (Nat.Partition.indiscrete d) = [d] := by
  rw [ascParts_def, Nat.Partition.indiscrete_parts hd, Multiset.sort_singleton]

/-! ### 2. Dictionary order and Procesi's lexicographic convention -/

/-- Strict dictionary order on `d.Partition`: `List.Lex (· < ·) (ascParts α) (ascParts β)`. -/
def DictLT {d : ℕ} (α β : d.Partition) : Prop := List.Lex (· < ·) (ascParts α) (ascParts β)
/-- Defining equivalence for `DictLT`. -/
theorem dictLT_def {d : ℕ} (α β : d.Partition) :
    DictLT α β ↔ List.Lex (· < ·) (ascParts α) (ascParts β) := by rfl
/-- Weak dictionary order on `d.Partition`: equality or `DictLT`. -/
def DictLE {d : ℕ} (α β : d.Partition) : Prop := α = β ∨ DictLT α β
/-- Defining equivalence for `DictLE`. -/
theorem dictLE_def {d : ℕ} (α β : d.Partition) : DictLE α β ↔ α = β ∨ DictLT α β := by rfl
/-- Procesi's lexicographic relation `α > β` on `d.Partition`: `α` precedes `β` in the dictionary
listing of nondecreasing positive-integer sequences, i.e., `DictLT α β`. -/
def ProcesiGT {d : ℕ} (α β : d.Partition) : Prop := DictLT α β
/-- Defining equivalence for `ProcesiGT`. -/
theorem procesiGT_def {d : ℕ} (α β : d.Partition) : ProcesiGT α β ↔ DictLT α β := by rfl
@[simp, grind =] theorem procesiGT_iff_dictLT {d : ℕ} {α β : d.Partition} :
    ProcesiGT α β ↔ DictLT α β := by rfl

/-- Decidability of `DictLT`. -/
scoped instance instDecidableRelDictLT {d : ℕ} : DecidableRel (DictLT (d := d)) :=
  fun α β ↦ decidable_of_iff (List.Lex (· < ·) (ascParts α) (ascParts β)) (dictLT_def α β).symm
/-- Decidability of `DictLE`. -/
scoped instance instDecidableRelDictLE {d : ℕ} : DecidableRel (DictLE (d := d)) :=
  fun α β ↦ decidable_of_iff (α = β ∨ DictLT α β) (dictLE_def α β).symm
/-- Decidability of `ProcesiGT`. -/
scoped instance instDecidableRelProcesiGT {d : ℕ} : DecidableRel (ProcesiGT (d := d)) :=
  fun α β ↦ decidable_of_iff (DictLT α β) (procesiGT_def α β).symm

private theorem dictLT_iff_ascParts_lt {d : ℕ} {α β : d.Partition} :
    DictLT α β ↔ ascParts α < ascParts β := Iff.rfl
private theorem dictLE_iff_ascParts_le {d : ℕ} {α β : d.Partition} :
    DictLE α β ↔ ascParts α ≤ ascParts β := by
  rw [dictLE_def, le_iff_eq_or_lt, ascParts_inj, dictLT_iff_ascParts_lt]

@[simp] theorem dictLT_irrefl {d : ℕ} (α : d.Partition) : ¬ DictLT α α := by
  rw [dictLT_iff_ascParts_lt]; exact lt_irrefl _
/-- Strictly dictionary-ordered partitions are distinct. -/
theorem DictLT.ne {d : ℕ} {α β : d.Partition} (h : DictLT α β) : α ≠ β :=
  fun heq ↦ dictLT_irrefl α (heq ▸ h)
/-- `DictLT` is asymmetric. -/
theorem DictLT.asymm {d : ℕ} {α β : d.Partition} (h : DictLT α β) : ¬ DictLT β α := by
  rw [dictLT_iff_ascParts_lt] at h ⊢; exact lt_asymm h
/-- `DictLT` is transitive. -/
theorem DictLT.trans {d : ℕ} {α β γ : d.Partition} (h₁ : DictLT α β) (h₂ : DictLT β γ) :
    DictLT α γ := by rw [dictLT_iff_ascParts_lt] at h₁ h₂ ⊢; exact lt_trans h₁ h₂
/-- Trichotomy of `DictLT` on `d.Partition`. -/
theorem dictLT_trichotomy {d : ℕ} (α β : d.Partition) : DictLT α β ∨ α = β ∨ DictLT β α := by
  rcases lt_trichotomy (ascParts α) (ascParts β) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (ascParts_injective h))
  · exact Or.inr (Or.inr h)
/-- `DictLT` is a strict total order on `d.Partition`. -/
scoped instance instIsStrictTotalOrderDictLT {d : ℕ} :
    IsStrictTotalOrder d.Partition DictLT where
  trichotomous α β hab hba := ((dictLT_trichotomy α β).resolve_left hab).resolve_right hba
  irrefl := dictLT_irrefl
  trans _ _ _ := DictLT.trans

@[simp, refl] theorem dictLE_refl {d : ℕ} (α : d.Partition) : DictLE α α := Or.inl rfl
/-- `DictLT` implies `DictLE`. -/
theorem DictLT.dictLE {d : ℕ} {α β : d.Partition} (h : DictLT α β) : DictLE α β := Or.inr h
/-- `DictLE` is transitive. -/
theorem DictLE.trans {d : ℕ} {α β γ : d.Partition} (h₁ : DictLE α β) (h₂ : DictLE β γ) :
    DictLE α γ :=
  dictLE_iff_ascParts_le.mpr ((dictLE_iff_ascParts_le.mp h₁).trans (dictLE_iff_ascParts_le.mp h₂))
/-- `DictLE` is antisymmetric. -/
theorem DictLE.antisymm {d : ℕ} {α β : d.Partition} (h₁ : DictLE α β) (h₂ : DictLE β α) :
    α = β :=
  ascParts_injective (le_antisymm (dictLE_iff_ascParts_le.mp h₁) (dictLE_iff_ascParts_le.mp h₂))
/-- `DictLE` is total on `d.Partition`. -/
theorem dictLE_total {d : ℕ} (α β : d.Partition) : DictLE α β ∨ DictLE β α :=
  (le_total (ascParts α) (ascParts β)).imp dictLE_iff_ascParts_le.mpr dictLE_iff_ascParts_le.mpr
@[simp] theorem not_dictLT {d : ℕ} {α β : d.Partition} : ¬ DictLT α β ↔ DictLE β α := by
  rw [dictLT_iff_ascParts_lt, dictLE_iff_ascParts_le, not_lt]
@[simp] theorem not_dictLE {d : ℕ} {α β : d.Partition} : ¬ DictLE α β ↔ DictLT β α := by
  rw [dictLT_iff_ascParts_lt, dictLE_iff_ascParts_le, not_le]
theorem dictLT_iff_dictLE_and_ne {d : ℕ} {α β : d.Partition} :
    DictLT α β ↔ DictLE α β ∧ α ≠ β := by
  rw [dictLT_iff_ascParts_lt, dictLE_iff_ascParts_le, lt_iff_le_and_ne, ne_eq, ascParts_inj]

/-- Executable boolean dictionary strict comparison on `List ℕ`. -/
@[expose] def lexLtBool : List ℕ → List ℕ → Bool
  | [], [] | _ :: _, [] => false
  | [], _ :: _ => true
  | a :: xs, b :: ys =>
    if Nat.blt a b then true else if Nat.beq a b then lexLtBool xs ys else false
/-- Executable boolean dictionary weak comparison on `List ℕ`. -/
@[expose] def lexLeBool (xs ys : List ℕ) : Bool := xs == ys || lexLtBool xs ys

theorem lexLtBool_eq_true_iff :
    ∀ {xs ys : List ℕ}, lexLtBool xs ys = true ↔ List.Lex (· < ·) xs ys
  | [], [] => by simp [lexLtBool]
  | [], _ :: _ => by simp [lexLtBool]
  | _ :: _, [] => by simp only [lexLtBool, Bool.false_eq_true, false_iff]; rintro ⟨⟩
  | a :: xs, b :: ys => by
    simp only [lexLtBool, Nat.blt_eq, Nat.beq_eq]
    split_ifs with hab heq
    · exact ⟨fun _ ↦ List.Lex.rel hab, fun _ ↦ rfl⟩
    · subst heq; rw [lexLtBool_eq_true_iff, List.lex_cons_iff]
    · refine ⟨by simp, fun hlex ↦ ?_⟩
      cases hlex with | rel h => exact absurd h hab | cons _ => exact absurd rfl heq
theorem lexLtBool_ascParts_eq_decide {d : ℕ} (α β : d.Partition) :
    lexLtBool (ascParts α) (ascParts β) = decide (DictLT α β) :=
  Bool.eq_iff_iff.mpr (lexLtBool_eq_true_iff.trans decide_eq_true_iff.symm)
theorem lexLeBool_ascParts_eq_decide {d : ℕ} (α β : d.Partition) :
    lexLeBool (ascParts α) (ascParts β) = decide (DictLE α β) := by
  rw [lexLeBool, Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, lexLtBool_eq_true_iff,
    ascParts_inj, ← dictLT_def, ← dictLE_def, decide_eq_true_iff]

/-! ### 3. Extremal partitions and immediate dictionary successor -/

/-- Fuel-bounded greedy builder for the smallest nondecreasing list summing to `s` (`≥ m`). -/
@[expose] def minAscTailGo : ℕ → ℕ → ℕ → List ℕ
  | 0, s, _ => [s]
  | fuel + 1, s, m => if Nat.blt s (m + m) then [s] else m :: minAscTailGo fuel (s - m) m
/-- Lexicographically smallest nondecreasing list summing to `s` with parts at least `m`. -/
@[expose] def minAscTail (s m : ℕ) : List ℕ := minAscTailGo s s m
/-- Defining formula for `minAscTail`. -/
theorem minAscTail_def (s m : ℕ) : minAscTail s m = minAscTailGo s s m := by rfl

private theorem minAscTailGo_spec :
    ∀ {fuel s m : ℕ}, 1 ≤ m → m ≤ s → s ≤ fuel →
      (∀ x ∈ minAscTailGo fuel s m, m ≤ x) ∧ (minAscTailGo fuel s m).sum = s ∧
        (minAscTailGo fuel s m).Pairwise (· ≤ ·) ∧
        ∀ {l : List ℕ}, (∀ x ∈ l, m ≤ x) → l.sum = s → l.Pairwise (· ≤ ·) →
          minAscTailGo fuel s m ≤ l
  | 0, _, _, hm, hms, hf => by omega
  | fuel + 1, s, m, hm, hms, hf => by
    simp only [minAscTailGo, Nat.blt_eq]
    split_ifs with h2
    · refine ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hms, by simp,
        List.pairwise_singleton _ _, fun {l} hl_ge hl_sum _ ↦ ?_⟩
      rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
      · simp only [List.sum_nil] at hl_sum; omega
      · simp only [List.sum_singleton] at hl_sum; rw [hl_sum]
      · have := hl_ge a List.mem_cons_self
        have := hl_ge b (List.mem_cons_of_mem a List.mem_cons_self)
        simp only [List.sum_cons] at hl_sum; omega
    · have ih := minAscTailGo_spec (fuel := fuel) (s := s - m) (m := m) hm (by omega) (by omega)
      refine ⟨fun x hx ↦ ?_, by simp [ih.2.1]; omega, List.pairwise_cons.mpr ⟨ih.1, ih.2.2.1⟩, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxt; exacts [le_rfl, ih.1 x hxt]
      · intro l hl_ge hl_sum hl_sort
        rcases l with _ | ⟨a, t⟩
        · simp only [List.sum_nil] at hl_sum; omega
        · rcases lt_or_eq_of_le (hl_ge a List.mem_cons_self) with hlt | rfl
          · exact le_of_lt (List.Lex.rel hlt)
          · rw [List.pairwise_cons] at hl_sort; simp only [List.sum_cons] at hl_sum
            exact List.cons_le_cons m (ih.2.2.2 hl_sort.1 (by omega) hl_sort.2)

/-- Validity and lexicographic minimality of `minAscTail s m` for `1 ≤ m ≤ s`. -/
theorem minAscTail_spec {s m : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) :
    (∀ x ∈ minAscTail s m, m ≤ x) ∧ (minAscTail s m).sum = s ∧
      (minAscTail s m).Pairwise (· ≤ ·) ∧
      ∀ {l : List ℕ}, (∀ x ∈ l, m ≤ x) → l.sum = s → l.Pairwise (· ≤ ·) → minAscTail s m ≤ l :=
  minAscTailGo_spec hm hms le_rfl

private theorem replicate_one_le_of_sum :
    ∀ {d : ℕ} {l : List ℕ}, (∀ x ∈ l, 0 < x) → l.sum = d → List.replicate d 1 ≤ l
  | 0, [], _, _ => le_rfl
  | 0, _ :: _, _, _ => le_of_lt List.Lex.nil
  | _ + 1, [], _, hsum => by simp at hsum
  | d + 1, a :: t, hpos, hsum => by
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    rcases lt_or_eq_of_le ha with hlt | rfl
    · exact le_of_lt (List.Lex.rel hlt)
    · simp only [List.replicate_succ, List.sum_cons] at hsum ⊢
      exact List.cons_le_cons 1 (replicate_one_le_of_sum
        (fun x hx ↦ hpos x (List.mem_cons_of_mem 1 hx)) (by omega))

/-- `(1^d)` (`TauCeti.Nat.Partition.ones d`) is the `DictLE`-minimum of `d.Partition`. -/
theorem ones_dictLE {d : ℕ} (α : d.Partition) : DictLE (TauCeti.Nat.Partition.ones d) α := by
  rw [dictLE_iff_ascParts_le, ascParts_ones]
  exact replicate_one_le_of_sum (fun _ hx ↦ pos_of_mem_ascParts hx) (ascParts_sum α)
@[simp] theorem dictLE_ones_iff {d : ℕ} {α : d.Partition} :
    DictLE α (TauCeti.Nat.Partition.ones d) ↔ α = TauCeti.Nat.Partition.ones d :=
  ⟨fun h ↦ h.antisymm (ones_dictLE α), fun h ↦ h ▸ dictLE_refl _⟩

private theorem lex_le_singleton_of_sum {s : ℕ} {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = s) (hs : 0 < s) : l ≤ [s] := by
  rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
  · simp only [List.sum_nil] at hsum; omega
  · simp only [List.sum_singleton] at hsum; rw [hsum]
  · have := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
    simp only [List.sum_cons] at hsum; exact le_of_lt (List.Lex.rel (by omega))

/-- `(d)` (`Nat.Partition.indiscrete d`) is the `DictLE`-maximum of `d.Partition`. -/
theorem dictLE_indiscrete {d : ℕ} (α : d.Partition) : DictLE α (Nat.Partition.indiscrete d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Or.inl (Subsingleton.elim _ _)
  · rw [dictLE_iff_ascParts_le, ascParts_indiscrete hd.ne']
    exact lex_le_singleton_of_sum (fun _ hx ↦ pos_of_mem_ascParts hx) (ascParts_sum α) hd
@[simp] theorem indiscrete_dictLE_iff {d : ℕ} {α : d.Partition} :
    DictLE (Nat.Partition.indiscrete d) α ↔ α = Nat.Partition.indiscrete d :=
  ⟨fun h ↦ (dictLE_indiscrete α).antisymm h, fun h ↦ h ▸ dictLE_refl _⟩

/-- Covering relation in dictionary order (`α^+`): `DictLT α β` with no `γ` strictly between. -/
def IsDictSucc {d : ℕ} (α β : d.Partition) : Prop :=
  DictLT α β ∧ ∀ γ : d.Partition, ¬ (DictLT α γ ∧ DictLT γ β)
/-- Defining equivalence for `IsDictSucc`. -/
theorem isDictSucc_def {d : ℕ} (α β : d.Partition) :
    IsDictSucc α β ↔ DictLT α β ∧ ∀ γ : d.Partition, ¬ (DictLT α γ ∧ DictLT γ β) := by rfl
/-- Immediate dictionary successor implies strict dictionary order `DictLT α β`. -/
theorem IsDictSucc.dictLT {d : ℕ} {α β : d.Partition} (h : IsDictSucc α β) : DictLT α β := h.1
/-- No partition lies strictly between an immediate dictionary successor pair. -/
theorem IsDictSucc.not_between {d : ℕ} {α β γ : d.Partition} (h : IsDictSucc α β) :
    ¬ (DictLT α γ ∧ DictLT γ β) := h.2 γ

/-- Linear-time dictionary successor on nondecreasing part lists (`none` when length `≤ 1`). -/
@[expose] def nextAscParts : List ℕ → Option (List ℕ)
  | [] | [_] => none
  | [x, y] => some (minAscTail (x + y) (x + 1))
  | a :: b :: c :: rest => (nextAscParts (b :: c :: rest)).map (a :: ·)

private theorem nextAscParts_spec :
    ∀ {l : List ℕ} {m : ℕ}, (∀ z ∈ l, m ≤ z) → 1 ≤ m → l.Pairwise (· ≤ ·) →
      ∀ {u : List ℕ}, nextAscParts l = some u →
        (∀ z ∈ u, m ≤ z) ∧ u.sum = l.sum ∧ u.Pairwise (· ≤ ·) ∧ l < u ∧
          ∀ {w : List ℕ}, (∀ z ∈ w, 1 ≤ z) → w.sum = l.sum → w.Pairwise (· ≤ ·) → l < w → u ≤ w
  | [], _, _, _, _, _, h | [_], _, _, _, _, _, h => by simp [nextAscParts] at h
  | [x, y], m, hge, hm, _, u, h => by
    simp only [nextAscParts, Option.some.injEq] at h; subst h
    have hx : m ≤ x := hge x List.mem_cons_self
    have hy : m ≤ y := hge y (List.mem_cons_of_mem x List.mem_cons_self)
    have hv := minAscTail_spec (by omega : 1 ≤ x + 1) (by omega : x + 1 ≤ x + y)
    refine ⟨fun z hz ↦ le_trans (by omega) (hv.1 z hz), by simp [hv.2.1], hv.2.2.1, ?_, ?_⟩
    · cases hm_eq : minAscTail (x + y) (x + 1) with
      | nil => have hs := hv.2.1; rw [hm_eq, List.sum_nil] at hs; omega
      | cons z _ => have := hv.1 z (hm_eq ▸ List.mem_cons_self); exact List.Lex.rel (by omega)
    · intro w hw_pos hw_sum hw_sort hlw
      simp only [List.sum_cons, List.sum_nil, add_zero] at hw_sum
      cases w with
      | nil => cases hlw
      | cons a ws =>
        cases hlw with
        | rel hlt =>
          rw [List.pairwise_cons] at hw_sort
          refine hv.2.2.2 (fun z hz ↦ ?_) hw_sum (List.pairwise_cons.mpr hw_sort)
          rcases List.mem_cons.mp hz with rfl | hzs
          · omega
          · exact le_trans (by omega) (hw_sort.1 z hzs)
        | cons hws_lt =>
          simp only [List.sum_cons] at hw_sum
          exact absurd hws_lt (not_lt_of_ge (lex_le_singleton_of_sum
            (fun z hz ↦ hw_pos z (List.mem_cons_of_mem x hz)) (by omega) (by omega)))
  | a :: b :: c :: rest, m, hge, hm, hsort, u, h => by
    simp only [nextAscParts, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    rw [List.pairwise_cons] at hsort
    have ha : m ≤ a := hge a List.mem_cons_self
    have ih := nextAscParts_spec hsort.1 (by omega : 1 ≤ a) hsort.2 hu'
    refine ⟨fun z hz ↦ ?_, by simp [ih.2.1], List.pairwise_cons.mpr ⟨ih.1, ih.2.2.1⟩,
      List.Lex.cons ih.2.2.2.1, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hzu'; exacts [ha, le_trans ha (ih.1 z hzu')]
    · intro w hw_pos hw_sum hw_sort hlw
      cases w with
      | nil => cases hlw
      | cons a' ws =>
        cases hlw with
        | rel hlt => exact le_of_lt (List.Lex.rel hlt)
        | cons hrest =>
          have hws_sum : ws.sum = (b :: c :: rest).sum := by
            simpa only [List.sum_cons, add_right_inj] using hw_sum
          rw [List.pairwise_cons] at hw_sort
          exact List.cons_le_cons a
            (ih.2.2.2.2 (fun z hz ↦ hw_pos z (List.mem_cons_of_mem a hz)) hws_sum hw_sort.2 hrest)

/-- When `nextAscParts (ascParts α) = some l`, `l` is a valid nondecreasing part list of `d`. -/
theorem nextAscParts_valid {d : ℕ} (α : d.Partition) {l : List ℕ}
    (h : nextAscParts (ascParts α) = some l) :
    (∀ x ∈ l, 0 < x) ∧ l.sum = d ∧ l.Pairwise (· ≤ ·) := by
  have hs := nextAscParts_spec (m := 1) (fun _ hx ↦ pos_of_mem_ascParts hx) le_rfl
    (ascParts_sorted α) h
  exact ⟨hs.1, hs.2.1.trans (ascParts_sum α), hs.2.2.1⟩

/-- Computable immediate dictionary successor of `α` (`none` iff `α = indiscrete d`). -/
@[expose] def dictSucc? {d : ℕ} (α : d.Partition) : Option d.Partition :=
  (nextAscParts (ascParts α)).pmap
    (fun l hl ↦ ofAscParts d l (nextAscParts_valid α hl).1
      (nextAscParts_valid α hl).2.1 (nextAscParts_valid α hl).2.2) (fun _ h ↦ h)
/-- Defining formula for `dictSucc?`. -/
theorem dictSucc?_def {d : ℕ} (α : d.Partition) :
    dictSucc? α = (nextAscParts (ascParts α)).pmap
      (fun l hl ↦ ofAscParts d l (nextAscParts_valid α hl).1
        (nextAscParts_valid α hl).2.1 (nextAscParts_valid α hl).2.2) (fun _ h ↦ h) := by rfl

private theorem option_map_pmap_self {α β : Type*} (o : Option α) {P : α → Prop}
    (f : (a : α) → P a → β) (g : β → α) (hP : ∀ a, o = some a → P a)
    (hfg : ∀ a ha, g (f a ha) = a) : (o.pmap f hP).map g = o := by cases o <;> simp [hfg]
@[simp] theorem map_ascParts_dictSucc? {d : ℕ} (α : d.Partition) :
    (dictSucc? α).map ascParts = nextAscParts (ascParts α) :=
  option_map_pmap_self (nextAscParts (ascParts α)) _ ascParts _ fun _ _ ↦ ascParts_ofAscParts ..
theorem dictSucc?_eq_some_iff {d : ℕ} {α β : d.Partition} :
    dictSucc? α = some β ↔ nextAscParts (ascParts α) = some (ascParts β) := by
  rw [← map_ascParts_dictSucc?, Option.map_eq_some_iff]; simp [ascParts_inj]

private theorem nextAscParts_eq_none_iff (l : List ℕ) : nextAscParts l = none ↔ l.length ≤ 1 := by
  match l with
  | [] | [_] | [_, _] => simp [nextAscParts]
  | a :: b :: c :: rest =>
    rw [nextAscParts, Option.map_eq_none_iff, nextAscParts_eq_none_iff (b :: c :: rest)]
    simp only [List.length_cons]; omega

@[simp] theorem dictSucc?_eq_none_iff {d : ℕ} {α : d.Partition} :
    dictSucc? α = none ↔ α = Nat.Partition.indiscrete d := by
  rw [← Option.map_eq_none_iff (f := ascParts), map_ascParts_dictSucc?, nextAscParts_eq_none_iff]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim α (Nat.Partition.indiscrete 0)]
  · refine ⟨fun hlen ↦ ?_, fun h ↦ by rw [h, ascParts_indiscrete hd.ne']; simp⟩
    rcases hl : ascParts α with _ | ⟨a, _ | ⟨b, _⟩⟩
    · have := ascParts_eq_nil_iff.mp hl; omega
    · have hsum := ascParts_sum α; rw [hl, List.sum_singleton] at hsum; subst hsum
      exact ascParts_injective (by rw [hl, ascParts_indiscrete hd.ne'])
    · rw [hl] at hlen; simp at hlen

/-- If `dictSucc? α = some β`, then `β` is an immediate dictionary successor of `α`. -/
theorem isDictSucc_of_dictSucc?_eq_some {d : ℕ} {α β : d.Partition}
    (h : dictSucc? α = some β) : IsDictSucc α β := by
  have hs := nextAscParts_spec (m := 1) (fun _ hx ↦ pos_of_mem_ascParts hx) le_rfl
    (ascParts_sorted α) (dictSucc?_eq_some_iff.mp h)
  refine ⟨hs.2.2.2.1, fun γ ⟨hαγ, hγβ⟩ ↦ ?_⟩
  rw [dictLT_iff_ascParts_lt] at hαγ hγβ
  exact not_lt_of_ge (hs.2.2.2.2 (fun _ hx ↦ pos_of_mem_ascParts hx)
    ((ascParts_sum γ).trans (ascParts_sum α).symm) (ascParts_sorted γ) hαγ) hγβ

theorem isDictSucc_iff_dictSucc? {d : ℕ} {α β : d.Partition} :
    IsDictSucc α β ↔ dictSucc? α = some β := by
  refine ⟨fun h ↦ ?_, isDictSucc_of_dictSucc?_eq_some⟩
  cases hd : dictSucc? α with
  | none => exact absurd (dictSucc?_eq_none_iff.mp hd ▸ h.1) (not_dictLT.mpr (dictLE_indiscrete β))
  | some β' =>
    have h' := isDictSucc_of_dictSucc?_eq_some hd
    rcases dictLT_trichotomy β β' with hlt | rfl | hlt
    · exact absurd ⟨h.1, hlt⟩ (h'.2 β)
    · rfl
    · exact absurd ⟨h'.1, hlt⟩ (h.2 β')

/-- Decidability of `IsDictSucc` in linear time via `dictSucc?`. -/
scoped instance instDecidableIsDictSucc {d : ℕ} (α β : d.Partition) :
    Decidable (IsDictSucc α β) :=
  decidable_of_iff (dictSucc? α = some β) isDictSucc_iff_dictSucc?.symm
/-- Uniqueness of the immediate dictionary successor. -/
theorem IsDictSucc.unique {d : ℕ} {α β₁ β₂ : d.Partition}
    (h₁ : IsDictSucc α β₁) (h₂ : IsDictSucc α β₂) : β₁ = β₂ :=
  Option.some.inj ((isDictSucc_iff_dictSucc?.mp h₁).symm.trans (isDictSucc_iff_dictSucc?.mp h₂))
/-- Every partition `α ≠ Nat.Partition.indiscrete d` has a unique immediate dictionary successor. -/
theorem existsUnique_isDictSucc {d : ℕ} {α : d.Partition} (hα : α ≠ Nat.Partition.indiscrete d) :
    ∃! β : d.Partition, IsDictSucc α β := by
  cases hd : dictSucc? α with
  | none => exact absurd (dictSucc?_eq_none_iff.mp hd) hα
  | some β => exact ⟨β, isDictSucc_of_dictSucc?_eq_some hd, fun β' hβ' ↦
      Option.some.inj ((isDictSucc_iff_dictSucc?.mp hβ').symm.trans hd)⟩

end Papers.arxiv_2203_08714
