module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauri Hella, Miikka Vilander, "Defining
   long words succinctly in FO and MSO", arXiv:2202.10180 (v1),
   https://arxiv.org/abs/2202.10180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import «Papers».arxiv_2202_10180.Defs

/-!
# Finite Cumulative Hierarchy of Sets and Canonical Sorted-Brace Word Encoding

This module formalizes the finite levels $V_i$ of the cumulative hierarchy of hereditarily finite
sets ($V_0 = \emptyset$, $V_{i+1} = \mathcal{P}(V_i)$), the recursive strict linear order
$\prec_i$ on $V_i$, and the canonical sorted-brace word encoding $\mathrm{enc}_i : V_{i+1} \to
\Sigma^+$ over $\Sigma = \{l, r\}$ used in Sections 4 and 5 of Lauri Hella and Miikka Vilander,
*Defining long words succinctly in FO and MSO* (`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».HFSet`: finite cumulative hierarchy levels $V_i$ (`HFSet 0 = Empty`,
  `HFSet (i + 1) = Finset (HFSet i)`), with `DecidableEq`, `Fintype`, and
  `card_hfSet : Fintype.card (HFSet (i + 1)) = ntower i`.
- `Papers.«arxiv-2202.10180».HFSet.lt`, `Papers.«arxiv-2202.10180».HFSet.le`,
  `Papers.«arxiv-2202.10180».hfLinearOrder`: the recursive strict linear order $\prec_i$ and
  non-strict order $\preceq_i$ on `HFSet i` (comparing the $\prec_{i-1}$-greatest element of the
  symmetric difference), with `empty_hfSet_le` and `hfSet_le_univ`.
- `Papers.«arxiv-2202.10180».encodeSet`, `Papers.«arxiv-2202.10180».encodeUniverse`: canonical
  sorted-brace word encoding over $\Sigma = \{l, r\}$, balanced parentheses properties, explicit
  element subword positions (`elemStartPos`, `elemEndPos`), injectivity (`encodeSet_injective`),
  and the tower length lower bound `ntower_le_len_encodeUniverse_succ`.

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 4 (`\label{fo}`): finite cumulative hierarchy $V_i$, linear order $\prec_i$, and
    canonical sorted-brace word encoding of $V_{i+1}$ of length at least $\mathrm{tower}(i)$.
  - Section 5 (`\label{mso}`): brace encoding of $V_{i+1}$.
-/

@[expose] public section

namespace Papers.arxiv_2202_10180

/-! ### Hereditarily Finite Set Levels $V_i$ -/

/-- Finite cumulative hierarchy levels $V_i$ of hereditarily finite sets:
$V_0 = \emptyset$ and $V_{i+1} = \mathcal{P}(V_i)$ (Section 4). -/
abbrev HFSet : ℕ → Type
  | 0 => Empty
  | i + 1 => Finset (HFSet i)

/-- Decidable equality on each finite level `HFSet i`. -/
instance instDecidableEqHFSet : ∀ i : ℕ, DecidableEq (HFSet i)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | i + 1 => @Finset.decidableEq _ (instDecidableEqHFSet i)

/-- Finiteness of each level `HFSet i`. -/
instance instFintypeHFSet : ∀ i : ℕ, Fintype (HFSet i)
  | 0 => inferInstanceAs (Fintype Empty)
  | i + 1 => @Finset.fintype _ (instFintypeHFSet i)

/-- `HFSet 0` is empty. -/
instance instIsEmptyHFSetZero : IsEmpty (HFSet 0) := inferInstanceAs (IsEmpty Empty)

/-- Every successor level `HFSet (i + 1)` contains `∅` and is therefore nonempty. -/
instance instNonemptyHFSetSucc (i : ℕ) : Nonempty (HFSet (i + 1)) := ⟨∅⟩

/-- $|V_0| = 0$. -/
theorem card_hfSet_zero : Fintype.card (HFSet 0) = 0 := rfl

/-- $|V_{i+1}| = \mathrm{tower}(i)$ for every $i \in \mathbb{N}$. -/
theorem card_hfSet : ∀ i : ℕ, Fintype.card (HFSet (i + 1)) = ntower i
  | 0 => by rw [Fintype.card_finset, Fintype.card_empty, pow_zero]; rfl
  | i + 1 => by rw [Fintype.card_finset, card_hfSet i]; rfl

/-! ### Recursive Strict Linear Order $\prec_i$ on `HFSet i` -/

/-- Recursive strict linear order $\prec_i$ on `HFSet i`: $A \prec_{i+1} B$ holds iff the
$\prec_i$-greatest element of the symmetric difference $A \triangle B$ belongs to $B$
(Section 4). -/
def HFSet.lt : ∀ {i : ℕ}, HFSet i → HFSet i → Prop
  | 0, a, _ => a.elim
  | _ + 1, A, B => ∃ z ∈ B \ A, ∀ a ∈ A \ B, HFSet.lt a z

/-- Non-strict reflexive closure $\preceq_i$ of `HFSet.lt`. -/
def HFSet.le {i : ℕ} (x y : HFSet i) : Prop :=
  x = y ∨ HFSet.lt x y

/-- `HFSet.lt` is irreflexive at every level `i`. -/
theorem hfSet_lt_irrefl : ∀ {i : ℕ} (x : HFSet i), ¬ HFSet.lt x x
  | 0, a => a.elim
  | _ + 1, _ => fun ⟨z, hz, _⟩ ↦ by rw [Finset.sdiff_self] at hz; exact Finset.notMem_empty z hz

/-- `HFSet.lt` is asymmetric at every level `i`. -/
theorem hfSet_lt_asymm : ∀ {i : ℕ} {x y : HFSet i}, HFSet.lt x y → ¬ HFSet.lt y x
  | 0, a, _ => a.elim
  | _ + 1, _, _ => fun ⟨z, hz, hA⟩ ⟨w, hw, hB⟩ ↦ hfSet_lt_asymm (hA w hw) (hB z hz)

/-- `HFSet.lt` is decidable at every level `i`. -/
instance instDecidableRelHFSetLt : ∀ {i : ℕ}, DecidableRel (@HFSet.lt i)
  | 0, a, _ => a.elim
  | i + 1, A, B =>
    let _ := @instDecidableRelHFSetLt i
    inferInstanceAs (Decidable (∃ z ∈ B \ A, ∀ a ∈ A \ B, HFSet.lt a z))

private theorem hfSet_lt_trans_and_trichotomy :
    ∀ i : ℕ,
      (∀ {x y z : HFSet i}, HFSet.lt x y → HFSet.lt y z → HFSet.lt x z) ∧
        (∀ x y : HFSet i, HFSet.lt x y ∨ x = y ∨ HFSet.lt y x)
  | 0 => ⟨fun {a} _ _ ↦ a.elim, fun a _ ↦ a.elim⟩
  | i + 1 => by
    obtain ⟨ih_trans, ih_trich⟩ := hfSet_lt_trans_and_trichotomy i
    refine ⟨?_, ?_⟩
    · rintro A B C ⟨z₁, hz₁, hAB⟩ ⟨z₂, hz₂, hBC⟩
      rcases Finset.mem_sdiff.mp hz₁ with ⟨hz₁B, hz₁A⟩
      rcases Finset.mem_sdiff.mp hz₂ with ⟨hz₂C, hz₂B⟩
      rcases ih_trich z₁ z₂ with h12 | heq | h21
      · refine ⟨z₂, Finset.mem_sdiff.mpr ⟨hz₂C, fun hz₂A ↦ ?_⟩, fun a ha ↦ ?_⟩
        · exact hfSet_lt_asymm h12 (hAB z₂ (Finset.mem_sdiff.mpr ⟨hz₂A, hz₂B⟩))
        · rcases Finset.mem_sdiff.mp ha with ⟨haA, haC⟩
          by_cases haB : a ∈ B
          · exact hBC a (Finset.mem_sdiff.mpr ⟨haB, haC⟩)
          · exact ih_trans (hAB a (Finset.mem_sdiff.mpr ⟨haA, haB⟩)) h12
      · exact absurd heq (fun h ↦ hz₂B (h ▸ hz₁B))
      · refine ⟨z₁, Finset.mem_sdiff.mpr ⟨?_, hz₁A⟩, fun a ha ↦ ?_⟩
        · by_contra hz₁C
          exact hfSet_lt_asymm h21 (hBC z₁ (Finset.mem_sdiff.mpr ⟨hz₁B, hz₁C⟩))
        · rcases Finset.mem_sdiff.mp ha with ⟨haA, haC⟩
          by_cases haB : a ∈ B
          · exact ih_trans (hBC a (Finset.mem_sdiff.mpr ⟨haB, haC⟩)) h21
          · exact hAB a (Finset.mem_sdiff.mpr ⟨haA, haB⟩)
    · intro A B
      by_cases heq : A = B
      · exact Or.inr (Or.inl heq)
      · let instSTO : IsStrictTotalOrder (HFSet i) (@HFSet.lt i) :=
          { irrefl := hfSet_lt_irrefl
            trans := fun _ _ _ ↦ ih_trans
            trichotomous := fun a b h1 h2 ↦ by
              rcases ih_trich a b with h | rfl | h
              · exact absurd h h1
              · rfl
              · exact absurd h h2 }
        let instLO : LinearOrder (HFSet i) := @linearOrderOfSTO (HFSet i) (@HFSet.lt i) instSTO _
        let D : Finset (HFSet i) := (A \ B) ∪ (B \ A)
        have hD : D.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
            Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hne
          exact heq (Finset.Subset.antisymm hne.1 hne.2)
        let m := D.max' hD
        have hm : m ∈ D := D.max'_mem hD
        rcases Finset.mem_union.mp hm with hmAB | hmBA
        · refine Or.inr (Or.inr ⟨m, hmAB, fun b hb ↦ ?_⟩)
          have hle : @LE.le (HFSet i) instLO.toLE b m :=
            D.le_max' b (Finset.mem_union.mpr (Or.inr hb))
          have hne : b ≠ m := fun h ↦ (Finset.mem_sdiff.mp hmAB).2 (h ▸ (Finset.mem_sdiff.mp hb).1)
          exact (@lt_of_le_of_ne (HFSet i) instLO.toPartialOrder b m hle hne : HFSet.lt b m)
        · refine Or.inl ⟨m, hmBA, fun a ha ↦ ?_⟩
          have hle : @LE.le (HFSet i) instLO.toLE a m :=
            D.le_max' a (Finset.mem_union.mpr (Or.inl ha))
          have hne : a ≠ m := fun h ↦ (Finset.mem_sdiff.mp hmBA).2 (h ▸ (Finset.mem_sdiff.mp ha).1)
          exact (@lt_of_le_of_ne (HFSet i) instLO.toPartialOrder a m hle hne : HFSet.lt a m)

/-- `HFSet.lt` is transitive at every level `i`. -/
theorem hfSet_lt_trans {i : ℕ} {x y z : HFSet i} (hxy : HFSet.lt x y) (hyz : HFSet.lt y z) :
    HFSet.lt x z :=
  (hfSet_lt_trans_and_trichotomy i).1 hxy hyz

/-- `HFSet.lt` satisfies trichotomy at every level `i`. -/
theorem hfSet_lt_trichotomy {i : ℕ} (x y : HFSet i) : HFSet.lt x y ∨ x = y ∨ HFSet.lt y x :=
  (hfSet_lt_trans_and_trichotomy i).2 x y

/-- `HFSet.lt` is a strict total order on `HFSet i`. -/
instance instIsStrictTotalOrderHFSetLt (i : ℕ) : IsStrictTotalOrder (HFSet i) (@HFSet.lt i) where
  irrefl := hfSet_lt_irrefl
  trans _ _ _ := hfSet_lt_trans
  trichotomous a b h1 h2 := by
    rcases hfSet_lt_trichotomy a b with h | rfl | h
    · exact absurd h h1
    · rfl
    · exact absurd h h2

/-- `HFSet.le` is decidable at every level `i`. -/
instance instDecidableRelHFSetLe {i : ℕ} : DecidableRel (@HFSet.le i) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ HFSet.lt x y))

/-- `HFSet.le` is transitive on `HFSet (i + 1)`. -/
instance instIsTransHFSetLe (i : ℕ) : IsTrans (Finset (HFSet i)) (@HFSet.le (i + 1)) where
  trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (hfSet_lt_trans hxy hyz)

/-- `HFSet.le` is antisymmetric on `HFSet (i + 1)`. -/
instance instAntisymmHFSetLe (i : ℕ) : Std.Antisymm (@HFSet.le (i + 1)) where
  antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact absurd hyx (hfSet_lt_asymm hxy)

/-- `HFSet.le` is total on `HFSet (i + 1)`. -/
instance instStdTotalHFSetLe (i : ℕ) : Std.Total (@HFSet.le (i + 1)) where
  total x y := by
    rcases hfSet_lt_trichotomy x y with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)

/-- Canonical `LinearOrder` structure on `HFSet i` induced by `HFSet.lt`. -/
@[instance_reducible]
def hfLinearOrder (i : ℕ) : LinearOrder (HFSet i) :=
  @linearOrderOfSTO (HFSet i) (@HFSet.lt i) _ _

/-- `∅` is the least element of `HFSet (i + 1)` under `HFSet.le`. -/
theorem empty_hfSet_le {i : ℕ} (A : HFSet (i + 1)) : HFSet.le (∅ : HFSet (i + 1)) A := by
  by_cases hA : A = ∅
  · exact Or.inl hA.symm
  · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    right
    refine ⟨z, Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_empty z⟩, fun a ha ↦ ?_⟩
    rw [Finset.empty_sdiff] at ha; exact absurd ha (Finset.notMem_empty a)

/-- `Finset.univ` is the greatest element of `HFSet (i + 1)` under `HFSet.le`. -/
theorem hfSet_le_univ {i : ℕ} (A : HFSet (i + 1)) : HFSet.le A (Finset.univ : HFSet (i + 1)) := by
  by_cases hA : A = Finset.univ
  · exact Or.inl hA
  · have hne : (Finset.univ \ A : HFSet (i + 1)).Nonempty := by
      rw [Finset.sdiff_nonempty]
      exact fun hsub ↦ hA (Finset.Subset.antisymm (Finset.subset_univ A) hsub)
    obtain ⟨z, hz⟩ := hne
    exact Or.inr ⟨z, hz, fun a ha ↦ absurd (Finset.mem_univ a) (Finset.mem_sdiff.mp ha).2⟩

/-! ### Canonical Sorted-Brace Word Encoding -/

/-- Canonical sorted-brace word encoding of $A \in V_{i+1}$ over $\Sigma = \{l, r\}$:
elements of $A$ are listed in strictly increasing $\prec_i$-order inside outer braces
$l \cdots r$ (Section 4). -/
def encodeSet : ∀ (i : ℕ), HFSet (i + 1) → Word
  | 0, _ => (Word.single .l).append (Word.single .r)
  | i + 1, A =>
    Word.ofList
      (.l :: ((A.sort (@HFSet.le (i + 1))).flatMap (fun a ↦ (encodeSet i a).letters) ++ [.r]))
      (List.cons_ne_nil _ _)

/-- Canonical ordered encoding of the full level $V_i \in V_{i+1}$ as a word over
$\Sigma = \{l, r\}$. -/
def encodeUniverse (i : ℕ) : Word := encodeSet i Finset.univ

/-- Every element of `HFSet 1` encodes to `lr`. -/
@[simp] theorem encodeSet_zero (A : HFSet 1) :
    encodeSet 0 A = (Word.single .l).append (Word.single .r) := rfl

/-- Every encoding at level `0` has length `2`. -/
theorem len_encodeSet_zero (A : HFSet 1) : (encodeSet 0 A).len = 2 := rfl

/-- Underlying letter list of `encodeSet (i + 1) A`. -/
theorem letters_encodeSet_succ (i : ℕ) (A : HFSet (i + 2)) :
    (encodeSet (i + 1) A).letters =
      .l :: ((A.sort (@HFSet.le (i + 1))).flatMap (fun a ↦ (encodeSet i a).letters) ++ [.r]) :=
  rfl

/-- Exact length formula for `encodeSet (i + 1) A`. -/
theorem len_encodeSet_succ (i : ℕ) (A : HFSet (i + 2)) :
    (encodeSet (i + 1) A).len = 2 + ∑ a ∈ A, (encodeSet i a).len := by
  change ((encodeSet (i + 1) A).letters).length = 2 + ∑ a ∈ A, (encodeSet i a).len
  rw [letters_encodeSet_succ, List.length_cons, List.length_append, List.length_singleton,
    List.length_flatMap]
  have hsum : ((A.sort (@HFSet.le (i + 1))).map (fun a ↦ (encodeSet i a).len)).sum =
      ∑ a ∈ A, (encodeSet i a).len := by
    rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  change ((A.sort (@HFSet.le (i + 1))).map (fun a ↦ (encodeSet i a).len)).sum + 1 + 1 =
    2 + ∑ a ∈ A, (encodeSet i a).len
  rw [hsum]; omega

/-- Every canonical set encoding has length at least `2`. -/
theorem two_le_len_encodeSet : ∀ (i : ℕ) (A : HFSet (i + 1)), 2 ≤ (encodeSet i A).len
  | 0, _ => le_rfl
  | i + 1, A => by rw [len_encodeSet_succ]; omega

/-- The first letter of `encodeSet i A` is always `.l`. -/
theorem charAt_zero_encodeSet :
    ∀ (i : ℕ) (A : HFSet (i + 1)), (encodeSet i A).charAt ⟨0, (encodeSet i A).len_pos⟩ = .l
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- The last letter of `encodeSet i A` is always `.r`. -/
theorem charAt_last_encodeSet :
    ∀ (i : ℕ) (A : HFSet (i + 1)),
      (encodeSet i A).charAt
        ⟨(encodeSet i A).len - 1, Nat.sub_lt (encodeSet i A).len_pos Nat.zero_lt_one⟩ = .r
  | 0, _ => rfl
  | i + 1, A => by
    let mid := (A.sort (@HFSet.le (i + 1))).flatMap (fun a ↦ (encodeSet i a).letters)
    have hlen : (encodeSet (i + 1) A).len - 1 = mid.length + 1 := by
      change (encodeSet (i + 1) A).letters.length - 1 = mid.length + 1
      rw [letters_encodeSet_succ, List.length_cons, List.length_append, List.length_singleton]
      change mid.length + 1 + 1 - 1 = mid.length + 1; omega
    have hget : ((encodeSet (i + 1) A).letters)[mid.length + 1]'(by
        rw [letters_encodeSet_succ, List.length_cons, List.length_append, List.length_singleton]
        change mid.length + 1 < mid.length + 1 + 1; omega) = .r := by
      change (.l :: (mid ++ [.r]))[mid.length + 1] = .r
      simp only [List.getElem_cons_succ, List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem_singleton]
    change (encodeSet (i + 1) A).letters[(encodeSet (i + 1) A).len - 1]'(
      Nat.sub_lt (encodeSet (i + 1) A).len_pos Nat.zero_lt_one) = .r
    simp only [hlen]; exact hget

/-! ### Balanced Parentheses and Subword Position Decomposition -/

private theorem flatMap_count_and_take {α : Type*} (f : α → List Letter)
    (heq : ∀ a, (f a).count .l = (f a).count .r)
    (hpre : ∀ a k, k ≤ (f a).length → ((f a).take k).count .r ≤ ((f a).take k).count .l) :
    ∀ L : List α,
      (L.flatMap f).count .l = (L.flatMap f).count .r ∧
        ∀ k ≤ (L.flatMap f).length,
          ((L.flatMap f).take k).count .r ≤ ((L.flatMap f).take k).count .l
  | [] => ⟨rfl, fun k hk ↦ by have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0; rfl⟩
  | a :: L => by
    obtain ⟨ih_eq, ih_pre⟩ := flatMap_count_and_take f heq hpre L
    rw [List.flatMap_cons, List.count_append, List.count_append, heq a, ih_eq]
    refine ⟨rfl, fun k hk ↦ ?_⟩
    rw [List.take_append]
    by_cases hka : k ≤ (f a).length
    · rw [Nat.sub_eq_zero_of_le hka, List.take_zero, List.append_nil]; exact hpre a k hka
    · have hgt : (f a).length < k := Nat.not_le.mp hka
      rw [List.take_of_length_le hgt.le, List.count_append, List.count_append, heq a]
      rw [List.length_append] at hk
      exact Nat.add_le_add_left (ih_pre (k - (f a).length) (by omega)) _

private theorem count_and_take_encodeSet :
    ∀ (i : ℕ) (A : HFSet (i + 1)),
      (encodeSet i A).letters.count .l = (encodeSet i A).letters.count .r ∧
        ∀ k ≤ (encodeSet i A).len,
          ((encodeSet i A).letters.take k).count .r ≤ ((encodeSet i A).letters.take k).count .l
  | 0, A => by
    refine ⟨rfl, fun k hk ↦ ?_⟩
    have hk2 : k ≤ 2 := hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rfl
    · rcases Nat.eq_or_lt_of_le hk2 with rfl | hklt
      · rfl
      · have hk_eq1 : k = 1 := by omega
        subst hk_eq1; rw [encodeSet_zero]; decide
  | i + 1, A => by
    let mid := (A.sort (@HFSet.le (i + 1))).flatMap (fun a ↦ (encodeSet i a).letters)
    obtain ⟨hmid_eq, hmid_pre⟩ :=
      flatMap_count_and_take (fun a ↦ (encodeSet i a).letters)
        (fun a ↦ (count_and_take_encodeSet i a).1)
        (fun a k hk ↦ (count_and_take_encodeSet i a).2 k hk) (A.sort (@HFSet.le (i + 1)))
    change mid.count .l = mid.count .r at hmid_eq
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [letters_encodeSet_succ, List.count_cons, List.count_cons, List.count_append,
        List.count_append]
      change mid.count .l + 0 + 1 = mid.count .r + 1 + 0; omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [letters_encodeSet_succ, List.take_succ_cons, List.count_cons, List.count_cons]
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]
        have hm_le : m ≤ mid.length + 1 := by
          change m + 1 ≤ (encodeSet (i + 1) A).letters.length at hk
          rw [letters_encodeSet_succ, List.length_cons, List.length_append,
            List.length_singleton] at hk
          change m + 1 ≤ mid.length + 1 + 1 at hk; omega
        by_cases hm_mid : m ≤ mid.length
        · rw [List.take_append_of_le_length hm_mid]; exact Nat.le_succ_of_le (hmid_pre m hm_mid)
        · have hm_eq : m = mid.length + 1 := by omega
          subst hm_eq
          have htake_all : (mid ++ [Letter.r]).take (mid.length + 1) = mid ++ [Letter.r] :=
            List.take_of_length_le (by rw [List.length_append, List.length_singleton])
          rw [htake_all, List.count_append, List.count_append]
          change mid.count .r + 1 ≤ mid.count .l + 0 + 1; omega

/-- Every canonical set encoding has equal numbers of `.l` and `.r` letters. -/
theorem count_l_eq_count_r_encodeSet (i : ℕ) (A : HFSet (i + 1)) :
    (encodeSet i A).letters.count .l = (encodeSet i A).letters.count .r :=
  (count_and_take_encodeSet i A).1

/-- Every prefix of `encodeSet i A` has at least as many `.l` letters as `.r` letters. -/
theorem count_r_le_count_l_take_encodeSet (i : ℕ) (A : HFSet (i + 1))
    {k : ℕ} (hk : k ≤ (encodeSet i A).len) :
    ((encodeSet i A).letters.take k).count .r ≤ ((encodeSet i A).letters.take k).count .l :=
  (count_and_take_encodeSet i A).2 k hk

/-- Every proper nonempty prefix of `encodeSet i A` has strictly more `.l` than `.r` letters. -/
theorem count_r_lt_count_l_take_encodeSet :
    ∀ (i : ℕ) (A : HFSet (i + 1)) {k : ℕ}, 0 < k → k < (encodeSet i A).len →
      ((encodeSet i A).letters.take k).count .r < ((encodeSet i A).letters.take k).count .l
  | 0, A, k, hk0, hk => by
    have hk1 : k = 1 := by change k < 2 at hk; omega
    subst hk1; rw [encodeSet_zero]; decide
  | i + 1, A, k, hk0, hk => by
    let mid := (A.sort (@HFSet.le (i + 1))).flatMap (fun a ↦ (encodeSet i a).letters)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_le : m ≤ mid.length := by
      change m + 1 < (encodeSet (i + 1) A).letters.length at hk
      rw [letters_encodeSet_succ, List.length_cons, List.length_append,
        List.length_singleton] at hk
      change m + 1 < mid.length + 1 + 1 at hk; omega
    obtain ⟨_, hmid_pre⟩ :=
      flatMap_count_and_take (fun a ↦ (encodeSet i a).letters)
        (fun a ↦ count_l_eq_count_r_encodeSet i a)
        (fun a j hj ↦ count_r_le_count_l_take_encodeSet i a hj) (A.sort (@HFSet.le (i + 1)))
    change ((encodeSet (i + 1) A).letters.take (m + 1)).count .r <
      ((encodeSet (i + 1) A).letters.take (m + 1)).count .l
    rw [letters_encodeSet_succ, List.take_succ_cons, List.take_append_of_le_length hm_le,
      List.count_cons, List.count_cons]
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]
    exact Nat.lt_succ_of_le (hmid_pre m hm_le)

/-- Canonical starting position of element `a ∈ A` inside `encodeSet (i + 1) A`. -/
def elemStartPos (i : ℕ) (A : HFSet (i + 2)) (a : HFSet (i + 1)) : ℕ :=
  1 + (((A.sort (@HFSet.le (i + 1))).takeWhile (· ≠ a)).flatMap
    (fun b ↦ (encodeSet i b).letters)).length

/-- Canonical ending position (inclusive) of element `a ∈ A` inside `encodeSet (i + 1) A`. -/
def elemEndPos (i : ℕ) (A : HFSet (i + 2)) (a : HFSet (i + 1)) : ℕ :=
  elemStartPos i A a + (encodeSet i a).len - 1

private theorem takeWhile_ne_append_of_nodup {α : Type*} [DecidableEq α] {a : α} :
    ∀ {L₁ L₂ : List α}, (L₁ ++ a :: L₂).Nodup → (L₁ ++ a :: L₂).takeWhile (· ≠ a) = L₁
  | [], _, _ => by simp
  | x :: L₁, L₂, hnd => by
    rw [List.cons_append] at hnd ⊢
    have hxa : x ≠ a := fun h ↦ by
      subst h; exact (List.nodup_cons.mp hnd).1 (List.mem_append_right L₁ List.mem_cons_self)
    rw [List.takeWhile_cons_of_pos (by simpa using hxa),
      takeWhile_ne_append_of_nodup (List.nodup_cons.mp hnd).2]

/-- Exact sorted-list and word-concatenation decomposition of `encodeSet (i + 1) A` around
any element `a ∈ A`. -/
theorem exists_split_encodeSet_succ {i : ℕ} {A : HFSet (i + 2)} {a : HFSet (i + 1)} (ha : a ∈ A) :
    ∃ L₁ L₂ : List (HFSet (i + 1)),
      A.sort (@HFSet.le (i + 1)) = L₁ ++ a :: L₂ ∧
        (∀ x ∈ L₁, HFSet.lt x a) ∧
        (∀ y ∈ L₂, HFSet.lt a y) ∧
        elemStartPos i A a = 1 + (L₁.flatMap (fun b ↦ (encodeSet i b).letters)).length ∧
        (encodeSet (i + 1) A).letters =
          (.l :: L₁.flatMap (fun b ↦ (encodeSet i b).letters)) ++
            (encodeSet i a).letters ++
            (L₂.flatMap (fun b ↦ (encodeSet i b).letters) ++ [.r]) := by
  have hmem : a ∈ A.sort (@HFSet.le (i + 1)) := (Finset.mem_sort _).mpr ha
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hmem
  have hnd : (L₁ ++ a :: L₂).Nodup := hsplit ▸ Finset.sort_nodup _ _
  have hle : (L₁ ++ a :: L₂).Pairwise (@HFSet.le (i + 1)) :=
    hsplit ▸ Finset.pairwise_sort A (@HFSet.le (i + 1))
  have hsorted : (L₁ ++ a :: L₂).Pairwise (@HFSet.lt (i + 1)) :=
    (hle.and (List.Nodup.pairwise_of_forall_ne hnd fun x _ y _ hxy ↦ hxy)).imp fun h ↦
      h.1.resolve_left h.2
  rw [List.pairwise_append] at hsorted
  refine ⟨L₁, L₂, hsplit, fun x hx ↦ hsorted.2.2 x hx a List.mem_cons_self,
    fun y hy ↦ (List.pairwise_cons.mp hsorted.2.1).1 y hy, ?_, ?_⟩
  · simp only [elemStartPos, hsplit, takeWhile_ne_append_of_nodup hnd]
  · rw [letters_encodeSet_succ, hsplit, List.flatMap_append, List.flatMap_cons]
    simp [List.append_assoc]

/-- Position bounds $0 < p_1 < p_2 < |\mathrm{enc}_{i+1}(A)| - 1$ for every $a \in A$. -/
theorem elemPos_bounds {i : ℕ} {A : HFSet (i + 2)} {a : HFSet (i + 1)} (ha : a ∈ A) :
    0 < elemStartPos i A a ∧ elemStartPos i A a < elemEndPos i A a ∧
      elemEndPos i A a < (encodeSet (i + 1) A).len - 1 := by
  obtain ⟨L₁, L₂, _, _, _, hp₁, hlet⟩ := exists_split_encodeSet_succ ha
  have hlena := two_le_len_encodeSet i a
  have hlenw : (encodeSet (i + 1) A).len =
      1 + (L₁.flatMap (fun b ↦ (encodeSet i b).letters)).length +
        (encodeSet i a).len + (L₂.flatMap (fun b ↦ (encodeSet i b).letters)).length + 1 := by
    change (encodeSet (i + 1) A).letters.length = _
    rw [hlet]; simp only [List.length_append, List.length_cons, List.length_nil]
    change _ = _ + (encodeSet i a).letters.length + _ + 1; omega
  unfold elemEndPos; omega

/-- Subword span length `elemEndPos i A a + 1 - elemStartPos i A a = (encodeSet i a).len`. -/
theorem elemEndPos_sub_elemStartPos {i : ℕ} (A : HFSet (i + 2)) (a : HFSet (i + 1)) :
    elemEndPos i A a + 1 - elemStartPos i A a = (encodeSet i a).len := by
  have hlena := two_le_len_encodeSet i a; unfold elemEndPos; omega

/-- Every character of `encodeSet i a` appears verbatim starting at `elemStartPos i A a` in
`encodeSet (i + 1) A`. -/
theorem charAt_encodeSet_elem {i : ℕ} {A : HFSet (i + 2)} {a : HFSet (i + 1)} (ha : a ∈ A)
    (k : Fin (encodeSet i a).len) :
    (encodeSet (i + 1) A).charAt
      ⟨elemStartPos i A a + k.val, by
        have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A a; omega⟩ =
      (encodeSet i a).charAt k := by
  obtain ⟨L₁, L₂, _, _, _, hp₁, hlet⟩ := exists_split_encodeSet_succ ha
  let pref := (.l :: L₁.flatMap (fun b ↦ (encodeSet i b).letters))
  let suf := (L₂.flatMap (fun b ↦ (encodeSet i b).letters) ++ [.r])
  have hpref : pref.length = elemStartPos i A a := by rw [hp₁, List.length_cons, Nat.add_comm]
  have hidx_w : elemStartPos i A a + k.val < (encodeSet (i + 1) A).letters.length := by
    have hb := elemPos_bounds ha; have hsub := elemEndPos_sub_elemStartPos A a
    change _ < (encodeSet (i + 1) A).len; omega
  have hidx_r : pref.length + k.val < (pref ++ (encodeSet i a).letters ++ suf).length := by
    rw [← hlet, hpref]; exact hidx_w
  have hget_eq :
      (encodeSet (i + 1) A).letters[elemStartPos i A a + k.val]'hidx_w =
        (pref ++ (encodeSet i a).letters ++ suf)[pref.length + k.val]'hidx_r := by
    have hidx_eq : elemStartPos i A a + k.val = pref.length + k.val := by rw [hpref]
    simp only [hidx_eq]; exact List.getElem_of_eq hlet _
  have hget :
      (pref ++ (encodeSet i a).letters ++ suf)[pref.length + k.val]'hidx_r =
        (encodeSet i a).letters[k.val]'k.isLt := by
    have hk_lt : pref.length + k.val - pref.length < (encodeSet i a).letters.length := by
      have := k.isLt; change k.val < (encodeSet i a).letters.length at this; omega
    rw [List.getElem_of_eq (List.append_assoc pref (encodeSet i a).letters suf),
      List.getElem_append_right (Nat.le_add_right pref.length k.val),
      List.getElem_append_left hk_lt]
    simp only [Nat.add_sub_cancel_left]; rfl
  exact hget_eq.trans hget

/-- The subword of `a ∈ A` inside `encodeSet (i + 1) A` starts with `.l`. -/
theorem charAt_elemStartPos {i : ℕ} {A : HFSet (i + 2)} {a : HFSet (i + 1)} (ha : a ∈ A) :
    (encodeSet (i + 1) A).charAt
      ⟨elemStartPos i A a, by have := elemPos_bounds ha; omega⟩ = .l := by
  have h := charAt_encodeSet_elem (A := A) (a := a) ha ⟨0, (encodeSet i a).len_pos⟩
  rw [charAt_zero_encodeSet] at h; exact h

/-- The subword of `a ∈ A` inside `encodeSet (i + 1) A` ends with `.r`. -/
theorem charAt_elemEndPos {i : ℕ} {A : HFSet (i + 2)} {a : HFSet (i + 1)} (ha : a ∈ A) :
    (encodeSet (i + 1) A).charAt
      ⟨elemEndPos i A a, by have := elemPos_bounds ha; omega⟩ = .r := by
  have hlast : elemStartPos i A a + ((encodeSet i a).len - 1) = elemEndPos i A a := by
    have hlena := two_le_len_encodeSet i a; unfold elemEndPos; omega
  have h := charAt_encodeSet_elem (A := A) (a := a) ha
    ⟨(encodeSet i a).len - 1, Nat.sub_lt (encodeSet i a).len_pos Nat.zero_lt_one⟩
  rw [charAt_last_encodeSet] at h; convert h using 2; exact Fin.ext hlast.symm

/-- If `HFSet.lt a b` in `A`, then the subword of `a` ends strictly before the subword of `b`
begins. -/
theorem elemEndPos_lt_elemStartPos {i : ℕ} {A : HFSet (i + 2)} {a b : HFSet (i + 1)}
    (ha : a ∈ A) (hb : b ∈ A) (hab : HFSet.lt a b) :
    elemEndPos i A a < elemStartPos i A b := by
  obtain ⟨L₁, L₂, hsplit, hL₁, _, hp₁a, _⟩ := exists_split_encodeSet_succ ha
  have hb_L₂ : b ∈ L₂ := by
    rcases List.mem_append.mp (hsplit ▸ (Finset.mem_sort _).mpr hb) with hb₁ | hb_cons
    · exact absurd hab (hfSet_lt_asymm (hL₁ b hb₁))
    · rcases List.mem_cons.mp hb_cons with hba | hb₂
      · subst hba; exact absurd hab (hfSet_lt_irrefl b)
      · exact hb₂
  obtain ⟨M₁, M₂, hL₂_eq⟩ := List.append_of_mem hb_L₂
  have hsplit_b : A.sort (@HFSet.le (i + 1)) = (L₁ ++ a :: M₁) ++ b :: M₂ := by
    rw [hsplit, hL₂_eq, List.append_assoc, List.cons_append]
  have hnd_b : ((L₁ ++ a :: M₁) ++ b :: M₂).Nodup := hsplit_b ▸ Finset.sort_nodup _ _
  have hp₁b : elemStartPos i A b =
      1 + ((L₁ ++ a :: M₁).flatMap (fun c ↦ (encodeSet i c).letters)).length := by
    simp only [elemStartPos, hsplit_b, takeWhile_ne_append_of_nodup hnd_b]
  have hlena := two_le_len_encodeSet i a
  unfold elemEndPos; rw [hp₁a, hp₁b, List.flatMap_append, List.flatMap_cons]
  simp only [List.length_append]
  change _ < 1 + ((L₁.flatMap _).length + ((encodeSet i a).len + (M₁.flatMap _).length)); omega

private theorem balanced_prefix_eq {xs ys r₁ r₂ : List Letter}
    (hx_pos : 0 < xs.length) (hx_eq : xs.count .l = xs.count .r)
    (hx_lt : ∀ k, 0 < k → k < xs.length → (xs.take k).count .r < (xs.take k).count .l)
    (hy_pos : 0 < ys.length) (hy_eq : ys.count .l = ys.count .r)
    (hy_lt : ∀ k, 0 < k → k < ys.length → (ys.take k).count .r < (ys.take k).count .l)
    (happ : xs ++ r₁ = ys ++ r₂) :
    xs = ys ∧ r₁ = r₂ := by
  have hlen : xs.length = ys.length := by
    rcases lt_trichotomy xs.length ys.length with hlt | heq | hgt
    · have htake : xs = ys.take xs.length := by
        simpa [List.take_append_of_le_length hlt.le] using congrArg (List.take xs.length) happ
      have hcnt := hy_lt xs.length hx_pos hlt
      rw [← htake, hx_eq] at hcnt; exact absurd hcnt (Nat.lt_irrefl _)
    · exact heq
    · have htake : xs.take ys.length = ys := by
        simpa [List.take_append_of_le_length hgt.le] using congrArg (List.take ys.length) happ
      have hcnt := hx_lt ys.length hy_pos hgt
      rw [htake, hy_eq] at hcnt; exact absurd hcnt (Nat.lt_irrefl _)
  have hxs : xs = ys := by simpa [hlen] using congrArg (List.take xs.length) happ
  subst hxs; exact ⟨rfl, List.append_cancel_left happ⟩

private theorem flatMap_encodeSet_injective {i : ℕ}
    (ih : ∀ {A B : HFSet (i + 1)}, encodeSet i A = encodeSet i B → A = B) :
    ∀ {L₁ L₂ : List (HFSet (i + 1))},
      L₁.flatMap (fun a ↦ (encodeSet i a).letters) =
        L₂.flatMap (fun b ↦ (encodeSet i b).letters) → L₁ = L₂
  | [], [], _ => rfl
  | [], b :: _, h => by
    have hlen := congrArg List.length h; have hb := (encodeSet i b).len_pos
    rw [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at hlen
    change 0 = (encodeSet i b).len + _ at hlen; omega
  | a :: _, [], h => by
    have hlen := congrArg List.length h; have ha := (encodeSet i a).len_pos
    rw [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append] at hlen
    change (encodeSet i a).len + _ = 0 at hlen; omega
  | a :: L₁, b :: L₂, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨hhead, htail⟩ := balanced_prefix_eq
      (encodeSet i a).len_pos (count_l_eq_count_r_encodeSet i a)
      (fun k hk0 hk ↦ count_r_lt_count_l_take_encodeSet i a hk0 hk)
      (encodeSet i b).len_pos (count_l_eq_count_r_encodeSet i b)
      (fun k hk0 hk ↦ count_r_lt_count_l_take_encodeSet i b hk0 hk) h
    have hab : a = b := ih (Word.ext hhead); subst hab
    exact congrArg (a :: ·) (flatMap_encodeSet_injective ih htail)

/-- `encodeSet i` is injective at every level `i`. -/
theorem encodeSet_injective :
    ∀ {i : ℕ} {A B : HFSet (i + 1)}, encodeSet i A = encodeSet i B → A = B
  | 0, _, _, _ => by ext x; exact x.elim
  | i + 1, A, B, h => by
    have hlet : (encodeSet (i + 1) A).letters = (encodeSet (i + 1) B).letters :=
      congrArg Word.letters h
    rw [letters_encodeSet_succ, letters_encodeSet_succ, List.cons.injEq] at hlet
    have hsort : A.sort (@HFSet.le (i + 1)) = B.sort (@HFSet.le (i + 1)) :=
      flatMap_encodeSet_injective (@encodeSet_injective i) (List.append_cancel_right hlet.2)
    ext x; rw [← Finset.mem_sort (@HFSet.le (i + 1)), hsort, Finset.mem_sort (@HFSet.le (i + 1))]

/-! ### Exponential Tower Length Lower Bound -/

/-- `encodeSet (i + 1) A` has length at least `2 * A.card + 2`. -/
theorem two_mul_card_add_two_le_len_encodeSet (i : ℕ) (A : HFSet (i + 2)) :
    2 * A.card + 2 ≤ (encodeSet (i + 1) A).len := by
  rw [len_encodeSet_succ]
  have hsum : ∑ _a ∈ A, 2 ≤ ∑ a ∈ A, (encodeSet i a).len :=
    Finset.sum_le_sum fun a _ ↦ two_le_len_encodeSet i a
  simp only [Finset.sum_const, smul_eq_mul] at hsum; omega

/-- `encodeUniverse (i + 1)` has length at least `ntower i` for all $i \in \mathbb{N}$
(Section 4). -/
theorem ntower_le_len_encodeUniverse_succ (i : ℕ) : ntower i ≤ (encodeUniverse (i + 1)).len := by
  unfold encodeUniverse
  have h1 := two_mul_card_add_two_le_len_encodeSet i (Finset.univ : HFSet (i + 2))
  have h2 : (Finset.univ : HFSet (i + 2)).card = ntower i := by
    rw [Finset.card_univ, card_hfSet i]
  omega

end Papers.arxiv_2202_10180
