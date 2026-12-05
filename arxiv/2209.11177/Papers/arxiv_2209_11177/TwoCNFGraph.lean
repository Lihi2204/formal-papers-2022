module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Complexity.Problems.SharpTwoSAT
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import PaperLib.Computability.Complexity.RatCountingTuring
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Literal-Conflict Simple Graphs for `#2SAT` and Canonical Sorted Encodings

Provides canonical polynomial-time sorted `Finset ℕ` and `Finset (ℕ × ℕ)` encodings, independent
Bernoulli subset-sum identities, rational denominator bit-size bounds, and finite simple undirected
graphs `FinSimpleGraph` with the literal-conflict graph reduction from `SharpTwoSAT` to
`FinSimpleGraph.inducedEdgeCount`, supporting Proposition 2.2 (`prelim.tex:146–148`) of Antoine
Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed Graph Queries"*
(`arXiv:2209.11177`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11177

open PaperLib PaperLib.Computability
open Cslib.Complexity Cslib.Logic.PL Polynomial Turing.MultiTapeTM

/-! ### Reusable polynomial-time sorting for `Finset ℕ` and `Finset (ℕ × ℕ)` -/

/-- Lexicographic order on `ℕ × ℕ`. -/
def prodNatLe (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance instDecidableRelProdNatLe : DecidableRel prodNatLe := fun a b ↦
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

instance instIsTransProdNatLe : IsTrans (ℕ × ℕ) prodNatLe where
  trans _ _ _ h1 h2 := by
    unfold prodNatLe at h1 h2 ⊢
    omega

instance instAntisymmProdNatLe : Std.Antisymm prodNatLe where
  antisymm a b h1 h2 := by
    unfold prodNatLe at h1 h2
    exact Prod.ext (by omega) (by omega)

instance instTotalProdNatLe : Std.Total prodNatLe where
  total _ _ := by
    unfold prodNatLe
    omega

private def insertSortedBy {α : Type} (lt : α → α → Bool) (acc : List α) (x : α) : List α :=
  (acc.filter fun y ↦ lt y x) ++ [x] ++ (acc.filter fun y ↦ lt x y)

private def canonSortBy {α : Type} (lt : α → α → Bool) (l : List α) : List α :=
  l.foldl (insertSortedBy lt) []

private lemma canonSortBy_eq_sort {α : Type} [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    (lt : α → α → Bool)
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true)
    (htrich : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    (hle : ∀ {a b}, lt a b = true → r a b)
    (l : List α) :
    canonSortBy lt l = l.toFinset.sort r := by
  have hpw_ins : ∀ {acc : List α}, acc.Pairwise (fun a b ↦ lt a b = true) → ∀ x,
      (insertSortedBy lt acc x).Pairwise (fun a b ↦ lt a b = true) := by
    intro acc hacc x
    have hL := hacc.filter (fun y ↦ lt y x)
    have hR := hacc.filter (fun y ↦ lt x y)
    have hLx : (acc.filter (fun y ↦ lt y x) ++ [x]).Pairwise (fun a b ↦ lt a b = true) :=
      List.pairwise_append.mpr ⟨hL, List.pairwise_singleton _ x, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact (List.mem_filter.mp ha).2⟩
    refine List.pairwise_append.mpr ⟨hLx, hR, fun a ha b hb ↦ ?_⟩
    have hxb : lt x b = true := (List.mem_filter.mp hb).2
    rcases List.mem_append.mp ha with haL | hax
    · exact htrans (List.mem_filter.mp haL).2 hxb
    · rwa [List.mem_singleton.mp hax]
  have hmem_ins : ∀ (acc : List α) (x y : α),
      y ∈ insertSortedBy lt acc x ↔ y = x ∨ y ∈ acc := by
    intro acc x y
    simp only [insertSortedBy, List.mem_append, List.mem_filter, List.mem_singleton]
    constructor
    · rintro ((⟨hy, _⟩ | rfl) | ⟨hy, _⟩) <;> [exact Or.inr hy; exact Or.inl rfl; exact Or.inr hy]
    · rintro (rfl | hy)
      · exact Or.inl (Or.inr rfl)
      · rcases htrich y x with h | rfl | h
        · exact Or.inl (Or.inl ⟨hy, h⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hy, h⟩
  have hfold : ∀ (xs acc : List α),
      acc.Pairwise (fun a b ↦ lt a b = true) →
      (xs.foldl (insertSortedBy lt) acc).Pairwise (fun a b ↦ lt a b = true) ∧
        ∀ y, y ∈ xs.foldl (insertSortedBy lt) acc ↔ y ∈ acc ∨ y ∈ xs := by
    intro xs
    induction xs with
    | nil => exact fun acc hacc ↦ ⟨hacc, fun _ ↦ by simp⟩
    | cons x xs ih =>
      intro acc hacc
      obtain ⟨hpw, hm⟩ := ih (insertSortedBy lt acc x) (hpw_ins hacc x)
      refine ⟨hpw, fun y ↦ ?_⟩
      rw [List.foldl_cons, hm, hmem_ins, List.mem_cons]
      tauto
  obtain ⟨hpw, hm⟩ := hfold l [] List.Pairwise.nil
  have hnodup : (canonSortBy lt l).Nodup :=
    hpw.imp fun h heq ↦ by rw [heq, hirrefl] at h; cases h
  have hperm : List.Perm (canonSortBy lt l) (l.toFinset.sort r) :=
    (List.perm_ext_iff_of_nodup hnodup (l.toFinset.sort_nodup r)).mpr fun y ↦ by
      rw [Finset.mem_sort, List.mem_toFinset]
      simpa [canonSortBy] using hm y
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Std.Antisymm.antisymm _ _ h1 h2)
    (hpw.imp hle) (l.toFinset.pairwise_sort r)

private lemma computableInPolyTime_finsetSort {α : Type} [DecidableEq α]
    (enc : α ↪ List Bool)
    (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    (lt : α → α → Bool)
    (hlt : ComputableInPolyTime (fun p : α × α ↦ lt p.1 p.2) (encPair enc enc) encBool)
    (hirrefl : ∀ a, lt a a = false)
    (htrans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true)
    (htrich : ∀ a b, lt a b = true ∨ a = b ∨ lt b a = true)
    (hle : ∀ {a b}, lt a b = true → r a b) :
    ComputableInPolyTime (fun l : List α ↦ l.toFinset.sort r) (encList enc) (encList enc) := by
  have hstep : ComputableInPolyTime (fun p : List α × α ↦ insertSortedBy lt p.1 p.2)
      (encPair (encList enc) enc) (encList enc) := by
    unfold insertSortedBy
    have hacc := ComputableInPolyTime.fst (encList enc) enc
    have hx := ComputableInPolyTime.snd (encList enc) enc
    have hL := ComputableInPolyTime.filterWithInput (test := fun p y ↦ lt y p.2) hacc <|
      (hlt.comp ((ComputableInPolyTime.snd (encPair (encList enc) enc) enc).prod
        (hx.comp (ComputableInPolyTime.fst (encPair (encList enc) enc) enc)))).of_enc_eq
        fun _ ↦ rfl
    have hR := ComputableInPolyTime.filterWithInput (test := fun p y ↦ lt p.2 y) hacc <|
      (hlt.comp ((hx.comp (ComputableInPolyTime.fst (encPair (encList enc) enc) enc)).prod
        (ComputableInPolyTime.snd (encPair (encList enc) enc) enc))).of_enc_eq fun _ ↦ rfl
    have hM := (ComputableInPolyTime.cons enc).comp (hx.prod (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.listAppend enc).comp
      (((ComputableInPolyTime.listAppend enc).comp (hL.prod hM)).prod hR)
  have hcanon : ComputableInPolyTime (canonSortBy lt) (encList enc) (encList enc) := by
    unfold canonSortBy
    refine ComputableInPolyTime.foldl'
      (encA := enc) (encL := encList enc) (encB := encList enc)
      ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
      (B := fun l ↦ (encList enc l).length * (2 * (encList enc l).length + 2))
      (PolyBounded.of_forall_le 4 2 fun l ↦ by
        set N := (encList enc l).length; nlinarith)
      fun l i _ ↦ ?_
    set N := (encList enc l).length
    set acc := (l.take i).foldl (insertSortedBy lt) []
    have hacc : acc = (l.take i).toFinset.sort r :=
      canonSortBy_eq_sort r lt hirrefl htrans htrich hle (l.take i)
    have hlen : acc.length ≤ N := by
      rw [hacc, Finset.length_sort]
      exact (List.toFinset_card_le _).trans
        ((List.length_take_le' i l).trans (length_le_length_encList enc l))
    have hmem : ∀ y ∈ acc, (enc y).length ≤ N := fun y hy ↦ by
      rw [hacc, Finset.mem_sort, List.mem_toFinset] at hy
      exact length_le_encList_of_mem enc (List.mem_of_mem_take hy)
    have hlb : ∀ (xs : List α), (∀ y ∈ xs, (enc y).length ≤ N) →
        (encList enc xs).length ≤ xs.length * (2 * N + 2) := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons y ys ih =>
        intro h
        have hy := h y List.mem_cons_self
        have hys := ih fun z hz ↦ h z (List.mem_cons_of_mem y hz)
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        nlinarith
    exact (hlb acc hmem).trans (Nat.mul_le_mul_right _ hlen)
  exact hcanon.of_enc_eq fun l ↦ by
    rw [canonSortBy_eq_sort r lt hirrefl htrans htrich hle l]

/-- Sorting and deduplicating a `List ℕ` into `l.toFinset.sort (· ≤ ·)` is polynomial-time. -/
theorem computableInPolyTime_sortNatList :
    ComputableInPolyTime (fun l : List ℕ ↦ l.toFinset.sort (· ≤ ·))
      (encList encNat) (encList encNat) :=
  computableInPolyTime_finsetSort encNat (· ≤ ·) (fun a b ↦ decide (a < b))
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    (fun a ↦ by simp)
    (fun h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun a b ↦ by simp only [decide_eq_true_eq]; omega)
    (fun h ↦ by simp only [decide_eq_true_eq] at h; omega)

/-- Sorting and deduplicating a `List (ℕ × ℕ)` into `l.toFinset.sort prodNatLe` is
polynomial-time. -/
theorem computableInPolyTime_sortNatPairList :
    ComputableInPolyTime (fun l : List (ℕ × ℕ) ↦ l.toFinset.sort prodNatLe)
      (encList (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
  let lt (a b : ℕ × ℕ) : Bool := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))
  have hlt : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ lt p.1 p.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
    have p1 := ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)
    have p2 := ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)
    have x1 := (ComputableInPolyTime.fst encNat encNat).comp p1
    have y1 := (ComputableInPolyTime.snd encNat encNat).comp p1
    have x2 := (ComputableInPolyTime.fst encNat encNat).comp p2
    have y2 := (ComputableInPolyTime.snd encNat encNat).comp p2
    exact (ComputableInPolyTime.bool_or' (ComputableInPolyTime.binary_lt' x1 x2)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' x1 x2)
        (ComputableInPolyTime.binary_lt' y1 y2))).of_enc_eq fun ⟨a, b⟩ ↦ by
      simp [lt, Bool.decide_or, Bool.decide_and]
  exact computableInPolyTime_finsetSort (encPair encNat encNat) prodNatLe lt hlt
    (fun a ↦ by simp [lt])
    (fun h1 h2 ↦ by simp only [lt, decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ by simp only [lt, decide_eq_true_eq, Prod.mk.injEq]; omega)
    (fun h ↦ by simp only [lt, decide_eq_true_eq] at h; unfold prodNatLe; omega)

/-- Membership test `x ∈ l` on binary-encoded natural numbers is computable in polynomial time. -/
theorem computableInPolyTime_memNatList :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ decide (p.1 ∈ p.2))
      (encPair encNat (encList encNat)) encBool := by
  have hx := ComputableInPolyTime.fst encNat (encList encNat)
  have hl := ComputableInPolyTime.snd encNat (encList encNat)
  have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun p y ↦ decide (y = p.1)) hl <|
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd (encPair encNat (encList encNat)) encNat)
      (hx.comp (ComputableInPolyTime.fst (encPair encNat (encList encNat)) encNat))).of_enc_eq
      fun _ ↦ rfl
  exact (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.length encNat).comp hfilt)).of_enc_eq fun ⟨x, l⟩ ↦ by
    congr 1
    by_cases h : x ∈ l
    · have hpos : 0 < (l.filter fun y ↦ decide (y = x)).length :=
        List.length_pos_iff_exists_mem.mpr ⟨x, List.mem_filter.mpr ⟨h, by simp⟩⟩
      exact (decide_eq_true h).trans (decide_eq_true hpos).symm
    · have h0 : ¬ 0 < (l.filter fun y ↦ decide (y = x)).length := by
        rw [List.length_pos_iff_exists_mem]
        rintro ⟨y, hy⟩
        obtain ⟨hyl, hyx⟩ := List.mem_filter.mp hy
        rw [decide_eq_true_eq] at hyx
        exact h (hyx ▸ hyl)
      exact (decide_eq_false h).trans (decide_eq_false h0).symm

/-! ### Rational denominator bit-size bounds and independent subset probability sums -/

/-- For any rational `q ∈ [0, 1]` expressible as `z / D` with positive denominator `D : ℕ`,
`ratBitSize q ≤ D.size`. -/
theorem ratBitSize_of_nonneg_le_one_div {q : ℚ} {D : ℕ} (hD : 0 < D)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hex : ∃ z : ℤ, q = (z : ℚ) / (D : ℚ)) :
    ratBitSize q ≤ D.size := by
  obtain ⟨z, hq⟩ := hex
  have hdvd : q.den ∣ D := by
    rw [hq, ← Int.cast_natCast D, ← Rat.divInt_eq_div]
    exact Int.ofNat_dvd.mp (Rat.den_dvd z D)
  have hden_le : q.den ≤ D := Nat.le_of_dvd hD hdvd
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hnum_le : q.num.natAbs ≤ q.den := by
    have hle : (q.num : ℚ) ≤ (q.den : ℚ) := by
      have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
      have := (div_le_one hden_pos).mp (by rwa [Rat.num_div_den])
      exact this
    have hle_int : q.num ≤ (q.den : ℤ) := by exact_mod_cast hle
    omega
  exact max_le (Nat.size_le_size (hnum_le.trans hden_le)) (Nat.size_le_size hden_le)

/-- Binary size of a product is at most the sum of the binary sizes. -/
theorem nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · refine Nat.size_le.mpr ?_
      rw [pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- Binary size of `a ^ k` is at most `a.size * k + 1`. -/
theorem nat_size_pow_le (a k : ℕ) : (a ^ k).size ≤ a.size * k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · refine Nat.size_le.mpr ?_
      calc a ^ (k + 1) = a ^ k * a := pow_succ a k
        _ < 2 ^ (a.size * k + 1) * 2 ^ a.size :=
            Nat.mul_lt_mul''
              ((Nat.lt_size_self (a ^ k)).trans_le (Nat.pow_le_pow_right (by omega) ih))
              (Nat.lt_size_self a)
        _ = 2 ^ (a.size * (k + 1) + 1) := by rw [← pow_add]; ring_nf

/-- Subset-product identity for `∑_{S ⊆ A} (∏_{x ∈ S} f x) * (∏_{x ∈ A \ S} g x)`. -/
theorem sum_powerset_prod_sdiff {α R : Type*} [DecidableEq α] [CommRing R]
    (A : Finset α) (f g : α → R) :
    ∑ S ∈ A.powerset, (∏ x ∈ S, f x) * (∏ x ∈ A \ S, g x) = ∏ x ∈ A, (f x + g x) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro S hS hSa
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSa
        exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))),
      Finset.sum_image fun T₁ hT₁ T₂ hT₂ heq ↦ by
        have h1 : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
        have h2 : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) heq]
    have hno : ∑ S ∈ A.powerset, (∏ x ∈ S, f x) * (∏ x ∈ insert a A \ S, g x) =
        g a * ∑ S ∈ A.powerset, (∏ x ∈ S, f x) * (∏ x ∈ A \ S, g x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      have haAS : a ∉ A \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      rw [Finset.insert_sdiff_of_notMem _ haS, Finset.prod_insert haAS]
      ring
    have hyes : ∑ T ∈ A.powerset, (∏ x ∈ insert a T, f x) * (∏ x ∈ insert a A \ insert a T, g x) =
        f a * ∑ T ∈ A.powerset, (∏ x ∈ T, f x) * (∏ x ∈ A \ T, g x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
      have hsdiff : insert a A \ insert a T = A \ T := by
        ext x; by_cases hx : x = a <;> simp [hx, ha]
      rw [Finset.prod_insert haT, hsdiff]
      ring
    rw [hno, hyes, ih, Finset.prod_insert ha]
    ring

/-- Independent Bernoulli subset weights sum to `1`. -/
theorem sum_powerset_bernoulli {α R : Type*} [CommRing R]
    (A : Finset α) (p : R) :
    ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) = 1 := by
  classical
  have heq : ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) =
      ∑ S ∈ A.powerset, (∏ _x ∈ S, p) * (∏ _x ∈ A \ S, (1 - p)) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  rw [heq, sum_powerset_prod_sdiff]
  simp

/-! ### Finite simple graphs and the `SharpTwoSAT` independent-set reduction -/

/-- A finite simple undirected graph `H = (W, F)` with vertex set `W ⊆ ℕ` and undirected edges
stored canonically as ordered pairs `(u, v) ∈ F` with `u < v` and `u, v ∈ W`. -/
@[ext]
structure FinSimpleGraph where
  /-- Vertex set `W`. -/
  W : Finset ℕ
  /-- Canonical edge set `F` (`(u, v) ∈ F → u ∈ W ∧ v ∈ W ∧ u < v`). -/
  F : Finset (ℕ × ℕ)
  /-- Well-formedness of edges. -/
  valid : ∀ ⦃e⦄, e ∈ F → e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 < e.2
  deriving DecidableEq

/-- Degree of a vertex `x` in a `FinSimpleGraph`. -/
def FinSimpleGraph.deg (H : FinSimpleGraph) (x : ℕ) : ℕ :=
  (H.F.filter fun e ↦ e.1 = x ∨ e.2 = x).card

/-- Every vertex degree is bounded by `|W|`. -/
theorem FinSimpleGraph.deg_le_card (H : FinSimpleGraph) (x : ℕ) : H.deg x ≤ H.W.card := by
  let other (e : ℕ × ℕ) : ℕ := if e.1 = x then e.2 else e.1
  refine Finset.card_le_card_of_injOn other (fun e he ↦ ?_) (fun e₁ h₁ e₂ h₂ heq ↦ ?_)
  · obtain ⟨heF, h1 | h2⟩ := Finset.mem_filter.mp he
    · simp only [other, h1, ↓reduceIte]; exact (H.valid heF).2.1
    · have hne : e.1 ≠ x := by have := (H.valid heF).2.2; omega
      simp only [other, hne, ↓reduceIte]; exact (H.valid heF).1
  · obtain ⟨h₁F, h₁c⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂F, h₂c⟩ := Finset.mem_filter.mp h₂
    have hlt₁ := (H.valid h₁F).2.2
    have hlt₂ := (H.valid h₂F).2.2
    simp only [other] at heq
    split_ifs at heq with a b b <;> rcases e₁ with ⟨u₁, v₁⟩ <;> rcases e₂ with ⟨u₂, v₂⟩ <;>
      simp_all <;> omega

/-- Number of edges is bounded by `|W| ^ 2`. -/
theorem FinSimpleGraph.card_F_le (H : FinSimpleGraph) : H.F.card ≤ H.W.card * H.W.card := by
  have hsub : H.F ⊆ H.W ×ˢ H.W := fun e he ↦
    Finset.mem_product.mpr ⟨(H.valid he).1, (H.valid he).2.1⟩
  simpa [Finset.card_product] using Finset.card_le_card hsub

/-- Edges of `H` with both endpoints in `S`. -/
@[expose]
def FinSimpleGraph.inducedEdges (H : FinSimpleGraph) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  H.F.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S

/-- Membership in `H.inducedEdges S`. -/
theorem FinSimpleGraph.mem_inducedEdges {H : FinSimpleGraph} {S : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ H.inducedEdges S ↔ e ∈ H.F ∧ e.1 ∈ S ∧ e.2 ∈ S :=
  Finset.mem_filter

/-- `H.inducedEdges S` is a subset of `H.F`. -/
theorem FinSimpleGraph.inducedEdges_subset (H : FinSimpleGraph) (S : Finset ℕ) :
    H.inducedEdges S ⊆ H.F :=
  Finset.filter_subset _ _

/-- Edges of `H` with exactly one endpoint in `S`. -/
@[expose]
def FinSimpleGraph.cutEdges (H : FinSimpleGraph) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  H.F.filter fun e ↦ (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)

/-- Membership in `H.cutEdges S`. -/
theorem FinSimpleGraph.mem_cutEdges {H : FinSimpleGraph} {S : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ H.cutEdges S ↔ e ∈ H.F ∧ ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)) :=
  Finset.mem_filter

/-- `H.cutEdges S` is a subset of `H.F`. -/
theorem FinSimpleGraph.cutEdges_subset (H : FinSimpleGraph) (S : Finset ℕ) :
    H.cutEdges S ⊆ H.F :=
  Finset.filter_subset _ _

/-- `H.inducedEdges S` and `H.cutEdges S` are disjoint. -/
theorem FinSimpleGraph.disjoint_inducedEdges_cutEdges (H : FinSimpleGraph) (S : Finset ℕ) :
    Disjoint (H.inducedEdges S) (H.cutEdges S) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, a1, a2⟩ := H.mem_inducedEdges.mp h1
    obtain ⟨_, c⟩ := H.mem_cutEdges.mp h2
    tauto

/-- Subset handshake identity: `∑_{x ∈ S} deg_H(x) = 2 |E_H(S)| + |∂_H(S)|`. -/
theorem FinSimpleGraph.sum_deg_eq (H : FinSimpleGraph) (S : Finset ℕ) :
    ∑ x ∈ S, H.deg x = 2 * (H.inducedEdges S).card + (H.cutEdges S).card := by
  have hdeg : ∀ x, H.deg x =
      ∑ e ∈ H.F, ((if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)) := fun x ↦ by
    rw [FinSimpleGraph.deg, Finset.card_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hlt := (H.valid he).2.2
    by_cases h1 : e.1 = x <;> by_cases h2 : e.2 = x <;> simp_all
  simp_rw [hdeg]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ H.F,
      (∑ x ∈ S, ((if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0))) =
      (if e.1 ∈ S ∧ e.2 ∈ S then 2 else 0) +
      (if (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) then 1 else 0) := by
    intro e _
    rw [Finset.sum_add_distrib]
    have hs (a : ℕ) : (∑ x ∈ S, if a = x then 1 else 0) = if a ∈ S then 1 else 0 := by
      simp [Finset.sum_ite_eq]
    rw [hs e.1, hs e.2]
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hind : (∑ e ∈ H.F, if e.1 ∈ S ∧ e.2 ∈ S then 2 else 0) =
      2 * (H.inducedEdges S).card := by
    rw [FinSimpleGraph.inducedEdges, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  have hcut : (∑ e ∈ H.F, if (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S) then 1 else 0) =
      (H.cutEdges S).card := by
    rw [FinSimpleGraph.cutEdges, Finset.card_filter]
  rw [hind, hcut]

/-- `N_{i, j}(H)`: number of vertex subsets `S ⊆ W` of size `i` spanning `j` edges of `H`. -/
@[expose]
def FinSimpleGraph.inducedEdgeCount (H : FinSimpleGraph) (i j : ℕ) : ℕ :=
  (H.W.powerset.filter fun S ↦ S.card = i ∧ (H.inducedEdges S).card = j).card

/-- Sequential filter characterization of `H.inducedEdgeCount i j`. -/
theorem FinSimpleGraph.card_filter_card_and_inducedEdges_eq (H : FinSimpleGraph) (i j : ℕ) :
    ((H.W.powerset.filter fun S ↦ S.card = i).filter
      fun S ↦ (H.inducedEdges S).card = j).card = H.inducedEdgeCount i j := by
  rw [Finset.filter_filter, FinSimpleGraph.inducedEdgeCount]

/-- Partition a sum over `S ⊆ W` depending only on `(|S|, |E_H(S)|)` by `(i, j)`. -/
theorem FinSimpleGraph.sum_powerset_by_card_inducedEdges {R : Type*} [CommSemiring R]
    (H : FinSimpleGraph) (g : ℕ → ℕ → R) :
    ∑ S ∈ H.W.powerset, g S.card (H.inducedEdges S).card =
      ∑ i ∈ Finset.range (H.W.card + 1), ∑ j ∈ Finset.range (H.F.card + 1),
        (H.inducedEdgeCount i j : R) * g i j := by
  have hstep : ∀ S ∈ H.W.powerset, g S.card (H.inducedEdges S).card =
      ∑ i ∈ Finset.range (H.W.card + 1), ∑ j ∈ Finset.range (H.F.card + 1),
        if S.card = i ∧ (H.inducedEdges S).card = j then g i j else 0 := by
    intro S hS
    have hi : S.card ∈ Finset.range (H.W.card + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))
    have hj : (H.inducedEdges S).card ∈ Finset.range (H.F.card + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
    rw [Finset.sum_eq_single S.card
        (fun i _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hne.symm])
        (fun h ↦ absurd hi h),
      Finset.sum_eq_single (H.inducedEdges S).card
        (fun j _ hne ↦ by simp [hne.symm])
        (fun h ↦ absurd hj h)]
    simp
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [FinSimpleGraph.inducedEdgeCount, Finset.sum_ite]

/-- Construct a `FinSimpleGraph` from raw vertex and edge lists, orienting each distinct-endpoint
edge into `(min u v, max u v)`. -/
@[expose, simps]
def mkFinSimpleGraph (ws : List ℕ) (es : List (ℕ × ℕ)) : FinSimpleGraph where
  W := ws.toFinset
  F := ((es.filter fun e ↦ decide (e.1 ∈ ws ∧ e.2 ∈ ws ∧ e.1 ≠ e.2)).map
    fun e ↦ if e.1 < e.2 then e else (e.2, e.1)).toFinset
  valid e he := by
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨⟨a, b⟩, ⟨_, ha, hb, hne⟩, rfl⟩ := he
    split_ifs with h
    · exact ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb, h⟩
    · exact ⟨List.mem_toFinset.mpr hb, List.mem_toFinset.mpr ha, by omega⟩

/-- Vertex cardinality bound `(mkFinSimpleGraph ws es).W.card ≤ ws.length`. -/
theorem card_mkFinSimpleGraph_W_le (ws : List ℕ) (es : List (ℕ × ℕ)) :
    (mkFinSimpleGraph ws es).W.card ≤ ws.length :=
  List.toFinset_card_le ws

/-- Edge cardinality bound `(mkFinSimpleGraph ws es).F.card ≤ es.length`. -/
theorem card_mkFinSimpleGraph_F_le (ws : List ℕ) (es : List (ℕ × ℕ)) :
    (mkFinSimpleGraph ws es).F.card ≤ es.length :=
  (List.toFinset_card_le _).trans ((List.length_map _).trans_le (List.length_filter_le _ _))

/-- Injective literal encoding `(v, false) ↦ 2 * v`, `(v, true) ↦ 2 * v + 1`. -/
def litCode (v : ℕ) (b : Bool) : ℕ :=
  2 * v + b.toNat

private lemma litCode_injective {v₁ v₂ : ℕ} {b₁ b₂ : Bool}
    (h : litCode v₁ b₁ = litCode v₂ b₂) : v₁ = v₂ ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [litCode, Bool.toNat_false, Bool.toNat_true] at h
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨by omega, rfl⟩

/-- Whether a literal `(v, b)` is directly refuted by a nonempty unit/duplicate clause of `φ`. -/
def litForbidden (φ : CNF ℕ) (v : ℕ) (b : Bool) : Bool :=
  φ.any fun c ↦ !c.isEmpty && c.all fun l ↦ decide (l = (v, !b))

/-- Guard predicate checking that `φ` is a 2-CNF without empty clauses or contradictory unit
clauses. -/
def twoCNFGuard (φ : CNF ℕ) : Bool :=
  φ.all (fun c ↦ decide (c.length ≤ 2)) &&
  φ.all (fun c ↦ !c.isEmpty) &&
  φ.distinctVars.all fun v ↦ !(litForbidden φ v false && litForbidden φ v true)

/-- Vertex list of the literal-conflict graph of a 2-CNF formula `φ`. -/
def twoCNFVertices (φ : CNF ℕ) : List ℕ :=
  φ.distinctVars.flatMap fun v ↦
    (if litForbidden φ v false then [] else [litCode v false]) ++
    (if litForbidden φ v true then [] else [litCode v true])

/-- Conflict edge emitted for a single clause `c` of a 2-CNF formula `φ`. -/
def twoCNFClauseEdges (φ : CNF ℕ) (c : Clause ℕ) : List (ℕ × ℕ) :=
  match c with
  | [l₁, l₂] =>
    if decide (l₁.1 ≠ l₂.1) && !litForbidden φ l₁.1 (!l₁.2) && !litForbidden φ l₂.1 (!l₂.2) then
      let x := litCode l₁.1 (!l₁.2)
      let y := litCode l₂.1 (!l₂.2)
      [if x < y then (x, y) else (y, x)]
    else []
  | _ => []

/-- Literal-conflict simple graph `H_φ` associated to a 2-CNF formula `φ`. -/
def twoCNFGraph (φ : CNF ℕ) : FinSimpleGraph :=
  let varEdges := φ.distinctVars.flatMap fun v ↦
    if !litForbidden φ v false && !litForbidden φ v true then
      [(litCode v false, litCode v true)]
    else []
  mkFinSimpleGraph (twoCNFVertices φ) (varEdges ++ φ.flatMap (twoCNFClauseEdges φ))

private lemma mem_twoCNFGraph_W {φ : CNF ℕ} {x : ℕ} :
    x ∈ (twoCNFGraph φ).W ↔
      ∃ v ∈ φ.vars, ∃ b : Bool, litForbidden φ v b = false ∧ x = litCode v b := by
  simp only [twoCNFGraph, mkFinSimpleGraph, twoCNFVertices, List.mem_toFinset, List.mem_flatMap,
    CNF.mem_distinctVars, List.mem_append]
  constructor
  · rintro ⟨v, hv, h | h⟩
    · split_ifs at h with hf
      · simp at h
      · exact ⟨v, hv, false, Bool.eq_false_iff.mpr hf, List.mem_singleton.mp h⟩
    · split_ifs at h with hf
      · simp at h
      · exact ⟨v, hv, true, Bool.eq_false_iff.mpr hf, List.mem_singleton.mp h⟩
  · rintro ⟨v, hv, false | true, hf, rfl⟩
    · exact ⟨v, hv, Or.inl (by simp [hf])⟩
    · exact ⟨v, hv, Or.inr (by simp [hf])⟩

/-- If `twoCNFGuard φ = false`, then `SharpTwoSAT φ = 0`. -/
theorem sharpTwoSAT_eq_zero_of_guard_false {φ : CNF ℕ} (hg : twoCNFGuard φ = false) :
    SharpTwoSAT φ = 0 := by
  unfold twoCNFGuard at hg
  by_cases h2 : φ.all (fun c ↦ decide (c.length ≤ 2)) = true
  · simp only [SharpTwoSAT, h2, ↓reduceIte]
    by_contra hne
    obtain ⟨σ, hσ⟩ := CNF.modelCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
    have hne_c : φ.all (fun c ↦ !c.isEmpty) = true := by
      rw [List.all_eq_true]
      intro c hc
      have hce : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ c hc
      cases c with
      | nil => rw [Clause.eval_eq_true_iff] at hce; simp at hce
      | cons _ _ => rfl
    have hnc : (φ.distinctVars.all fun v ↦
        !(litForbidden φ v false && litForbidden φ v true)) = true := by
      rw [List.all_eq_true]
      intro v _
      have hnf : litForbidden φ v (σ v) = false := by
        by_contra htrue
        have ht : litForbidden φ v (σ v) = true := Bool.not_eq_false _ |>.mp htrue
        simp only [litForbidden, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at ht
        obtain ⟨c, hc, _, hall⟩ := ht
        have hce : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ c hc
        obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff σ c).mp hce
        have := hall l hl
        subst this
        cases σ v <;> simp at hle
      cases hσv : σ v <;> simp_all
    rw [h2, hne_c, hnc] at hg; cases hg
  · simp [SharpTwoSAT, h2]

/-- When `twoCNFGuard φ = true`, `φ.numVars ≤ |(twoCNFGraph φ).W|`. -/
theorem numVars_le_card_twoCNFGraph {φ : CNF ℕ} (hg : twoCNFGuard φ = true) :
    φ.numVars ≤ (twoCNFGraph φ).W.card := by
  simp only [twoCNFGuard, Bool.and_eq_true, List.all_eq_true] at hg
  obtain ⟨_, hnc⟩ := hg
  let pick (v : ℕ) : ℕ := if litForbidden φ v false then litCode v true else litCode v false
  rw [CNF.numVars]
  refine Finset.card_le_card_of_injOn pick (fun v hv ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_)
  · have hv' : v ∈ φ.vars := List.mem_toFinset.mp hv
    have hvnc := hnc v (CNF.mem_distinctVars.mpr hv')
    by_cases hf : litForbidden φ v false = true
    · have ht : litForbidden φ v true = false := by
        cases h : litForbidden φ v true
        · rfl
        · rw [hf, h] at hvnc; cases hvnc
      simp only [pick, hf, ↓reduceIte]
      exact mem_twoCNFGraph_W.mpr ⟨v, hv', true, ht, rfl⟩
    · have hf' : litForbidden φ v false = false := Bool.eq_false_iff.mpr hf
      simp only [pick, hf', Bool.false_eq_true, ↓reduceIte]
      exact mem_twoCNFGraph_W.mpr ⟨v, hv', false, hf', rfl⟩
  · simp only [pick] at heq
    split_ifs at heq <;> exact (litCode_injective heq).1

/-- Exact correspondence between `SharpTwoSAT φ` and independent sets of size `φ.numVars` in
`twoCNFGraph φ`. -/
theorem sharpTwoSAT_eq_inducedEdgeCount {φ : CNF ℕ} (hg : twoCNFGuard φ = true) :
    SharpTwoSAT φ = (twoCNFGraph φ).inducedEdgeCount φ.numVars 0 := by
  have hg' := hg
  simp only [twoCNFGuard, Bool.and_eq_true] at hg'
  obtain ⟨⟨h2, hne_all⟩, _⟩ := hg'
  simp only [SharpTwoSAT, h2, ↓reduceIte]
  set H := twoCNFGraph φ
  let toSet (σ : ℕ → Bool) : Finset ℕ := φ.vars.toFinset.image fun v ↦ litCode v (σ v)
  have hmem_varEdge : ∀ {v : ℕ}, v ∈ φ.vars →
      litForbidden φ v false = false → litForbidden φ v true = false →
      (litCode v false, litCode v true) ∈ H.F := by
    intro v hv hf ht
    have h0 : litCode v false ∈ twoCNFVertices φ :=
      (List.mem_toFinset.mp (mem_twoCNFGraph_W.mpr ⟨v, hv, false, hf, rfl⟩))
    have h1 : litCode v true ∈ twoCNFVertices φ :=
      (List.mem_toFinset.mp (mem_twoCNFGraph_W.mpr ⟨v, hv, true, ht, rfl⟩))
    have hlt : litCode v false < litCode v true := by simp [litCode]
    simp only [H, twoCNFGraph, mkFinSimpleGraph, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨(litCode v false, litCode v true), ⟨List.mem_append_left _ ?_, h0, h1, hlt.ne⟩,
      by simp [hlt]⟩
    exact List.mem_flatMap.mpr ⟨v, CNF.mem_distinctVars.mpr hv, by simp [hf, ht]⟩
  have hmem_clauseEdge : ∀ {l₁ l₂ : Literal ℕ}, [l₁, l₂] ∈ φ → l₁.1 ≠ l₂.1 →
      litForbidden φ l₁.1 (!l₁.2) = false → litForbidden φ l₂.1 (!l₂.2) = false →
      let x := litCode l₁.1 (!l₁.2)
      let y := litCode l₂.1 (!l₂.2)
      (if x < y then (x, y) else (y, x)) ∈ H.F := by
    intro l₁ l₂ hc hne hf1 hf2
    have hv1 : l₁.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[l₁, l₂], hc, l₁.2, by simp⟩
    have hv2 : l₂.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[l₁, l₂], hc, l₂.2, by simp⟩
    set x := litCode l₁.1 (!l₁.2)
    set y := litCode l₂.1 (!l₂.2)
    have hx : x ∈ twoCNFVertices φ :=
      List.mem_toFinset.mp (mem_twoCNFGraph_W.mpr ⟨l₁.1, hv1, !l₁.2, hf1, rfl⟩)
    have hy : y ∈ twoCNFVertices φ :=
      List.mem_toFinset.mp (mem_twoCNFGraph_W.mpr ⟨l₂.1, hv2, !l₂.2, hf2, rfl⟩)
    have hxy : x ≠ y := fun h ↦ hne (litCode_injective h).1
    let e := if x < y then (x, y) else (y, x)
    have helt : e.1 < e.2 := by dsimp [e]; split_ifs with h <;> [exact h; omega]
    have hew : e.1 ∈ twoCNFVertices φ ∧ e.2 ∈ twoCNFVertices φ := by
      dsimp [e]; split_ifs <;> exact ⟨by assumption, by assumption⟩
    simp only [H, twoCNFGraph, mkFinSimpleGraph, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    refine ⟨e, ⟨List.mem_append_right _ ?_, hew.1, hew.2, helt.ne⟩,
      show (if e.1 < e.2 then e else (e.2, e.1)) = e from by simp only [helt, ↓reduceIte]⟩
    exact List.mem_flatMap.mpr ⟨[l₁, l₂], hc, by simp [twoCNFClauseEdges, hne, hf1, hf2, x, y, e]⟩
  have hsat_not_forb : ∀ {σ : ℕ → Bool}, φ.eval σ = true → ∀ v, litForbidden φ v (σ v) = false := by
    intro σ hσ v
    by_contra h
    have ht : litForbidden φ v (σ v) = true := Bool.not_eq_false _ |>.mp h
    simp only [litForbidden, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq] at ht
    obtain ⟨c, hc, _, hall⟩ := ht
    obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff σ c).mp ((CNF.eval_eq_true_iff σ φ).mp hσ c hc)
    rw [hall l hl] at hle
    cases σ v <;> simp at hle
  let P (S : Finset ℕ) : Prop := S ⊆ H.W ∧ S.card = φ.numVars ∧ (H.inducedEdges S).card = 0
  have hmc : φ.modelCount = (H.W.powerset.filter fun S ↦
      S.card = φ.numVars ∧ (H.inducedEdges S).card = 0).card := by
    let subToSet (σ : ℕ → Bool) : {S : Finset ℕ // S ∈ H.W.powerset} :=
      if h : toSet σ ∈ H.W.powerset then ⟨toSet σ, h⟩ else ⟨∅, Finset.empty_mem_powerset _⟩
    have hsat_sub : ∀ {σ}, φ.eval σ = true → toSet σ ∈ H.W.powerset := by
      intro σ hσ
      rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact mem_twoCNFGraph_W.mpr ⟨v, List.mem_toFinset.mp hv, σ v, hsat_not_forb hσ v, rfl⟩
    rw [CNF.modelCount_eq_card_filter subToSet
      (fun S ↦ S.1.card = φ.numVars ∧ (H.inducedEdges S.1).card = 0)]
    · refine Finset.card_bij (fun S _ ↦ S.1) (fun S hS ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun S hS ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨S.2, (Finset.mem_filter.mp hS).2⟩
      · obtain ⟨hSW, hcond⟩ := Finset.mem_filter.mp hS
        exact ⟨⟨S, hSW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩, rfl⟩
    · intro σ τ hσ hτ
      simp only [subToSet, hsat_sub hσ, hsat_sub hτ, ↓reduceDIte, Subtype.mk.injEq]
      constructor
      · intro heq v hv
        have hmem : litCode v (σ v) ∈ toSet τ :=
          heq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)
        obtain ⟨v', _, hlc⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, hb⟩ := litCode_injective hlc
        exact hb.symm
      · intro heq
        refine Finset.image_congr fun v hv ↦ ?_
        rw [heq v (List.mem_toFinset.mp hv)]
    · rintro ⟨S, hSW⟩
      have hSW' : S ⊆ H.W := Finset.mem_powerset.mp hSW
      constructor
      · rintro ⟨hcard, hind0⟩
        have hind_empty : H.inducedEdges S = ∅ := Finset.card_eq_zero.mp hind0
        let slice (v : ℕ) : Finset ℕ := S.filter fun x ↦ x = litCode v false ∨ x = litCode v true
        have hslice_le : ∀ v ∈ φ.vars.toFinset, (slice v).card ≤ 1 := by
          intro v hv
          by_contra hgt
          have h0 : litCode v false ∈ S := by
            by_contra hn0
            have hsub : slice v ⊆ {litCode v true} := fun x hx ↦ by
              obtain ⟨hxS, rfl | rfl⟩ := Finset.mem_filter.mp hx
              · exact absurd hxS hn0
              · exact Finset.mem_singleton_self _
            have := Finset.card_le_card hsub
            simp at this; omega
          have h1 : litCode v true ∈ S := by
            by_contra hn1
            have hsub : slice v ⊆ {litCode v false} := fun x hx ↦ by
              obtain ⟨hxS, rfl | rfl⟩ := Finset.mem_filter.mp hx
              · exact Finset.mem_singleton_self _
              · exact absurd hxS hn1
            have := Finset.card_le_card hsub
            simp at this; omega
          obtain ⟨v0, _, b0, hf0, he0⟩ := mem_twoCNFGraph_W.mp (hSW' h0)
          obtain ⟨hv0, hb0⟩ := litCode_injective he0; subst hv0 hb0
          obtain ⟨v1, _, b1, hf1, he1⟩ := mem_twoCNFGraph_W.mp (hSW' h1)
          obtain ⟨hv1, hb1⟩ := litCode_injective he1; subst hv1 hb1
          have he : (litCode v false, litCode v true) ∈ H.inducedEdges S :=
            Finset.mem_filter.mpr ⟨hmem_varEdge (List.mem_toFinset.mp hv) hf0 hf1, h0, h1⟩
          simp [hind_empty] at he
        have hS_union : S = φ.vars.toFinset.biUnion slice := by
          ext x
          simp only [slice, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
          constructor
          · intro hx
            obtain ⟨v, hv, false | true, _, rfl⟩ := mem_twoCNFGraph_W.mp (hSW' hx)
            · exact ⟨v, hv, hx, Or.inl rfl⟩
            · exact ⟨v, hv, hx, Or.inr rfl⟩
          · rintro ⟨_, _, hx, _⟩; exact hx
        have hdisj : (φ.vars.toFinset : Set ℕ).PairwiseDisjoint slice := by
          intro v₁ _ v₂ _ hne
          refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
          obtain ⟨_, rfl | rfl⟩ := Finset.mem_filter.mp hx1 <;>
            obtain ⟨_, h | h⟩ := Finset.mem_filter.mp hx2 <;>
            exact hne (litCode_injective h).1
        have hsum_card : ∑ v ∈ φ.vars.toFinset, (slice v).card = φ.vars.toFinset.card := by
          rw [← Finset.card_biUnion hdisj, ← hS_union, hcard, CNF.numVars]
        have hslice_eq : ∀ v ∈ φ.vars.toFinset, (slice v).card = 1 := by
          intro v hv
          by_contra hne1
          have h0 : (slice v).card < 1 := lt_of_le_of_ne (hslice_le v hv) hne1
          have hlt : ∑ u ∈ φ.vars.toFinset, (slice u).card < ∑ _u ∈ φ.vars.toFinset, 1 :=
            Finset.sum_lt_sum (fun u hu ↦ hslice_le u hu) ⟨v, hv, h0⟩
          simp [hsum_card] at hlt
        let σ (v : ℕ) : Bool := decide (litCode v true ∈ S)
        have hσ_mem : ∀ v ∈ φ.vars, litCode v (σ v) ∈ S := by
          intro v hv
          by_cases ht : litCode v true ∈ S
          · simp [σ, ht]
          · obtain ⟨x, hx⟩ :=
            Finset.card_pos.mp (by rw [hslice_eq v (List.mem_toFinset.mpr hv)]; omega)
            obtain ⟨hxS, rfl | rfl⟩ := Finset.mem_filter.mp hx
            · simpa [σ, ht] using hxS
            · exact absurd hxS ht
        have htoSet_eq : toSet σ = S := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            exact hσ_mem v (List.mem_toFinset.mp hv)
          · rw [hcard, CNF.numVars, Finset.card_image_of_injective _
              fun u v h ↦ (litCode_injective h).1]
        have hσ_sat : φ.eval σ = true := by
          rw [CNF.eval_eq_true_iff]
          intro c hc
          have hlen : c.length ≤ 2 := by
            have := (List.all_eq_true.mp h2) c hc
            simpa using this
          have hne_c : c ≠ [] := by
            have := (List.all_eq_true.mp hne_all) c hc
            simpa using this
          match c, hlen, hne_c with
          | [l], _, _ =>
            rw [Clause.eval_eq_true_iff]
            refine ⟨l, List.mem_singleton_self l, ?_⟩
            have hv : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[l], hc, l.2, List.mem_singleton_self l⟩
            obtain ⟨v', _, b', hnf, heq⟩ := mem_twoCNFGraph_W.mp (hSW' (hσ_mem l.1 hv))
            obtain ⟨hv', hb'⟩ := litCode_injective heq
            rw [← hv', ← hb'] at hnf
            by_contra hbad
            have hσl : σ l.1 = !l.2 := by
              cases h1 : σ l.1 <;> cases h2l : l.2 <;> simp_all
            have hforb : litForbidden φ l.1 (σ l.1) = true := by
              simp only [litForbidden, List.any_eq_true]
              exact ⟨[l], hc, by cases l; simp [hσl]⟩
            simp [hnf] at hforb
          | [l₁, l₂], _, _ =>
            by_contra hfalse
            have hcf : Clause.eval σ [l₁, l₂] = false := Bool.eq_false_iff.mpr hfalse
            have hall := (Clause.eval_eq_false_iff σ [l₁, l₂]).mp hcf
            have h1 : σ l₁.1 = !l₁.2 := hall l₁ (by simp)
            have h2' : σ l₂.1 = !l₂.2 := hall l₂ (by simp)
            have hv1 : l₁.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[l₁, l₂], hc, l₁.2, by simp⟩
            have hv2 : l₂.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[l₁, l₂], hc, l₂.2, by simp⟩
            have hx1 : litCode l₁.1 (!l₁.2) ∈ S := h1 ▸ hσ_mem l₁.1 hv1
            have hx2 : litCode l₂.1 (!l₂.2) ∈ S := h2' ▸ hσ_mem l₂.1 hv2
            obtain ⟨_, _, _, hnf1, he1⟩ := mem_twoCNFGraph_W.mp (hSW' hx1)
            obtain ⟨hve1, hb1⟩ := litCode_injective he1; rw [← hve1, ← hb1] at hnf1
            obtain ⟨_, _, _, hnf2, he2⟩ := mem_twoCNFGraph_W.mp (hSW' hx2)
            obtain ⟨hve2, hb2⟩ := litCode_injective he2; rw [← hve2, ← hb2] at hnf2
            by_cases hvar : l₁.1 = l₂.1
            · by_cases hpol : l₁.2 = l₂.2
              · have hl12 : l₂ = l₁ := Prod.ext hvar.symm hpol.symm
                have hforb : litForbidden φ l₁.1 (!l₁.2) = true := by
                  simp only [litForbidden, List.any_eq_true]
                  exact ⟨[l₁, l₂], hc, by rw [hl12]; cases l₁; simp⟩
                simp [hnf1] at hforb
              · rw [hvar] at h1
                cases l₁.2 <;> cases l₂.2 <;> simp_all
            · have hedge := hmem_clauseEdge hc hvar hnf1 hnf2
              have hin : (if litCode l₁.1 (!l₁.2) < litCode l₂.1 (!l₂.2)
                  then (litCode l₁.1 (!l₁.2), litCode l₂.1 (!l₂.2))
                  else (litCode l₂.1 (!l₂.2), litCode l₁.1 (!l₁.2))) ∈ H.inducedEdges S := by
                refine Finset.mem_filter.mpr ⟨hedge, ?_⟩
                split_ifs <;> exact ⟨by assumption, by assumption⟩
              simp [hind_empty] at hin
        exact ⟨σ, hσ_sat, Subtype.ext (by simp [subToSet, htoSet_eq, hSW'])⟩
      · rintro ⟨σ, hσ, heq⟩
        simp only [subToSet, hsat_sub hσ, ↓reduceDIte, Subtype.mk.injEq] at heq
        subst heq
        refine ⟨?_, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)⟩
        · rw [CNF.numVars]
          exact Finset.card_image_of_injective _ fun u v h ↦ (litCode_injective h).1
        · obtain ⟨heF, he1, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨u₁, _, hu1⟩ := Finset.mem_image.mp he1
          obtain ⟨u₂, _, hu2⟩ := Finset.mem_image.mp he2
          simp only [H, twoCNFGraph, mkFinSimpleGraph, List.mem_toFinset, List.mem_map,
            List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_flatMap] at heF
          obtain ⟨e₀, ⟨hvarE | ⟨c, hc, hcE⟩, _⟩, rfl⟩ := heF
          · obtain ⟨v, _, hvE⟩ := hvarE
            split_ifs at hvE
            · rw [List.mem_singleton] at hvE; subst hvE
              have hlt : litCode v false < litCode v true := by simp [litCode]
              simp only [hlt, ↓reduceIte] at hu1 hu2
              obtain ⟨rfl, hb1⟩ := litCode_injective hu1
              obtain ⟨rfl, hb2⟩ := litCode_injective hu2
              rw [hb1] at hb2; cases hb2
            · simp at hvE
          · match c, hc, hcE with
            | [l₁, l₂], hc, hcE =>
              have hpair : (e₀.1 = litCode l₁.1 (!l₁.2) ∧ e₀.2 = litCode l₂.1 (!l₂.2)) ∨
                  (e₀.1 = litCode l₂.1 (!l₂.2) ∧ e₀.2 = litCode l₁.1 (!l₁.2)) := by
                simp only [twoCNFClauseEdges] at hcE
                by_cases hcond : (decide (l₁.1 ≠ l₂.1) && !litForbidden φ l₁.1 (!l₁.2) &&
                    !litForbidden φ l₂.1 (!l₂.2)) = true
                · simp only [hcond, ↓reduceIte, List.mem_singleton] at hcE
                  by_cases hlt : litCode l₁.1 (!l₁.2) < litCode l₂.1 (!l₂.2) <;>
                    simp only [hlt, ↓reduceIte] at hcE <;> simp [hcE]
                · have hcf : (decide (l₁.1 ≠ l₂.1) && !litForbidden φ l₁.1 (!l₁.2) &&
                      !litForbidden φ l₂.1 (!l₂.2)) = false := Bool.eq_false_iff.mpr hcond
                  rw [hcf] at hcE; simp at hcE
              have hpair' : ((if e₀.1 < e₀.2 then e₀ else (e₀.2, e₀.1)).1 =
                    litCode l₁.1 (!l₁.2) ∧
                  (if e₀.1 < e₀.2 then e₀ else (e₀.2, e₀.1)).2 = litCode l₂.1 (!l₂.2)) ∨
                  ((if e₀.1 < e₀.2 then e₀ else (e₀.2, e₀.1)).1 = litCode l₂.1 (!l₂.2) ∧
                  (if e₀.1 < e₀.2 then e₀ else (e₀.2, e₀.1)).2 = litCode l₁.1 (!l₁.2)) := by
                split_ifs <;> rcases hpair with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
              have hboth : σ l₁.1 = !l₁.2 ∧ σ l₂.1 = !l₂.2 := by
                rcases hpair' with ⟨a, b⟩ | ⟨a, b⟩
                · rw [a] at hu1; rw [b] at hu2
                  exact ⟨(litCode_injective hu1).1 ▸ (litCode_injective hu1).2,
                    (litCode_injective hu2).1 ▸ (litCode_injective hu2).2⟩
                · rw [a] at hu1; rw [b] at hu2
                  exact ⟨(litCode_injective hu2).1 ▸ (litCode_injective hu2).2,
                    (litCode_injective hu1).1 ▸ (litCode_injective hu1).2⟩
              have hce := (CNF.eval_eq_true_iff σ φ).mp hσ [l₁, l₂] hc
              have hcf : Clause.eval σ [l₁, l₂] = false :=
                (Clause.eval_eq_false_iff σ [l₁, l₂]).mpr fun l hl ↦ by
                  rcases List.mem_cons.mp hl with rfl | hl'
                  · exact hboth.1
                  · rw [List.mem_singleton.mp hl']; exact hboth.2
              rw [hcf] at hce; cases hce
            | [], _, hcE => simp [twoCNFClauseEdges] at hcE
            | [_], _, hcE => simp [twoCNFClauseEdges] at hcE
            | _ :: _ :: _ :: _, _, hcE => simp [twoCNFClauseEdges] at hcE
  exact hmc

/-! ### Polynomial-time encoding of `FinSimpleGraph` and `twoCNFGraph` -/

/-- Canonical binary encoding of `FinSimpleGraph` as `(W.sort (· ≤ ·), F.sort prodNatLe)`. -/
@[expose]
def encFinSimpleGraph : FinSimpleGraph ↪ List Bool where
  toFun H := encPair (encList encNat) (encList (encPair encNat encNat))
    (H.W.sort (· ≤ ·), H.F.sort prodNatLe)
  inj' H₁ H₂ h := by
    have hp := (encPair (encList encNat) (encList (encPair encNat encNat))).injective h
    have hW : H₁.W = H₂.W := by
      ext x
      have h1 : H₁.W.sort (· ≤ ·) = H₂.W.sort (· ≤ ·) := congrArg Prod.fst hp
      rw [← Finset.mem_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), h1]
    have hF : H₁.F = H₂.F := by
      ext e
      have h2 : H₁.F.sort prodNatLe = H₂.F.sort prodNatLe := congrArg Prod.snd hp
      rw [← Finset.mem_sort prodNatLe, ← Finset.mem_sort prodNatLe, h2]
    exact FinSimpleGraph.ext hW hF

/-- Pair representation of `encFinSimpleGraph H` as sorted vertex and edge lists. -/
theorem encFinSimpleGraph_eq_pair (H : FinSimpleGraph) :
    encFinSimpleGraph H =
      encPair (encList encNat) (encList (encPair encNat encNat))
        (H.W.sort (· ≤ ·), H.F.sort prodNatLe) :=
  rfl

/-- Building a `FinSimpleGraph` via `mkFinSimpleGraph` is computable in polynomial time. -/
theorem computableInPolyTime_mkFinSimpleGraph :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) ↦ mkFinSimpleGraph p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat))) encFinSimpleGraph := by
  have hws := ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))
  have hes := ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encNat))
  have hW := computableInPolyTime_sortNatList.comp hws
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × List (ℕ × ℕ) ↦
        p.2.filter fun e ↦ decide (e.1 ∈ p.1 ∧ e.2 ∈ p.1 ∧ e.1 ≠ e.2))
      (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hes ?_
    have hp := ComputableInPolyTime.fst
      (encPair (encList encNat) (encList (encPair encNat encNat))) (encPair encNat encNat)
    have he := ComputableInPolyTime.snd
      (encPair (encList encNat) (encList (encPair encNat encNat))) (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hm1 := computableInPolyTime_memNatList.comp (he1.prod (hws.comp hp))
    have hm2 := computableInPolyTime_memNatList.comp (he2.prod (hws.comp hp))
    have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' he1 he2)
    exact (ComputableInPolyTime.bool_and' hm1 (ComputableInPolyTime.bool_and' hm2 hne)).of_enc_eq
      fun ⟨_, _⟩ ↦ by simp [Bool.decide_and, decide_not]
  have horient : ComputableInPolyTime
      (fun p : List ℕ × List (ℕ × ℕ) ↦
        (p.2.filter fun e ↦ decide (e.1 ∈ p.1 ∧ e.2 ∈ p.1 ∧ e.1 ≠ e.2)).map
          fun e ↦ if e.1 < e.2 then e else (e.2, e.1))
      (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have he := ComputableInPolyTime.snd
      (encPair (encList encNat) (encList (encPair encNat encNat))) (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    exact ((ComputableInPolyTime.binary_lt' he1 he2).ite' he (he2.prod he1)).of_enc_eq
      fun ⟨_, e⟩ ↦ by by_cases h : e.1 < e.2 <;> simp [h]
  have hF := computableInPolyTime_sortNatPairList.comp horient
  exact (hW.prod hF).of_enc_eq fun _ ↦ rfl

/-- Accessing `H.W.sort (· ≤ ·)` from `encFinSimpleGraph` is polynomial-time. -/
theorem computableInPolyTime_graphVertices :
    ComputableInPolyTime (fun H : FinSimpleGraph ↦ H.W.sort (· ≤ ·))
      encFinSimpleGraph (encList encNat) :=
  ((ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp
    (ComputableInPolyTime.of_eq
      (f := fun H : FinSimpleGraph ↦ (H.W.sort (· ≤ ·), H.F.sort prodNatLe))
      (encIn := encFinSimpleGraph)
      (encOut := encPair (encList encNat) (encList (encPair encNat encNat)))
      fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl

/-- Accessing `H.F.sort prodNatLe` from `encFinSimpleGraph` is polynomial-time. -/
theorem computableInPolyTime_graphEdges :
    ComputableInPolyTime (fun H : FinSimpleGraph ↦ H.F.sort prodNatLe)
      encFinSimpleGraph (encList (encPair encNat encNat)) :=
  ((ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encNat))).comp
    (ComputableInPolyTime.of_eq
      (f := fun H : FinSimpleGraph ↦ (H.W.sort (· ≤ ·), H.F.sort prodNatLe))
      (encIn := encFinSimpleGraph)
      (encOut := encPair (encList encNat) (encList (encPair encNat encNat)))
      fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl

/-- Accessing `H.W.card` in unary is polynomial-time. -/
theorem computableInPolyTime_graphCardW :
    ComputableInPolyTime (fun H : FinSimpleGraph ↦ H.W.card) encFinSimpleGraph encUnary :=
  ((ComputableInPolyTime.length encNat).comp computableInPolyTime_graphVertices).of_enc_eq
    fun H ↦ by simp

/-- Accessing `H.F.card` in unary is polynomial-time. -/
theorem computableInPolyTime_graphCardF :
    ComputableInPolyTime (fun H : FinSimpleGraph ↦ H.F.card) encFinSimpleGraph encUnary :=
  ((ComputableInPolyTime.length (encPair encNat encNat)).comp
    computableInPolyTime_graphEdges).of_enc_eq fun H ↦ by simp

/-- Computing vertex degree `H.deg x` in unary is polynomial-time. -/
theorem computableInPolyTime_graphDeg :
    ComputableInPolyTime (fun p : FinSimpleGraph × ℕ ↦ p.1.deg p.2)
      (encPair encFinSimpleGraph encNat) encUnary := by
  have hF := computableInPolyTime_graphEdges.comp
    (ComputableInPolyTime.fst encFinSimpleGraph encNat)
  have hx := ComputableInPolyTime.snd encFinSimpleGraph encNat
  have hfilt : ComputableInPolyTime
      (fun p : FinSimpleGraph × ℕ ↦
        (p.1.F.sort prodNatLe).filter fun e ↦ decide (e.1 = p.2 ∨ e.2 = p.2))
      (encPair encFinSimpleGraph encNat) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput
      (test := fun p e ↦ decide (e.1 = p.2 ∨ e.2 = p.2)) hF ?_
    have hp := ComputableInPolyTime.fst (encPair encFinSimpleGraph encNat) (encPair encNat encNat)
    have he := ComputableInPolyTime.snd (encPair encFinSimpleGraph encNat) (encPair encNat encNat)
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    exact (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq' he1 (hx.comp hp))
      (ComputableInPolyTime.decide_eq' he2 (hx.comp hp))).of_enc_eq fun _ ↦ by
      simp [Bool.decide_or]
  refine ((ComputableInPolyTime.length (encPair encNat encNat)).comp hfilt).of_enc_eq fun ⟨H,
    x⟩ ↦ ?_
  have hnodup : ((H.F.sort prodNatLe).filter fun e ↦ decide (e.1 = x ∨ e.2 = x)).Nodup :=
    (H.F.sort_nodup prodNatLe).filter _
  have hfin : ((H.F.sort prodNatLe).filter fun e ↦ decide (e.1 = x ∨ e.2 = x)).toFinset =
      H.F.filter fun e ↦ e.1 = x ∨ e.2 = x := by
    ext e; simp
  rw [FinSimpleGraph.deg, ← hfin, List.toFinset_card_of_nodup hnodup]
  rfl

private lemma list_all_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} {p : α × β → Bool}
    (hxs : ComputableInPolyTime xs encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun a ↦ (xs a).all fun b ↦ p (a, b)) encA encBool := by
  have hbad := ComputableInPolyTime.filterWithInput (test := fun a b ↦ !p (a, b)) hxs
    ((ComputableInPolyTime.bool_not.comp hp).of_enc_eq fun _ ↦ rfl)
  exact (ComputableInPolyTime.unary_eq' ((ComputableInPolyTime.length encB).comp hbad)
    (ComputableInPolyTime.const 0)).of_enc_eq fun a ↦ by
    congr 1
    simp only [Function.comp_apply, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      Bool.not_eq_true]
    by_cases hall : ∀ x ∈ xs a, (!p (a, x)) = false
    · rw [decide_eq_true hall]
      exact List.all_eq_true.mpr fun x hx ↦ by simpa using hall x hx
    · rw [decide_eq_false hall]
      cases h : (xs a).all (fun b ↦ p (a, b))
      · rfl
      · exact absurd (fun x hx ↦ by simp [List.all_eq_true.mp h x hx]) hall

private lemma list_any_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {xs : α → List β} {p : α × β → Bool}
    (hxs : ComputableInPolyTime xs encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun a ↦ (xs a).any fun b ↦ p (a, b)) encA encBool := by
  exact (ComputableInPolyTime.bool_not.comp
    (list_all_polyTime hxs (ComputableInPolyTime.bool_not.comp hp))).of_enc_eq fun a ↦ by
    congr 1
    cases h : (xs a).any (fun b ↦ p (a, b))
    · have hall : ((xs a).all fun b ↦ !p (a, b)) = true :=
        List.all_eq_true.mpr fun b hb ↦ by simp [List.any_eq_false.mp h b hb]
      simp [Function.comp_apply, hall]
    · obtain ⟨b, hb, hpb⟩ := List.any_eq_true.mp h
      have hall : ((xs a).all fun b ↦ !p (a, b)) = false :=
        List.all_eq_false.mpr ⟨b, hb, by simp [hpb]⟩
      simp [Function.comp_apply, hall]

/-- `litCode` is computable in polynomial time. -/
theorem computableInPolyTime_litCode :
    ComputableInPolyTime (fun p : ℕ × Bool ↦ litCode p.1 p.2)
      (encPair encNat encBool) encNat := by
  have hv := ComputableInPolyTime.fst encNat encBool
  have hb := ComputableInPolyTime.snd encNat encBool
  have h2v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hv
  have hbn : ComputableInPolyTime (fun p : ℕ × Bool ↦ if p.2 then 1 else 0)
      (encPair encNat encBool) encNat :=
    hb.ite' (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  exact (ComputableInPolyTime.binary_add' h2v hbn).of_enc_eq fun ⟨v, b⟩ ↦ by cases b <;> rfl

/-- `litForbidden` is computable in polynomial time. -/
theorem computableInPolyTime_litForbidden :
    ComputableInPolyTime (fun p : CNF ℕ × (ℕ × Bool) ↦ litForbidden p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair encNat encBool)) encBool := by
  unfold litForbidden
  let encCl := encList (encPair encNat encBool)
  have hφ : ComputableInPolyTime (fun p : CNF ℕ × (ℕ × Bool) ↦ (p.1 : List (Clause ℕ)))
      (encPair encCNF (encPair encNat encBool)) (encList encCl) :=
    ((ComputableInPolyTime.of_eq (f := fun φ : CNF ℕ ↦ (φ : List (Clause ℕ)))
      (encIn := encCNF) (encOut := encList encCl) fun _ ↦ rfl).comp
      (ComputableInPolyTime.fst encCNF (encPair encNat encBool))).of_enc_eq fun _ ↦ rfl
  let pred (q : (CNF ℕ × (ℕ × Bool)) × Clause ℕ) : Bool :=
    !q.2.isEmpty && q.2.all fun l ↦ decide (l = (q.1.2.1, !q.1.2.2))
  refine list_any_polyTime (p := pred) hφ ?_
  let encOuter := encPair (encPair encCNF (encPair encNat encBool)) encCl
  have hp := ComputableInPolyTime.fst (encPair encCNF (encPair encNat encBool)) encCl
  have hc := ComputableInPolyTime.snd (encPair encCNF (encPair encNat encBool)) encCl
  have hvb := (ComputableInPolyTime.snd encCNF (encPair encNat encBool)).comp hp
  have hv := (ComputableInPolyTime.fst encNat encBool).comp hvb
  have hb := (ComputableInPolyTime.snd encNat encBool).comp hvb
  have hne := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.length (encPair encNat encBool)).comp hc)
  have hall := list_all_polyTime
      (p := fun r : ((CNF ℕ × (ℕ × Bool)) × Clause ℕ) × Literal ℕ ↦
        decide (r.2 = (r.1.1.2.1, !r.1.1.2.2))) hc <| by
    have hpc := ComputableInPolyTime.fst encOuter (encPair encNat encBool)
    have hl := ComputableInPolyTime.snd encOuter (encPair encNat encBool)
    have hl1 := (ComputableInPolyTime.fst encNat encBool).comp hl
    have hl2 := (ComputableInPolyTime.snd encNat encBool).comp hl
    have heq1 := ComputableInPolyTime.decide_eq' hl1 (hv.comp hpc)
    have hnb := ComputableInPolyTime.bool_not.comp (hb.comp hpc)
    have heq2 := hnb.ite' hl2 (ComputableInPolyTime.bool_not.comp hl2)
    exact (ComputableInPolyTime.bool_and' heq1 heq2).of_enc_eq fun ⟨⟨⟨_, v, b⟩, _⟩, ⟨u, a⟩⟩ ↦ by
      cases a <;> cases b <;> simp
  exact (ComputableInPolyTime.bool_and' hne hall).of_enc_eq fun ⟨_, c⟩ ↦ by
    cases c <;> simp [pred]

/-- `twoCNFGuard` is computable in polynomial time. -/
theorem computableInPolyTime_twoCNFGuard :
    ComputableInPolyTime twoCNFGuard encCNF encBool := by
  unfold twoCNFGuard
  let encCl := encList (encPair encNat encBool)
  have hid : ComputableInPolyTime (fun φ : CNF ℕ ↦ (φ : List (Clause ℕ)))
      encCNF (encList encCl) := ComputableInPolyTime.of_eq fun _ ↦ rfl
  have h1 := list_all_polyTime hid <|
    ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encCNF encCl))
      (ComputableInPolyTime.const 2)
  have h2 := list_all_polyTime (p := fun q : CNF ℕ × Clause ℕ ↦ !q.2.isEmpty) hid <|
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
      ((ComputableInPolyTime.length (encPair encNat encBool)).comp
        (ComputableInPolyTime.snd encCNF encCl))).of_enc_eq fun ⟨_, c⟩ ↦ by cases c <;> simp
  have h3 := list_all_polyTime
      (p := fun q : CNF ℕ × ℕ ↦ !(litForbidden q.1 q.2 false && litForbidden q.1 q.2 true))
      SAT.computableInPolyTime_distinctVars <| by
    have hφ := ComputableInPolyTime.fst encCNF encNat
    have hv := ComputableInPolyTime.snd encCNF encNat
    have hf := computableInPolyTime_litForbidden.comp
      (hφ.prod (hv.prod (ComputableInPolyTime.const false)))
    have ht := computableInPolyTime_litForbidden.comp
      (hφ.prod (hv.prod (ComputableInPolyTime.const true)))
    exact (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and' hf ht)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' h1 h2) h3).of_enc_eq fun _ ↦ rfl

/-- `twoCNFGraph` is computable in polynomial time. -/
theorem computableInPolyTime_twoCNFGraph :
    ComputableInPolyTime twoCNFGraph encCNF encFinSimpleGraph := by
  have hd : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hverts : ComputableInPolyTime twoCNFVertices encCNF (encList encNat) := by
    unfold twoCNFVertices
    let fVert (φ : CNF ℕ) (v : ℕ) : List ℕ :=
      (if litForbidden φ v false then [] else [litCode v false]) ++
        (if litForbidden φ v true then [] else [litCode v true])
    have hfVert : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ fVert p.1 p.2)
        (encPair encCNF encNat) (encList encNat) := by
      have hφ := ComputableInPolyTime.fst encCNF encNat
      have hv := ComputableInPolyTime.snd encCNF encNat
      have mkLit (b : Bool) : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ ↦ if litForbidden p.1 p.2 b then [] else [litCode p.2 b])
          (encPair encCNF encNat) (encList encNat) :=
        ((computableInPolyTime_litForbidden.comp
          (hφ.prod (hv.prod (ComputableInPolyTime.const b)))).ite'
          (ComputableInPolyTime.const [])
          ((ComputableInPolyTime.cons encNat).comp
            ((computableInPolyTime_litCode.comp (hv.prod (ComputableInPolyTime.const b))).prod
              (ComputableInPolyTime.const [])))).of_enc_eq fun _ ↦ rfl
      exact ((ComputableInPolyTime.listAppend encNat).comp
        ((mkLit false).prod (mkLit true))).of_enc_eq fun _ ↦ rfl
    exact ((ComputableInPolyTime.flatten encNat).comp
      (ComputableInPolyTime.mapWithInput (f := fVert) hd hfVert)).of_enc_eq
      fun φ ↦ by simp [List.flatMap_def, fVert]
  let fVarE (φ : CNF ℕ) (v : ℕ) : List (ℕ × ℕ) :=
    if !litForbidden φ v false && !litForbidden φ v true then
      [(litCode v false, litCode v true)]
    else []
  have hvarEdges : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.flatMap (fVarE φ))
      encCNF (encList (encPair encNat encNat)) := by
    have hfVarE : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ fVarE p.1 p.2)
        (encPair encCNF encNat) (encList (encPair encNat encNat)) := by
      have hφ := ComputableInPolyTime.fst encCNF encNat
      have hv := ComputableInPolyTime.snd encCNF encNat
      have hf := computableInPolyTime_litForbidden.comp
        (hφ.prod (hv.prod (ComputableInPolyTime.const false)))
      have ht := computableInPolyTime_litForbidden.comp
        (hφ.prod (hv.prod (ComputableInPolyTime.const true)))
      have hcond := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp hf) (ComputableInPolyTime.bool_not.comp ht)
      have hpair :=
        (computableInPolyTime_litCode.comp (hv.prod (ComputableInPolyTime.const false))).prod
          (computableInPolyTime_litCode.comp (hv.prod (ComputableInPolyTime.const true)))
      exact (hcond.ite'
        ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
          (hpair.prod (ComputableInPolyTime.const [])))
        (ComputableInPolyTime.const [])).of_enc_eq fun _ ↦ rfl
    exact ((ComputableInPolyTime.flatten (encPair encNat encNat)).comp
      (ComputableInPolyTime.mapWithInput (f := fVarE) hd hfVarE)).of_enc_eq
      fun φ ↦ by simp [List.flatMap_def]
  have hclEdges : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.flatMap (twoCNFClauseEdges φ))
      encCNF (encList (encPair encNat encNat)) := by
    let encCl := encList (encPair encNat encBool)
    have hid : ComputableInPolyTime (fun φ : CNF ℕ ↦ (φ : List (Clause ℕ)))
        encCNF (encList encCl) := ComputableInPolyTime.of_eq fun _ ↦ rfl
    have hfCl : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ twoCNFClauseEdges p.1 p.2)
        (encPair encCNF encCl) (encList (encPair encNat encNat)) := by
      have hφ := ComputableInPolyTime.fst encCNF encCl
      have hc := ComputableInPolyTime.snd encCNF encCl
      have hlen2 := ComputableInPolyTime.unary_eq'
        ((ComputableInPolyTime.length (encPair encNat encBool)).comp hc)
        (ComputableInPolyTime.const 2)
      have hl1 := ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 0)
        ((0, false) : Literal ℕ)
      have hl2 := ComputableInPolyTime.listGetDWithInput hc (ComputableInPolyTime.const 1)
        ((0, false) : Literal ℕ)
      have hv1 := (ComputableInPolyTime.fst encNat encBool).comp hl1
      have hb1 := ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.snd encNat encBool).comp hl1)
      have hv2 := (ComputableInPolyTime.fst encNat encBool).comp hl2
      have hb2 := ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.snd encNat encBool).comp hl2)
      have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hv1 hv2)
      have hnf1 := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_litForbidden.comp (hφ.prod (hv1.prod hb1)))
      have hnf2 := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_litForbidden.comp (hφ.prod (hv2.prod hb2)))
      have hok := ComputableInPolyTime.bool_and' hlen2
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hnf1) hnf2)
      have hx := computableInPolyTime_litCode.comp (hv1.prod hb1)
      have hy := computableInPolyTime_litCode.comp (hv2.prod hb2)
      have hpair := (ComputableInPolyTime.binary_lt' hx hy).ite' (hx.prod hy) (hy.prod hx)
      refine (hok.ite'
        ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
          (hpair.prod (ComputableInPolyTime.const [])))
        (ComputableInPolyTime.const [])).of_enc_eq fun ⟨φ, c⟩ ↦ ?_
      match c with
      | [] => simp [twoCNFClauseEdges]
      | [_] => simp [twoCNFClauseEdges]
      | [l₁, l₂] =>
        simp only [twoCNFClauseEdges, List.length_cons, List.length_nil, decide_true,
          Bool.true_and, List.getD_cons_zero, List.getD_cons_succ, decide_not, Function.comp_apply]
        by_cases hcond : (!decide (l₁.1 = l₂.1) && !litForbidden φ l₁.1 (!l₁.2) &&
            !litForbidden φ l₂.1 (!l₂.2)) = true
        · have hcond' : ((!decide (l₁.1 = l₂.1) && !litForbidden φ l₁.1 (!l₁.2)) &&
              !litForbidden φ l₂.1 (!l₂.2)) = true := by simpa [Bool.and_assoc] using hcond
          simp only [hcond', ↓reduceIte]
          by_cases hlt : litCode l₁.1 (!l₁.2) < litCode l₂.1 (!l₂.2) <;> simp [hlt]
        · have hf := Bool.eq_false_iff.mpr hcond
          have hf' : ((!decide (l₁.1 = l₂.1) && !litForbidden φ l₁.1 (!l₁.2)) &&
              !litForbidden φ l₂.1 (!l₂.2)) = false := by simpa [Bool.and_assoc] using hf
          simp [hf']
      | _ :: _ :: _ :: _ => simp [twoCNFClauseEdges]
    exact ((ComputableInPolyTime.flatten (encPair encNat encNat)).comp
      (ComputableInPolyTime.mapWithInput (f := twoCNFClauseEdges) hid hfCl)).of_enc_eq
      fun φ ↦ by simp [List.flatMap_def]
  exact (computableInPolyTime_mkFinSimpleGraph.comp
    (hverts.prod ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (hvarEdges.prod hclEdges)))).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2209_11177
