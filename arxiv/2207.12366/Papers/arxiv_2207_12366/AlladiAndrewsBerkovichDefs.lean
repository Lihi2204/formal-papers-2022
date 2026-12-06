module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge

/-!
# Definitions & Level-Color Characterization for the Alladi–Andrews–Berkovich Identity

Combinatorial predicates (`IsAABMuOverpartition`, `IsAABPairVerbatim`, `IsAABPair`,
`IsAABPairNoGap`), `(k, t)` level-color encoding (`toAABLevelColor`, `ofAABLevelColor`,
`aabLevelStep`), and the `n = 10` disproof of the verbatim bound (`aab_verbatim_false_at_ten`)
for Section 5 (`\label{theo:AAB}`, lines 424–437) of Isaac Konan,
*The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition

/-! ### Overpartition Frequency Predicate for `μ` -/

/-- An overpartition `μ` of `m` satisfies the Alladi–Andrews–Berkovich frequency conditions if
`μ ∈ overpartitions m`, neither `1` nor `2` occurs overlined, and all five congruence-restricted
sliding-window sums of `unbarredFreq μ` and `barredFreq μ` are at most `1` for every `i ≥ 1`. -/
def IsAABMuOverpartition {m : ℕ} (μ : Partition m × Finset ℕ) : Prop :=
  μ ∈ overpartitions m ∧ (barredFreq μ 1 = 0 ∧ barredFreq μ 2 = 0) ∧
    (∀ i, 1 ≤ i → (i % 5 = 2 ∨ i % 5 = 3) →
      unbarredFreq μ i + barredFreq μ i + unbarredFreq μ (i + 1) + barredFreq μ (i + 1) +
        unbarredFreq μ (i + 2) + barredFreq μ (i + 2) + unbarredFreq μ (i + 3) +
        barredFreq μ (i + 3) + unbarredFreq μ (i + 4) + barredFreq μ (i + 4) ≤ 1) ∧
    (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 4) →
      unbarredFreq μ i + barredFreq μ (i - 1) + barredFreq μ i + unbarredFreq μ (i + 1) +
        barredFreq μ (i + 1) + unbarredFreq μ (i + 2) + barredFreq μ (i + 2) +
        unbarredFreq μ (i + 3) + barredFreq μ (i + 3) + unbarredFreq μ (i + 4) ≤ 1) ∧
    (∀ i, 1 ≤ i → i % 5 = 0 →
      unbarredFreq μ i + unbarredFreq μ (i + 1) + barredFreq μ i + barredFreq μ (i + 1) +
        unbarredFreq μ (i + 2) + barredFreq μ (i + 2) + unbarredFreq μ (i + 3) +
        barredFreq μ (i + 3) + unbarredFreq μ (i + 4) + barredFreq μ (i + 4) +
        unbarredFreq μ (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) →
      barredFreq μ i + unbarredFreq μ (i + 1) + barredFreq μ (i + 1) + unbarredFreq μ (i + 2) +
        barredFreq μ (i + 2) + unbarredFreq μ (i + 3) + barredFreq μ (i + 3) +
        unbarredFreq μ (i + 4) + barredFreq μ (i + 4) + unbarredFreq μ (i + 5) +
        barredFreq μ (i + 5) ≤ 1) ∧
    (∀ i, 1 ≤ i → (i % 5 = 0 ∨ i % 5 = 3) →
      barredFreq μ i + barredFreq μ (i + 1) + unbarredFreq μ (i + 2) + barredFreq μ (i + 2) +
        unbarredFreq μ (i + 3) + barredFreq μ (i + 3) + unbarredFreq μ (i + 4) +
        barredFreq μ (i + 4) + unbarredFreq μ (i + 5) + unbarredFreq μ (i + 6) +
        barredFreq μ (i + 5) ≤ 1)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsAABMuOverpartition`. -/
theorem isAABMuOverpartition_def {m : ℕ} (μ : Partition m × Finset ℕ) :
    IsAABMuOverpartition μ ↔
      μ ∈ overpartitions m ∧ (barredFreq μ 1 = 0 ∧ barredFreq μ 2 = 0) ∧
        (∀ i, 1 ≤ i → (i % 5 = 2 ∨ i % 5 = 3) →
          unbarredFreq μ i + barredFreq μ i + unbarredFreq μ (i + 1) + barredFreq μ (i + 1) +
            unbarredFreq μ (i + 2) + barredFreq μ (i + 2) + unbarredFreq μ (i + 3) +
            barredFreq μ (i + 3) + unbarredFreq μ (i + 4) + barredFreq μ (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 4) →
          unbarredFreq μ i + barredFreq μ (i - 1) + barredFreq μ i + unbarredFreq μ (i + 1) +
            barredFreq μ (i + 1) + unbarredFreq μ (i + 2) + barredFreq μ (i + 2) +
            unbarredFreq μ (i + 3) + barredFreq μ (i + 3) + unbarredFreq μ (i + 4) ≤ 1) ∧
        (∀ i, 1 ≤ i → i % 5 = 0 →
          unbarredFreq μ i + unbarredFreq μ (i + 1) + barredFreq μ i + barredFreq μ (i + 1) +
            unbarredFreq μ (i + 2) + barredFreq μ (i + 2) + unbarredFreq μ (i + 3) +
            barredFreq μ (i + 3) + unbarredFreq μ (i + 4) + barredFreq μ (i + 4) +
            unbarredFreq μ (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 4) →
          barredFreq μ i + unbarredFreq μ (i + 1) + barredFreq μ (i + 1) + unbarredFreq μ (i + 2) +
            barredFreq μ (i + 2) + unbarredFreq μ (i + 3) + barredFreq μ (i + 3) +
            unbarredFreq μ (i + 4) + barredFreq μ (i + 4) + unbarredFreq μ (i + 5) +
            barredFreq μ (i + 5) ≤ 1) ∧
        (∀ i, 1 ≤ i → (i % 5 = 0 ∨ i % 5 = 3) →
          barredFreq μ i + barredFreq μ (i + 1) + unbarredFreq μ (i + 2) + barredFreq μ (i + 2) +
            unbarredFreq μ (i + 3) + barredFreq μ (i + 3) + unbarredFreq μ (i + 4) +
            barredFreq μ (i + 4) + unbarredFreq μ (i + 5) + unbarredFreq μ (i + 6) +
            barredFreq μ (i + 5) ≤ 1) :=
  Iff.rfl

/-- Every overpartition satisfying `IsAABMuOverpartition` is a distinct overpartition. -/
theorem IsAABMuOverpartition.isDistinctOverpartition {m : ℕ} {μ : Partition m × Finset ℕ}
    (hμ : IsAABMuOverpartition μ) : IsDistinctOverpartition μ := by
  rcases hμ with ⟨hmem, _, h23, h14, h0, _, _⟩
  refine isDistinctOverpartition_iff_freq.mpr ⟨hmem, fun i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [barredFreq_zero_of_mem hmem]
  · rcases (by omega : i % 5 = 0 ∨ (i % 5 = 1 ∨ i % 5 = 4) ∨ (i % 5 = 2 ∨ i % 5 = 3)) with
      hr0 | hr14 | hr23
    · have := h0 i hi hr0; omega
    · have := h14 i hi hr14; omega
    · have := h23 i hi hr23; omega

/-- Under `IsAABMuOverpartition μ`, `1 ∈ μ.1.parts` iff `unbarredFreq μ 1 = 1`. -/
theorem one_mem_parts_iff_unbarredFreq_eq_one {m : ℕ} {μ : Partition m × Finset ℕ}
    (hμ : IsAABMuOverpartition μ) : 1 ∈ μ.1.parts ↔ unbarredFreq μ 1 = 1 := by
  have hle := (isDistinctOverpartition_iff_freq.mp hμ.isDistinctOverpartition).2 1
  rcases hμ with ⟨hmem, ⟨hb1, _⟩, _⟩
  have hcnt : unbarredFreq μ 1 = μ.1.parts.count 1 := by
    have := unbarredFreq_add_barredFreq_of_mem hmem 1; omega
  rw [hcnt]
  exact ⟨fun h1 ↦ by have := Multiset.count_pos.mpr h1; omega,
    fun h1 ↦ Multiset.count_pos.mp (by omega)⟩

/-! ### Public `(k, t)` Level-Color Characterization of `IsAABMuOverpartition` -/

/-- Whether `t : Fin 10` is one of the four primary colors `3, 6, 8, 9` (`A, B, C, D`). -/
@[expose] def aabIsPrimary (t : Fin 10) : Bool := t.1 == 3 || t.1 == 6 || t.1 == 8 || t.1 == 9

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabIsPrimary`. -/
theorem aabIsPrimary_def (t : Fin 10) :
    aabIsPrimary t = (t.1 == 3 || t.1 == 6 || t.1 == 8 || t.1 == 9) := rfl

/-- Encode a tagged positive part `(p, b)` (`(p, b) ∉ {(1, true), (2, true)}`) as `(k, t)`. -/
@[expose] def toAABLevelColor (x : ℕ × Bool) : ℕ × Fin 10 :=
  let p := x.1
  if x.2 then
    if p % 5 = 3 then ((p + 7) / 5, ⟨0, by decide⟩)
    else if p % 5 = 4 then ((p + 6) / 5, ⟨1, by decide⟩)
    else if p % 5 = 0 then (p / 5 + 1, ⟨4, by decide⟩)
    else if p % 5 = 1 then ((p + 4) / 5, ⟨5, by decide⟩) else ((p + 3) / 5, ⟨7, by decide⟩)
  else
    if p % 5 = 0 then (p / 5 + 1, ⟨2, by decide⟩)
    else if p % 5 = 1 then ((p + 4) / 5, ⟨3, by decide⟩)
    else if p % 5 = 2 then ((p + 3) / 5, ⟨6, by decide⟩)
    else if p % 5 = 3 then ((p + 2) / 5, ⟨8, by decide⟩) else ((p + 1) / 5, ⟨9, by decide⟩)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.toAABLevelColor`. -/
theorem toAABLevelColor_def (x : ℕ × Bool) :
    toAABLevelColor x =
      let p := x.1
      if x.2 then
        if p % 5 = 3 then ((p + 7) / 5, ⟨0, by decide⟩)
        else if p % 5 = 4 then ((p + 6) / 5, ⟨1, by decide⟩)
        else if p % 5 = 0 then (p / 5 + 1, ⟨4, by decide⟩)
        else if p % 5 = 1 then ((p + 4) / 5, ⟨5, by decide⟩) else ((p + 3) / 5, ⟨7, by decide⟩)
      else
        if p % 5 = 0 then (p / 5 + 1, ⟨2, by decide⟩)
        else if p % 5 = 1 then ((p + 4) / 5, ⟨3, by decide⟩)
        else if p % 5 = 2 then ((p + 3) / 5, ⟨6, by decide⟩)
        else if p % 5 = 3 then ((p + 2) / 5, ⟨8, by decide⟩) else ((p + 1) / 5, ⟨9, by decide⟩) :=
  rfl

/-- Inverse of `toAABLevelColor`, sending a valid `(k, t)` back to `(p, b) : ℕ × Bool`. -/
@[expose] def ofAABLevelColor (kt : ℕ × Fin 10) : ℕ × Bool :=
  let k := kt.1
  match kt.2.1 with
  | 0 => (5 * k - 7, true) | 1 => (5 * k - 6, true) | 2 => (5 * k - 5, false)
  | 3 => (5 * k - 4, false) | 4 => (5 * k - 5, true) | 5 => (5 * k - 4, true)
  | 6 => (5 * k - 3, false) | 7 => (5 * k - 3, true) | 8 => (5 * k - 2, false)
  | 9 => (5 * k - 1, false) | _ => (0, false)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.ofAABLevelColor`. -/
theorem ofAABLevelColor_def (kt : ℕ × Fin 10) :
    ofAABLevelColor kt =
      let k := kt.1
      match kt.2.1 with
      | 0 => (5 * k - 7, true) | 1 => (5 * k - 6, true) | 2 => (5 * k - 5, false)
      | 3 => (5 * k - 4, false) | 4 => (5 * k - 5, true) | 5 => (5 * k - 4, true)
      | 6 => (5 * k - 3, false) | 7 => (5 * k - 3, true) | 8 => (5 * k - 2, false)
      | 9 => (5 * k - 1, false) | _ => (0, false) :=
  rfl

/-- Adjacent transition rule on `(k, t) : ℕ × Fin 10` characterizing `IsAABMuOverpartition`. -/
@[expose] def aabLevelStep (u v : ℕ × Fin 10) : Prop :=
  u.1 + 2 ≤ v.1 ∨ (v.1 = u.1 + 1 ∧ (if aabIsPrimary u.2 then u.2 ≤ v.2 else u.2 < v.2))

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabLevelStep`. -/
theorem aabLevelStep_def (u v : ℕ × Fin 10) :
    aabLevelStep u v ↔
      u.1 + 2 ≤ v.1 ∨ (v.1 = u.1 + 1 ∧ (if aabIsPrimary u.2 then u.2 ≤ v.2 else u.2 < v.2)) :=
  Iff.rfl

/-- Computable decidability of `Papers.arxiv_2207_12366.aabLevelStep`. -/
instance instDecidableRelAABLevelStep : DecidableRel aabLevelStep :=
  fun u v ↦ inferInstanceAs <| Decidable (u.1 + 2 ≤ v.1 ∨ _)

/-- Level lower bound and left-inverse property of `ofAABLevelColor ∘ toAABLevelColor`. -/
theorem ofAABLevelColor_toAABLevelColor {x : ℕ × Bool} (hpos : 0 < x.1)
    (hvalid : ¬ (x.2 = true ∧ (x.1 = 1 ∨ x.1 = 2))) :
    (if aabIsPrimary (toAABLevelColor x).2 then 1 ≤ (toAABLevelColor x).1
      else 2 ≤ (toAABLevelColor x).1) ∧ ofAABLevelColor (toAABLevelColor x) = x := by
  rcases x with ⟨p, b⟩; dsimp only at hpos hvalid ⊢
  cases b
  · dsimp [toAABLevelColor]
    rcases (by omega : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) with
      h | h | h | h | h <;> simp [h, aabIsPrimary, ofAABLevelColor] <;> omega
  · simp only [true_and, not_or] at hvalid; dsimp [toAABLevelColor]
    rcases (by omega : p % 5 = 3 ∨ p % 5 = 4 ∨ p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2) with
      h | h | h | h | h <;> simp [h, aabIsPrimary, ofAABLevelColor] <;> omega

/-- `toAABLevelColor` left-inverts `ofAABLevelColor` on valid `(k, t)` pairs. -/
theorem toAABLevelColor_ofAABLevelColor {kt : ℕ × Fin 10}
    (hk : if aabIsPrimary kt.2 then 1 ≤ kt.1 else 2 ≤ kt.1) :
    0 < (ofAABLevelColor kt).1 ∧
      ¬ ((ofAABLevelColor kt).2 = true ∧
        ((ofAABLevelColor kt).1 = 1 ∨ (ofAABLevelColor kt).1 = 2)) ∧
      toAABLevelColor (ofAABLevelColor kt) = kt := by
  rcases kt with ⟨k, ⟨t, ht⟩⟩
  have hk' : if t = 3 ∨ t = 6 ∨ t = 8 ∨ t = 9 then 1 ≤ k else 2 ≤ k := by
    simpa [aabIsPrimary, Bool.or_eq_true, beq_iff_eq, or_assoc] using hk
  interval_cases t <;> simp at hk' <;> simp only [ofAABLevelColor] <;>
    dsimp [toAABLevelColor] <;> split_ifs <;> simp_all <;> omega

/-- Transitivity of `aabLevelStep`: two consecutive steps increase the level by at least `2`. -/
theorem aabLevelStep_trans {u v w : ℕ × Fin 10} (huv : aabLevelStep u v)
    (hvw : aabLevelStep v w) : aabLevelStep u w := by
  have h1 : u.1 + 1 ≤ v.1 := by rcases huv with h | ⟨h, _⟩ <;> omega
  have h2 : v.1 + 1 ≤ w.1 := by rcases hvw with h | ⟨h, _⟩ <;> omega
  exact Or.inl (by omega)

/-- Any single `aabLevelStep` between valid `(k, t)` pairs strictly increases part size. -/
theorem fst_ofAABLevelColor_lt_of_step {u v : ℕ × Fin 10}
    (hu : if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1) (hstep : aabLevelStep u v) :
    (ofAABLevelColor u).1 < (ofAABLevelColor v).1 := by
  rcases u with ⟨k₁, ⟨t₁, ht₁⟩⟩; rcases v with ⟨k₂, ⟨t₂, ht₂⟩⟩
  have hk₁ : if t₁ = 3 ∨ t₁ = 6 ∨ t₁ = 8 ∨ t₁ = 9 then 1 ≤ k₁ else 2 ≤ k₁ := by
    simpa [aabIsPrimary, Bool.or_eq_true, beq_iff_eq, or_assoc] using hu
  rcases hstep with hk2 | ⟨rfl, hcol⟩
  · interval_cases t₁ <;> interval_cases t₂ <;> simp at hk₁ <;>
      simp only [ofAABLevelColor] <;> omega
  · have hcol' : if t₁ = 3 ∨ t₁ = 6 ∨ t₁ = 8 ∨ t₁ = 9 then t₁ ≤ t₂ else t₁ < t₂ := by
      simpa [aabIsPrimary, Bool.or_eq_true, beq_iff_eq, Fin.le_def, Fin.lt_def, or_assoc] using hcol
    interval_cases t₁ <;> interval_cases t₂ <;> simp at hk₁ hcol' <;>
      simp only [ofAABLevelColor] <;> omega

/-- For a transitive relation `R`, `List.IsChain R` is equivalent to `List.Pairwise R`. -/
theorem isChain_iff_pairwise_of_trans {α : Type*} (R : α → α → Prop)
    (htr : ∀ {a b c}, R a b → R b c → R a c) : ∀ l : List α, l.IsChain R ↔ l.Pairwise R
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    rw [List.isChain_cons_cons, List.pairwise_cons, isChain_iff_pairwise_of_trans R htr (b :: t),
      List.pairwise_cons]
    exact ⟨fun ⟨hab, hbt, ht⟩ ↦ ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hab)
      (fun hzt ↦ htr hab (hbt z hzt)), hbt, ht⟩,
      fun ⟨habt, hbt, ht⟩ ↦ ⟨habt b List.mem_cons_self, hbt, ht⟩⟩

private def winActive (c r : ℕ) : Bool :=
  match c with
  | 0 => r == 2 || r == 3 | 1 => r == 1 || r == 4 | 2 => r == 0
  | 3 => r == 1 || r == 2 || r == 4 | _ => r == 0 || r == 3

private def winList (c i : ℕ) : List (ℕ × Bool) :=
  match c with
  | 0 => [(i, false), (i, true), (i + 1, false), (i + 1, true), (i + 2, false), (i + 2, true),
          (i + 3, false), (i + 3, true), (i + 4, false), (i + 4, true)]
  | 1 => [(i, false), (i - 1, true), (i, true), (i + 1, false), (i + 1, true), (i + 2, false),
          (i + 2, true), (i + 3, false), (i + 3, true), (i + 4, false)]
  | 2 => [(i, false), (i + 1, false), (i, true), (i + 1, true), (i + 2, false), (i + 2, true),
          (i + 3, false), (i + 3, true), (i + 4, false), (i + 4, true), (i + 5, false)]
  | 3 => [(i, true), (i + 1, false), (i + 1, true), (i + 2, false), (i + 2, true), (i + 3, false),
          (i + 3, true), (i + 4, false), (i + 4, true), (i + 5, false), (i + 5, true)]
  | _ => [(i, true), (i + 1, true), (i + 2, false), (i + 2, true), (i + 3, false), (i + 3, true),
          (i + 4, false), (i + 4, true), (i + 5, false), (i + 6, false), (i + 5, true)]

private def memWinBool (c i : ℕ) (z : ℕ × Bool) : Bool :=
  match c with
  | 0 => Nat.ble i z.1 && Nat.ble z.1 (i + 4)
  | 1 => if z.2 then Nat.ble (i - 1) z.1 && Nat.ble z.1 (i + 3)
         else Nat.ble i z.1 && Nat.ble z.1 (i + 4)
  | 2 => if z.2 then Nat.ble i z.1 && Nat.ble z.1 (i + 4) else Nat.ble i z.1 && Nat.ble z.1 (i + 5)
  | 3 => if z.2 then Nat.ble i z.1 && Nat.ble z.1 (i + 5)
         else Nat.ble (i + 1) z.1 && Nat.ble z.1 (i + 5)
  | _ => if z.2 then Nat.ble i z.1 && Nat.ble z.1 (i + 5)
         else Nat.ble (i + 2) z.1 && Nat.ble z.1 (i + 6)

private def sameWindowAt (i : ℕ) (x y : ℕ × Bool) : Bool :=
  !(i == 0) &&
    (List.range 5).any fun c ↦ winActive c (i % 5) && memWinBool c i x && memWinBool c i y

private def localWindowHit (x y : ℕ × Bool) : Bool :=
  (List.range 8).any fun off ↦ Nat.ble off x.1 && sameWindowAt (x.1 + 1 - off) x y

private theorem memWinBool_iff (c : Fin 5) (i : ℕ) (z : ℕ × Bool) :
    memWinBool c.1 i z = true ↔ z ∈ winList c.1 i := by
  rcases c with ⟨cv, hcv⟩; rcases z with ⟨pz, bz⟩
  interval_cases cv <;> cases bz <;>
    simp only [memWinBool, winList, Bool.and_eq_true, Nat.ble_eq, List.mem_cons, List.not_mem_nil,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_true, and_false,
      or_false, false_or] <;> omega

private theorem sameWindowAt_iff (i : ℕ) (x y : ℕ × Bool) :
    sameWindowAt i x y = true ↔
      1 ≤ i ∧ ∃ c : Fin 5,
        winActive c.1 (i % 5) = true ∧ x ∈ winList c.1 i ∧ y ∈ winList c.1 i := by
  have hi_iff : (!(i == 0)) = true ↔ 1 ≤ i := by cases i <;> simp
  simp only [sameWindowAt, Bool.and_eq_true, List.any_eq_true, List.mem_range, hi_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨c, hc, h⟩ ↦
      ⟨⟨c, hc⟩, h.1.1, (memWinBool_iff ⟨c, hc⟩ i x).mp h.1.2, (memWinBool_iff ⟨c, hc⟩ i y).mp h.2⟩,
    fun ⟨c, ha, hx, hy⟩ ↦
      ⟨c.1, c.2, ⟨ha, (memWinBool_iff c i x).mpr hx⟩, (memWinBool_iff c i y).mpr hy⟩⟩

private theorem sameWindowAt_bounds {i : ℕ} {x y : ℕ × Bool} (h : sameWindowAt i x y = true) :
    1 ≤ i ∧ i - 1 ≤ x.1 ∧ x.1 ≤ i + 6 ∧ i - 1 ≤ y.1 ∧ y.1 ≤ i + 6 := by
  obtain ⟨hi, c, _, hx, hy⟩ := (sameWindowAt_iff i x y).mp h
  have hb (z : ℕ × Bool) (hz : z ∈ winList c.1 i) : i - 1 ≤ z.1 ∧ z.1 ≤ i + 6 := by
    rcases c with ⟨c', hc'⟩; rcases z with ⟨pz, bz⟩
    interval_cases c' <;>
      simp only [winList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hz <;> omega
  exact ⟨hi, (hb x hx).1, (hb x hx).2, (hb y hy).1, (hb y hy).2⟩

private theorem sameWindowAt_imp_off {i : ℕ} {x y : ℕ × Bool} (h : sameWindowAt i x y = true) :
    localWindowHit x y = true := by
  obtain ⟨hi1, hxl, hxu, _, _⟩ := sameWindowAt_bounds h
  rw [localWindowHit, List.any_eq_true]
  refine ⟨x.1 + 1 - i, List.mem_range.mpr (by omega), ?_⟩
  simp only [Bool.and_eq_true, Nat.ble_eq, show x.1 + 1 - (x.1 + 1 - i) = i by omega]
  exact ⟨by omega, h⟩

private theorem localWindowHit_imp_exists {x y : ℕ × Bool} (h : localWindowHit x y = true) :
    ∃ i, sameWindowAt i x y = true := by
  obtain ⟨off, _, hoff⟩ := List.any_eq_true.mp h
  exact ⟨x.1 + 1 - off, (Bool.and_eq_true _ _).mp hoff |>.2⟩

private theorem step_iff_no_local_q0 :
    ∀ (r : Fin 5) (bx : Bool) (d : Fin 11) (by_ : Bool),
      let p1 := r.1; let p2 := p1 + 1 + d.1
      (0 < p1 → ¬ (bx = true ∧ (p1 = 1 ∨ p1 = 2)) →
        decide (aabLevelStep (toAABLevelColor (p1, bx)) (toAABLevelColor (p2, by_))) =
          !localWindowHit (p1, bx) (p2, by_)) := by
  intro r bx; cases bx <;> revert r <;> decide

private theorem step_iff_no_local_q1 :
    ∀ (r : Fin 5) (bx : Bool) (d : Fin 11) (by_ : Bool),
      let p1 := 5 + r.1; let p2 := p1 + 1 + d.1
      decide (aabLevelStep (toAABLevelColor (p1, bx)) (toAABLevelColor (p2, by_))) =
        !localWindowHit (p1, bx) (p2, by_) := by
  intro r bx; cases bx <;> revert r <;> decide

private theorem step_iff_no_local_q2 :
    ∀ (r : Fin 5) (bx : Bool) (d : Fin 11) (by_ : Bool),
      let p1 := 10 + r.1; let p2 := p1 + 1 + d.1
      decide (aabLevelStep (toAABLevelColor (p1, bx)) (toAABLevelColor (p2, by_))) =
        !localWindowHit (p1, bx) (p2, by_) := by
  intro r bx; cases bx <;> revert r <;> decide

private theorem toAABLevelColor_shift5 (k p : ℕ) (b : Bool) :
    toAABLevelColor (5 * k + p, b) =
      ((toAABLevelColor (p, b)).1 + k, (toAABLevelColor (p, b)).2) := by
  have hmod : (5 * k + p) % 5 = p % 5 := by omega
  cases b <;> dsimp [toAABLevelColor] <;> rw [hmod] <;> split_ifs <;> exact Prod.ext (by omega) rfl

private theorem sameWindowAt_shift5 (k i : ℕ) (hi : 1 ≤ i) (x y : ℕ × Bool) :
    sameWindowAt (5 * k + i) (5 * k + x.1, x.2) (5 * k + y.1, y.2) = sameWindowAt i x y := by
  have hm (c : ℕ) (z : ℕ × Bool) :
      memWinBool c (5 * k + i) (5 * k + z.1, z.2) = memWinBool c i z := by
    rcases z with ⟨pz, b⟩
    rcases c with _ | _ | _ | _ | c <;> cases b <;> rw [Bool.eq_iff_iff] <;>
      simp only [memWinBool, Bool.and_eq_true, Nat.ble_eq, Bool.false_eq_true, ↓reduceIte] <;> omega
  have h01 : (5 * k + i == 0) = false := beq_false_of_ne (by omega)
  have h02 : (i == 0) = false := beq_false_of_ne (by omega)
  simp only [sameWindowAt, h01, h02, show (5 * k + i) % 5 = i % 5 by omega, hm]

private theorem aabLevelStep_iff_no_sameWindowAt {x y : ℕ × Bool} (hx : 0 < x.1)
    (hlt : x.1 < y.1) (hvx : ¬ (x.2 = true ∧ (x.1 = 1 ∨ x.1 = 2)))
    (hvy : ¬ (y.2 = true ∧ (y.1 = 1 ∨ y.1 = 2))) :
    aabLevelStep (toAABLevelColor x) (toAABLevelColor y) ↔ ∀ i, sameWindowAt i x y = false := by
  have hiff_local : aabLevelStep (toAABLevelColor x) (toAABLevelColor y) ↔
      localWindowHit x y = false := by
    by_cases hd : 11 ≤ y.1 - (x.1 + 1)
    · have hst : aabLevelStep (toAABLevelColor x) (toAABLevelColor y) := by
        have hkx : 5 * (toAABLevelColor x).1 ≤ x.1 + 7 := by
          have heqx := (ofAABLevelColor_toAABLevelColor hx hvx).2
          rcases hkt : toAABLevelColor x with ⟨kx, ⟨tx, htx⟩⟩; rw [hkt] at heqx
          interval_cases tx <;> simp only [ofAABLevelColor] at heqx <;>
            have := congrArg Prod.fst heqx <;> dsimp at this <;> omega
        have hky : y.1 ≤ 5 * (toAABLevelColor y).1 - 1 := by
          have heqy := (ofAABLevelColor_toAABLevelColor (by omega) hvy).2
          rcases hkt : toAABLevelColor y with ⟨ky, ⟨ty, hty⟩⟩; rw [hkt] at heqy
          interval_cases tx : ty <;> subst tx <;> simp only [ofAABLevelColor] at heqy <;>
            have := congrArg Prod.fst heqy <;> dsimp at this <;> omega
        exact Or.inl (by omega)
      have hnw : localWindowHit x y = false := Bool.eq_false_iff.mpr fun hh ↦ by
        obtain ⟨i, hi⟩ := localWindowHit_imp_exists hh
        obtain ⟨_, _, _, _, _⟩ := sameWindowAt_bounds hi; omega
      simp [hst, hnw]
    · push Not at hd
      let d : Fin 11 := ⟨y.1 - (x.1 + 1), hd⟩
      let r : Fin 5 := ⟨x.1 % 5, Nat.mod_lt _ (by decide)⟩
      have dec_iff {P : Prop} [Decidable P] {b : Bool} (h : decide P = !b) : P ↔ b = false := by
        cases hb : b <;> simpa [hb] using h
      rcases hq : x.1 / 5 with _ | _ | q'
      · have hx_eq : x.1 = r.1 := by dsimp [r]; omega
        rw [show x = (r.1, x.2) from Prod.ext hx_eq rfl,
          show y = (r.1 + 1 + d.1, y.2) from Prod.ext (by dsimp [d]; omega) rfl]
        exact dec_iff (step_iff_no_local_q0 r x.2 d y.2 (by omega) (by simpa [hx_eq] using hvx))
      · rw [show x = (5 + r.1, x.2) from Prod.ext (by dsimp [r]; omega) rfl,
          show y = (5 + r.1 + 1 + d.1, y.2) from Prod.ext (by dsimp [d, r]; omega) rfl]
        exact dec_iff (step_iff_no_local_q1 r x.2 d y.2)
      · let p1 := 10 + r.1; let p2 := p1 + 1 + d.1
        have hxk : x = (5 * q' + p1, x.2) := Prod.ext (by dsimp only [p1, r]; omega) rfl
        have hyk : y = (5 * q' + p2, y.2) := Prod.ext (by dsimp only [p1, p2, d, r]; omega) rfl
        have hst_eq : aabLevelStep (toAABLevelColor x) (toAABLevelColor y) ↔
            aabLevelStep (toAABLevelColor (p1, x.2)) (toAABLevelColor (p2, y.2)) := by
          rw [hxk, hyk, toAABLevelColor_shift5 q' p1, toAABLevelColor_shift5 q' p2]
          dsimp [aabLevelStep]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by omega)) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h2⟩),
            fun h ↦ h.elim (fun h1 ↦ Or.inl (by omega)) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h2⟩)⟩
        have hloc_eq : localWindowHit x y = localWindowHit (p1, x.2) (p2, y.2) := by
          rw [hxk, hyk, Bool.eq_iff_iff]; dsimp [localWindowHit]
          rw [List.any_eq_true, List.any_eq_true]
          refine exists_congr fun off ↦ and_congr_right fun hoff ↦ ?_
          rw [List.mem_range] at hoff
          rw [Nat.ble_eq.mpr (by dsimp only [p1]; omega : off ≤ 5 * q' + p1),
            Nat.ble_eq.mpr (by dsimp only [p1]; omega : off ≤ p1), Bool.true_and, Bool.true_and,
            show 5 * q' + p1 + 1 - off = 5 * q' + (p1 + 1 - off) by dsimp only [p1]; omega,
            sameWindowAt_shift5 q' (p1 + 1 - off) (by dsimp only [p1]; omega) (p1, x.2) (p2, y.2)]
        rw [hst_eq, hloc_eq]; exact dec_iff (step_iff_no_local_q2 r x.2 d y.2)
  rw [hiff_local]
  exact ⟨fun h i ↦ Bool.eq_false_iff.mpr fun hi ↦
      Bool.false_ne_true (h.symm.trans (sameWindowAt_imp_off hi)),
    fun h ↦ Bool.eq_false_iff.mpr fun hl ↦ by
      obtain ⟨i, hi⟩ := localWindowHit_imp_exists hl
      exact Bool.false_ne_true ((h i).symm.trans hi)⟩

private theorem sum_ite_mem_le_one_iff {l W : List (ℕ × Bool)}
    (hl : l.Pairwise (fun a b ↦ a.1 < b.1)) (hW : W.Nodup) :
    (W.map fun z ↦ if z ∈ l then 1 else 0).sum ≤ 1 ↔
      ∀ a ∈ l, ∀ b ∈ l, a.1 < b.1 → ¬ (a ∈ W ∧ b ∈ W) := by
  have hsum : (W.map fun z ↦ if z ∈ l then 1 else 0).sum = (W.toFinset.filter (· ∈ l)).card := by
    rw [← List.sum_toFinset _ hW, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum, Finset.card_le_one]
  refine ⟨fun hcard a hal b hbl hab ⟨haW, hbW⟩ ↦ ?_, fun hno a ha b hb ↦ ?_⟩
  · have heq := hcard a (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr haW, hal⟩)
      b (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hbW, hbl⟩)
    subst heq; exact Nat.lt_irrefl _ hab
  · obtain ⟨haW, hal⟩ := Finset.mem_filter.mp ha; obtain ⟨hbW, hbl⟩ := Finset.mem_filter.mp hb
    rw [List.mem_toFinset] at haW hbW; by_contra hne
    have hfst_ne : a.1 ≠ b.1 := fun hfeq ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hal; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbl
      rw [List.pairwise_iff_getElem] at hl
      rcases lt_or_gt_of_ne (fun e : i = j ↦ hne (by subst e; rfl)) with hij | hji
      · exact Nat.ne_of_lt (hl i j hi hj hij) hfeq
      · exact Nat.ne_of_lt (hl j i hj hi hji) hfeq.symm
    exact (lt_or_gt_of_ne hfst_ne).elim (fun hab ↦ hno a hal b hbl hab ⟨haW, hbW⟩)
      (fun hba ↦ hno b hbl a hal hba ⟨hbW, haW⟩)

private theorem nodup_winList (c : Fin 5) {i : ℕ} (hi : 1 ≤ i) : (winList c.1 i).Nodup := by
  rcases c with ⟨cv, hcv⟩
  interval_cases cv <;>
    simp only [winList, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
      false_or, not_or, not_false_eq_true] <;> omega

/-- Level-color characterization of `IsAABMuOverpartition` on distinct overpartitions. -/
theorem isAABMuOverpartition_iff_distinct_levelStep {m : ℕ}
    (x : {μ : Partition m × Finset ℕ // IsDistinctOverpartition μ}) :
    IsAABMuOverpartition x.1 ↔
      (∀ a ∈ (distinctOverpartEquivList m x).1, ¬ (a.2 = true ∧ (a.1 = 1 ∨ a.1 = 2))) ∧
        ((distinctOverpartEquivList m x).1.map toAABLevelColor).IsChain aabLevelStep := by
  have hl_pw : (distinctOverpartEquivList m x).1.Pairwise (fun a b ↦ a.1 < b.1) :=
    (distinctOverpartEquivList m x).2.1
  have hl_pos : ∀ a ∈ (distinctOverpartEquivList m x).1, 0 < a.1 :=
    (distinctOverpartEquivList m x).2.2.1
  have hx_mem : x.1 ∈ overpartitions m := (isDistinctOverpartition_iff.mp x.2).1
  have hu := unbarredFreq_distinctOverpartEquivList x
  have hb := barredFreq_distinctOverpartEquivList x
  set l := (distinctOverpartEquivList m x).1
  have hsum_c (c : Fin 5) {i : ℕ} (hi : 1 ≤ i) :
      ((winList c.1 i).map fun z ↦ if z ∈ l then 1 else 0).sum ≤ 1 ↔
        ∀ a ∈ l, ∀ b ∈ l, a.1 < b.1 → ¬ (a ∈ winList c.1 i ∧ b ∈ winList c.1 i) :=
    sum_ite_mem_le_one_iff hl_pw (nodup_winList c hi)
  rw [isChain_iff_pairwise_of_trans aabLevelStep aabLevelStep_trans, List.pairwise_map]
  constructor
  · rintro ⟨_, ⟨hb1, hb2⟩, c23, c14, c0, c124, c03⟩
    have hvalid : ∀ a ∈ l, ¬ (a.2 = true ∧ (a.1 = 1 ∨ a.1 = 2)) := by
      rw [hb 1] at hb1; rw [hb 2] at hb2
      rintro ⟨p, b⟩ hmem ⟨rfl, rfl | rfl⟩
      · simp only [hmem, ↓reduceIte, one_ne_zero] at hb1
      · simp only [hmem, ↓reduceIte, one_ne_zero] at hb2
    refine ⟨hvalid, List.pairwise_iff_getElem.mpr fun idx j hidx hj hij ↦ ?_⟩
    have ha := List.getElem_mem hidx; have hb' := List.getElem_mem hj
    have hlt := List.pairwise_iff_getElem.mp hl_pw idx j hidx hj hij
    refine (aabLevelStep_iff_no_sameWindowAt (hl_pos _ ha) hlt (hvalid _ ha) (hvalid _ hb')).mpr
      fun i ↦ Bool.eq_false_iff.mpr fun hs ↦ ?_
    obtain ⟨hi, ⟨cv, hcv⟩, hact, hw⟩ := (sameWindowAt_iff i _ _).mp hs
    interval_cases cv
    · have hc := c23 i hi (by simpa [winActive, Bool.or_eq_true, beq_iff_eq] using hact)
      exact (hsum_c ⟨0, hcv⟩ hi).mp (by simp only [winList, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hu, hb] at hc ⊢; omega) _ ha _ hb' hlt hw
    · have hc := c14 i hi (by simpa [winActive, Bool.or_eq_true, beq_iff_eq] using hact)
      exact (hsum_c ⟨1, hcv⟩ hi).mp (by simp only [winList, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hu, hb] at hc ⊢; omega) _ ha _ hb' hlt hw
    · have hc := c0 i hi (by simpa [winActive, beq_iff_eq] using hact)
      exact (hsum_c ⟨2, hcv⟩ hi).mp (by simp only [winList, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hu, hb] at hc ⊢; omega) _ ha _ hb' hlt hw
    · have hc := c124 i hi (by simpa [winActive, Bool.or_eq_true, beq_iff_eq, or_assoc] using hact)
      exact (hsum_c ⟨3, hcv⟩ hi).mp (by simp only [winList, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hu, hb] at hc ⊢; omega) _ ha _ hb' hlt hw
    · have hc := c03 i hi (by simpa [winActive, Bool.or_eq_true, beq_iff_eq] using hact)
      exact (hsum_c ⟨4, hcv⟩ hi).mp (by simp only [winList, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hu, hb] at hc ⊢; omega) _ ha _ hb' hlt hw
  · rintro ⟨hvalid, hpw⟩
    have hno_c (c : Fin 5) {i : ℕ} (hi : 1 ≤ i) (hact : winActive c.1 (i % 5) = true) :
        ((winList c.1 i).map fun z ↦ if z ∈ l then 1 else 0).sum ≤ 1 := by
      refine (hsum_c c hi).mpr fun a ha b hb' hab hw ↦ ?_
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb'
      rw [List.pairwise_iff_getElem] at hl_pw hpw
      have hij : idx < j := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
        · exact Nat.lt_irrefl _ hab
        · exact Nat.lt_asymm hab (hl_pw j idx hj hidx hji)
      exact Bool.eq_false_iff.mp ((aabLevelStep_iff_no_sameWindowAt (hl_pos _ ha) hab
        (hvalid _ ha) (hvalid _ hb')).mp (hpw idx j hidx hj hij) i)
        ((sameWindowAt_iff i _ _).mpr ⟨hi, c, hact, hw⟩)
    have hb12 : barredFreq x.1 1 = 0 ∧ barredFreq x.1 2 = 0 := by
      rw [hb 1, hb 2]
      simp [show (1, true) ∉ l from fun h ↦ hvalid _ h ⟨rfl, Or.inl rfl⟩,
        show (2, true) ∉ l from fun h ↦ hvalid _ h ⟨rfl, Or.inr rfl⟩]
    refine ⟨hx_mem, hb12, fun i hi hr ↦ ?_, fun i hi hr ↦ ?_, fun i hi hr ↦ ?_,
      fun i hi hr ↦ ?_, fun i hi hr ↦ ?_⟩
    · have hs := hno_c ⟨0, by decide⟩ hi (by simpa [winActive, Bool.or_eq_true, beq_iff_eq])
      simp only [winList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu,
        hb] at hs ⊢; omega
    · have hs := hno_c ⟨1, by decide⟩ hi (by simpa [winActive, Bool.or_eq_true, beq_iff_eq])
      simp only [winList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu,
        hb] at hs ⊢; omega
    · have hs := hno_c ⟨2, by decide⟩ hi (by simpa [winActive, beq_iff_eq])
      simp only [winList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu,
        hb] at hs ⊢; omega
    · have hs := hno_c ⟨3, by decide⟩ hi
        (by simpa [winActive, Bool.or_eq_true, beq_iff_eq, or_assoc])
      simp only [winList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu,
        hb] at hs ⊢; omega
    · have hs := hno_c ⟨4, by decide⟩ hi (by simpa [winActive, Bool.or_eq_true, beq_iff_eq])
      simp only [winList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hu,
        hb] at hs ⊢; omega

/-- Unconditional `(k, t)` level-color characterization of `IsAABMuOverpartition`. -/
theorem isAABMuOverpartition_iff_levelStep {m : ℕ} (μ : Partition m × Finset ℕ) :
    IsAABMuOverpartition μ ↔
      ∃ hμ : IsDistinctOverpartition μ,
        (∀ a ∈ (distinctOverpartEquivList m ⟨μ, hμ⟩).1, ¬ (a.2 = true ∧ (a.1 = 1 ∨ a.1 = 2))) ∧
          ((distinctOverpartEquivList m ⟨μ, hμ⟩).1.map toAABLevelColor).IsChain aabLevelStep :=
  ⟨fun h ↦ ⟨h.isDistinctOverpartition,
      (isAABMuOverpartition_iff_distinct_levelStep ⟨μ, h.isDistinctOverpartition⟩).mp h⟩,
   fun ⟨hμ, hc⟩ ↦ (isAABMuOverpartition_iff_distinct_levelStep ⟨μ, hμ⟩).mpr hc⟩

/-- Computable decidability of `Papers.arxiv_2207_12366.IsAABMuOverpartition`. -/
instance instDecidableIsAABMuOverpartition {m : ℕ} (μ : Partition m × Finset ℕ) :
    Decidable (IsAABMuOverpartition μ) :=
  if hμ : IsDistinctOverpartition μ then
    decidable_of_iff' _ (isAABMuOverpartition_iff_distinct_levelStep ⟨μ, hμ⟩)
  else isFalse fun h ↦ hμ h.isDistinctOverpartition

/-! ### Verbatim Pair Statement, Disproof at `n = 10`, and Repaired Pair Definitions -/

/-- Ambient `Finset` of all overpartition-partition pairs `(μ, ν)` of total weight `n`. -/
@[expose] def aabCandidatePairs (n : ℕ) :
    Finset (Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :=
  Finset.univ.sigma fun m : Fin (n + 1) ↦
    overpartitions m.1 ×ˢ (Finset.univ : Finset (Partition (n - m.1)))

@[simp]
theorem mem_aabCandidatePairs {n : ℕ}
    {x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)} :
    x ∈ aabCandidatePairs n ↔ x.2.1 ∈ overpartitions x.1.1 := by simp [aabCandidatePairs]

/-- Verbatim pair predicate from the compiled statement, with lower bound `20 + 10 L(μ) - χ(1 ∈ μ)`
and no pairwise gap on `ν`. -/
def IsAABPairVerbatim {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) : Prop :=
  IsAABMuOverpartition x.2.1 ∧
    ∀ p ∈ x.2.2.parts,
      5 ∣ p ∧ 20 + 10 * x.2.1.1.parts.card - (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsAABPairVerbatim`. -/
theorem isAABPairVerbatim_def {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :
    IsAABPairVerbatim x ↔
      IsAABMuOverpartition x.2.1 ∧
        ∀ p ∈ x.2.2.parts,
          5 ∣ p ∧ 20 + 10 * x.2.1.1.parts.card - (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p :=
  Iff.rfl

/-- Computable decidability of `Papers.arxiv_2207_12366.IsAABPairVerbatim`. -/
instance instDecidableIsAABPairVerbatim {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :
    Decidable (IsAABPairVerbatim x) :=
  inferInstanceAs <| Decidable (IsAABMuOverpartition x.2.1 ∧
    ∀ p ∈ x.2.2.parts,
      5 ∣ p ∧ 20 + 10 * x.2.1.1.parts.card - (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p)

/-- The `Finset` of all pairs `(μ, ν)` of total weight `n` satisfying `IsAABPairVerbatim`. -/
@[expose] def aabPairsVerbatim (n : ℕ) :
    Finset (Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :=
  (aabCandidatePairs n).filter IsAABPairVerbatim

@[simp]
theorem mem_aabPairsVerbatim {n : ℕ}
    {x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)} :
    x ∈ aabPairsVerbatim n ↔ IsAABPairVerbatim x := by
  simp only [aabPairsVerbatim, Finset.mem_filter, mem_aabCandidatePairs]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

private def isAABMuListBool (l : List (ℕ × Bool)) : Bool :=
  l.all (fun a ↦ !(a.2 && (a.1 == 1 || a.1 == 2))) &&
    decide ((l.map toAABLevelColor).IsChain aabLevelStep)

private theorem card_aabMuOverpartitions_eq_countP (m : ℕ) :
    ((overpartitions m).filter IsAABMuOverpartition).card =
      ((genDistinctLists 1 m).flatMap liftBoolMasks).countP isAABMuListBool := by
  refine card_overpartitions_filter_eq_countP IsAABMuOverpartition
    (fun _ _ h ↦ (isDistinctOverpartition_iff.mp h.isDistinctOverpartition).2)
    isAABMuListBool fun x ↦ ?_
  rw [isAABMuOverpartition_iff_distinct_levelStep]
  simp only [isAABMuListBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact and_congr_left' (forall₂_congr fun a _ ↦ by cases a.2 <;> simp)

/-- Decidable list-count formula for `(regularPartitions n 5 2).card`. -/
theorem card_regularPartitions_five_two_eq_countP (n : ℕ) :
    (regularPartitions n 5 2).card =
      (genDistinctLists 1 n).countP (fun l ↦ l.all fun i ↦ i % 5 != 0) := by
  have hset : regularPartitions n 5 2 = (distincts n).filter (fun p ↦ ∀ i ∈ p.parts, ¬ 5 ∣ i) := by
    ext p; rw [Finset.mem_filter, ← mem_regularPartitions_two_right_iff]
  rw [hset]
  refine card_distincts_filter_eq_countP (fun p ↦ ∀ i ∈ p.parts, ¬ 5 ∣ i)
    (fun l ↦ l.all fun i ↦ i % 5 != 0) fun p ↦ ?_
  simp only [List.all_eq_true, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  have hmem (i : ℕ) : i ∈ p.1.parts ↔ i ∈ (distinctsEquivList n p).1 := by
    rw [← count_eq_one_iff_mem_distinctsEquivList]
    have hnd : p.1.parts.Nodup := by
      simpa only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] using p.2
    exact ⟨fun h ↦ Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd i)
      (Multiset.count_pos.mpr h), fun h ↦ Multiset.count_pos.mp (by omega)⟩
  exact ⟨fun h i hi ↦ h i ((hmem i).mpr hi), fun h i hi ↦ h i ((hmem i).mp hi)⟩

/-- Exact count `(regularPartitions 10 5 2).card = 7`. -/
theorem card_regularPartitions_ten_five_two : (regularPartitions 10 5 2).card = 7 := by
  rw [card_regularPartitions_five_two_eq_countP]; decide

/-- Exact count `(aabPairsVerbatim 10).card = 6`. -/
theorem card_aabPairsVerbatim_ten : (aabPairsVerbatim 10).card = 6 := by
  have hempty (m : Fin 11) (hm : m.1 < 10) :
      ((overpartitions m.1 ×ˢ (Finset.univ : Finset (Partition (10 - m.1)))).filter
        fun y ↦ IsAABPairVerbatim (n := 10) ⟨m, y⟩) = ∅ := by
    ext ⟨μ, ν⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.notMem_empty, iff_false, not_and, isAABPairVerbatim_def]
    intro _ _ hν
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero (s := ν.parts) (fun hz ↦ by
      have hs := ν.parts_sum; rw [hz, Multiset.sum_zero] at hs; omega)
    have := le_of_mem_parts hp; have := (hν p hp).2
    have : (if 1 ∈ μ.1.parts then 1 else 0) ≤ 1 := by split_ifs <;> decide
    omega
  have h10 (s : Finset (Partition 10 × Finset ℕ)) :
      ((s ×ˢ (Finset.univ : Finset (Partition 0))).filter
        fun y ↦ IsAABPairVerbatim (n := 10) ⟨⟨10, by decide⟩, y⟩).card =
      (s.filter IsAABMuOverpartition).card := by
    have huniv : (Finset.univ : Finset (Partition 0)) = {default} := by
      ext ν; simp [Subsingleton.elim ν default]
    rw [huniv]
    refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ heq ↦ Prod.ext heq (Subsingleton.elim y₁.2 y₂.2))
      (fun μ hμ ↦ ⟨(μ, default), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_product, isAABPairVerbatim_def] at hy ⊢
      exact ⟨hy.1.1, hy.2.1⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        isAABPairVerbatim_def] at hμ ⊢
      exact ⟨⟨hμ.1, trivial⟩, hμ.2, fun p hp ↦ by simp [partition_zero_parts] at hp⟩
  rw [aabPairsVerbatim, aabCandidatePairs, Finset.filter_sigma, Finset.card_sigma,
    Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun i _ ↦ by
      rw [hempty (Fin.castSucc i) i.2, Finset.card_empty]), zero_add]
  change ((overpartitions 10 ×ˢ (Finset.univ : Finset (Partition 0))).filter
      fun y ↦ IsAABPairVerbatim (n := 10) ⟨⟨10, by decide⟩, y⟩).card = 6
  rw [h10 (overpartitions 10), card_aabMuOverpartitions_eq_countP]; decide

/-- Disproof of the verbatim pair bound at `n = 10` (`7 ≠ 6`). -/
theorem aab_verbatim_false_at_ten :
    (regularPartitions 10 5 2).card ≠ (aabPairsVerbatim 10).card := by
  rw [card_regularPartitions_ten_five_two, card_aabPairsVerbatim_ten]; decide

/-- Repaired Alladi–Andrews–Berkovich pair predicate: `μ` satisfies `IsAABMuOverpartition`, `ν` has
distinct parts with adjacent differences `≥ 20`, and every part of `ν` is a multiple of `5` at least
`10 + 10 L(μ) - 5 χ(1 ∈ μ)`. -/
def IsAABPair {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) : Prop :=
  IsAABMuOverpartition x.2.1 ∧
    (∃ hν : x.2.2 ∈ distincts (n - x.1.1),
      (distinctsEquivList (n - x.1.1) ⟨x.2.2, hν⟩).1.IsChain (fun a b ↦ a + 20 ≤ b)) ∧
    ∀ p ∈ x.2.2.parts,
      5 ∣ p ∧ 10 + 10 * x.2.1.1.parts.card - 5 * (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsAABPair`. -/
theorem isAABPair_def {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :
    IsAABPair x ↔
      IsAABMuOverpartition x.2.1 ∧
        (∃ hν : x.2.2 ∈ distincts (n - x.1.1),
          (distinctsEquivList (n - x.1.1) ⟨x.2.2, hν⟩).1.IsChain (fun a b ↦ a + 20 ≤ b)) ∧
        ∀ p ∈ x.2.2.parts,
          5 ∣ p ∧ 10 + 10 * x.2.1.1.parts.card - 5 * (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p :=
  Iff.rfl

/-- Computable decidability of `Papers.arxiv_2207_12366.IsAABPair`. -/
instance instDecidableIsAABPair {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :
    Decidable (IsAABPair x) :=
  if hν : x.2.2 ∈ distincts (n - x.1.1) then
    decidable_of_iff'
      (IsAABMuOverpartition x.2.1 ∧
        (distinctsEquivList (n - x.1.1) ⟨x.2.2, hν⟩).1.IsChain (fun a b ↦ a + 20 ≤ b) ∧
        ∀ p ∈ x.2.2.parts,
          5 ∣ p ∧ 10 + 10 * x.2.1.1.parts.card - 5 * (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p)
      (by rw [isAABPair_def]; exact and_congr_right' (and_congr_left'
        ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨hν, hc⟩⟩))
  else isFalse fun h ↦ hν ((isAABPair_def x).mp h).2.1.1

/-- Equivalence between the sorted-list chain gap `≥ 20` in `IsAABPair` and the multiset conditions
`count ≤ 1` and pairwise gap `a < b → a + 20 ≤ b` on `ν.parts`. -/
theorem isAABPair_iff_parts {n : ℕ}
    {x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)} :
    IsAABPair x ↔
      IsAABMuOverpartition x.2.1 ∧
        ((∀ a ∈ x.2.2.parts, x.2.2.parts.count a ≤ 1) ∧
          ∀ a ∈ x.2.2.parts, ∀ b ∈ x.2.2.parts, a < b → a + 20 ≤ b) ∧
        ∀ p ∈ x.2.2.parts,
          5 ∣ p ∧ 10 + 10 * x.2.1.1.parts.card - 5 * (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p := by
  rw [isAABPair_def]; refine and_congr_right' (and_congr_left' ?_)
  have hdist_iff : x.2.2 ∈ distincts (n - x.1.1) ↔ ∀ a ∈ x.2.2.parts, x.2.2.parts.count a ≤ 1 := by
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.nodup_iff_count_le_one]
    exact ⟨fun h a _ ↦ h a, fun h a ↦ if ha : a ∈ x.2.2.parts then h a ha else by
      rw [Multiset.count_eq_zero_of_notMem ha]; decide⟩
  constructor
  · rintro ⟨hν, hch⟩
    refine ⟨hdist_iff.mp hν, fun a ha b hb hab ↦ ?_⟩
    let s := (distinctsEquivList (n - x.1.1) ⟨x.2.2, hν⟩).1
    have hs_pw := List.pairwise_iff_getElem.mp (distinctsEquivList (n - x.1.1) ⟨x.2.2, hν⟩).2.1
    have hch_pw := List.pairwise_iff_getElem.mp
      ((isChain_iff_pairwise_of_trans _ (fun h1 h2 ↦ by omega) s).mp hch)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa [s] using ha : a ∈ s)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa [s] using hb : b ∈ s)
    have hij : i < j := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
      · exact Nat.lt_irrefl _ hab
      · exact Nat.lt_asymm hab (hs_pw j i hj hi hji)
    exact hch_pw i j hi hj hij
  · rintro ⟨hcnt, hgap⟩
    have hν : x.2.2 ∈ distincts (n - x.1.1) := hdist_iff.mpr hcnt
    refine ⟨hν, (isChain_iff_pairwise_of_trans _ (fun h1 h2 ↦ by omega) _).mpr
      (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_)⟩
    exact hgap _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
      _ ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
      (List.pairwise_iff_getElem.mp (distinctsEquivList (n - x.1.1) ⟨x.2.2, hν⟩).2.1 i j hi hj hij)

/-- The `Finset` of repaired Alladi–Andrews–Berkovich pairs `(μ, ν)` of total weight `n`. -/
@[expose] def aabPairs (n : ℕ) :
    Finset (Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :=
  (aabCandidatePairs n).filter IsAABPair

@[simp]
theorem mem_aabPairs {n : ℕ}
    {x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)} :
    x ∈ aabPairs n ↔ IsAABPair x := by
  simp only [aabPairs, Finset.mem_filter, mem_aabCandidatePairs]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

/-- Variant of `IsAABPair` with the repaired lower bound `10 + 10 L(μ) - 5 χ(1 ∈ μ)` on `ν` but
omitting the pairwise gap `≥ 20` on `ν`, witnessing sharpness at `n = 20`. -/
def IsAABPairNoGap {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) : Prop :=
  IsAABMuOverpartition x.2.1 ∧
    ∀ p ∈ x.2.2.parts,
      5 ∣ p ∧ 10 + 10 * x.2.1.1.parts.card - 5 * (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsAABPairNoGap`. -/
theorem isAABPairNoGap_def {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :
    IsAABPairNoGap x ↔
      IsAABMuOverpartition x.2.1 ∧
        ∀ p ∈ x.2.2.parts,
          5 ∣ p ∧ 10 + 10 * x.2.1.1.parts.card - 5 * (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p :=
  Iff.rfl

/-- Computable decidability of `Papers.arxiv_2207_12366.IsAABPairNoGap`. -/
instance instDecidableIsAABPairNoGap {n : ℕ}
    (x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :
    Decidable (IsAABPairNoGap x) :=
  inferInstanceAs <| Decidable (IsAABMuOverpartition x.2.1 ∧
    ∀ p ∈ x.2.2.parts,
      5 ∣ p ∧ 10 + 10 * x.2.1.1.parts.card - 5 * (if 1 ∈ x.2.1.1.parts then 1 else 0) ≤ p)

/-- The `Finset` of pairs `(μ, ν)` of total weight `n` satisfying `IsAABPairNoGap`. -/
@[expose] def aabPairsNoGap (n : ℕ) :
    Finset (Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) :=
  (aabCandidatePairs n).filter IsAABPairNoGap

@[simp]
theorem mem_aabPairsNoGap {n : ℕ}
    {x : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)} :
    x ∈ aabPairsNoGap n ↔ IsAABPairNoGap x := by
  simp only [aabPairsNoGap, Finset.mem_filter, mem_aabCandidatePairs]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩


end Papers.arxiv_2207_12366
