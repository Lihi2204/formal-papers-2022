module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13053.CompositionSums

/-!
# Alternating Run-Word Bijections and Quadrant Sum Identities

This module builds on `Papers.arxiv_2206_13053.CompositionSums` to establish alternating
run-block word builders and bijective `List Bool` quadrant sum identities under standard Lean
axioms for Jungtaek Oh, *"Run and Frequency quotas for $q$-binary trials"* (`arXiv:2206.13053v1`).

## Main declarations

* `buildWord01`, `buildWord10`, `buildWord00`, `buildWord11`: alternating run-block word builders.
* `sum_words_quadrant01_eq`, `sum_words_quadrant10_eq`, `sum_words_quadrant00_eq`,
  `sum_words_quadrant11_eq`: exact bijections from filtered boolean words to `runPairQSum`.

## Source correspondence

* `q-sooner_and_laterf_combine_2022-12-03.tex`
  (`arXiv:2206.13053v1`): Sections 3–5 and Section 7 (lines 7546–7574) four-quadrant alternating
  run-block decompositions (A-, B-, C-, and D-type strings).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2206_13053

open Combinatorics

/-! ### Alternating run-block word builders and quadrant bijections -/

/-- Builds the `(0, 1)`-type alternating word `0^{y₁} 1^{x₁} ⋯ 0^{y_s} 1^{x_s}`. -/
def buildWord01 : List ℕ → List ℕ → List Bool
  | a :: x, b :: y => List.replicate b false ++ List.replicate a true ++ buildWord01 x y
  | _, _ => []

/-- Builds the `(1, 0)`-type alternating word `1^{x₁} 0^{y₁} ⋯ 1^{x_s} 0^{y_s}`. -/
def buildWord10 : List ℕ → List ℕ → List Bool
  | a :: x, b :: y => List.replicate a true ++ List.replicate b false ++ buildWord10 x y
  | _, _ => []

/-- Builds the `(0, 0)`-type alternating word `0^{y₁} 1^{x₁} ⋯ 1^{x_{s-1}} 0^{y_s}`. -/
def buildWord00 : List ℕ → List ℕ → List Bool
  | [], [b] => List.replicate b false
  | a :: x, b :: y => List.replicate b false ++ List.replicate a true ++ buildWord00 x y
  | _, _ => []

/-- Builds the `(1, 1)`-type alternating word `1^{x₁} 0^{y₁} ⋯ 0^{y_{s-1}} 1^{x_s}`. -/
def buildWord11 : List ℕ → List ℕ → List Bool
  | [a], [] => List.replicate a true
  | a :: x, b :: y => List.replicate a true ++ List.replicate b false ++ buildWord11 x y
  | _, _ => []

theorem buildWord01_def (x y : List ℕ) :
    buildWord01 x y =
      match x, y with
      | a :: x', b :: y' => List.replicate b false ++ List.replicate a true ++ buildWord01 x' y'
      | _, _ => [] := by cases x <;> cases y <;> rfl

theorem buildWord10_def (x y : List ℕ) :
    buildWord10 x y =
      match x, y with
      | a :: x', b :: y' => List.replicate a true ++ List.replicate b false ++ buildWord10 x' y'
      | _, _ => [] := by cases x <;> cases y <;> rfl

theorem buildWord00_def (x y : List ℕ) :
    buildWord00 x y =
      match x, y with
      | [], [b] => List.replicate b false
      | a :: x', b :: y' => List.replicate b false ++ List.replicate a true ++ buildWord00 x' y'
      | _, _ => [] := by rcases x with _ | ⟨a, x'⟩ <;> rcases y with _ | ⟨b, _ | ⟨b', y'⟩⟩ <;> rfl

theorem buildWord11_def (x y : List ℕ) :
    buildWord11 x y =
      match x, y with
      | [a], [] => List.replicate a true
      | a :: x', b :: y' => List.replicate a true ++ List.replicate b false ++ buildWord11 x' y'
      | _, _ => [] := by rcases x with _ | ⟨a, _ | ⟨a', x'⟩⟩ <;> rcases y with _ | ⟨b, y'⟩ <;> rfl

theorem buildWord00_cons {x y : List ℕ} (h : y.length = x.length) (b : ℕ) :
    buildWord00 x (b :: y) = List.replicate b false ++ buildWord10 x y := by
  induction x generalizing y b with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord00, buildWord10]
  | cons a x' ih =>
    rcases y with _ | ⟨b', y'⟩
    · simp at h
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [buildWord00, buildWord10, ih h b', List.append_assoc]

theorem buildWord10_cons {x y : List ℕ} (h : y.length = x.length + 1) (a : ℕ) :
    buildWord10 (a :: x) y = List.replicate a true ++ buildWord00 x y := by
  rcases y with _ | ⟨b, y'⟩
  · simp at h
  · simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [buildWord10, buildWord00_cons h b, List.append_assoc]

theorem buildWord11_cons {x y : List ℕ} (h : y.length = x.length) (a : ℕ) :
    buildWord11 (a :: x) y = List.replicate a true ++ buildWord01 x y := by
  induction x generalizing y a with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord11, buildWord01]
  | cons a' x' ih =>
    rcases y with _ | ⟨b, y'⟩
    · simp at h
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [buildWord11, buildWord01, ih h a', List.append_assoc]

theorem buildWord01_cons {x y : List ℕ} (h : x.length = y.length + 1) (b : ℕ) :
    buildWord01 x (b :: y) = List.replicate b false ++ buildWord11 x y := by
  rcases x with _ | ⟨a, x'⟩
  · simp at h
  · simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [buildWord01, buildWord11_cons h.symm a, List.append_assoc]

theorem buildWord01_concat {x y : List ℕ} (h : y.length = x.length) (a b : ℕ) :
    buildWord01 (x.concat a) (y.concat b) =
      buildWord01 x y ++ List.replicate b false ++ List.replicate a true := by
  induction x generalizing y with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord01]
  | cons a' x' ih =>
    rcases y with _ | ⟨b', y'⟩
    · simp at h
    · simp only [List.concat_eq_append, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
      have hbw := ih (Nat.succ.inj (congrArg Nat.succ h))
      simp only [List.concat_eq_append] at hbw
      simp [buildWord01, hbw, List.append_assoc]

theorem buildWord10_concat {x y : List ℕ} (h : y.length = x.length) (a b : ℕ) :
    buildWord10 (x.concat a) (y.concat b) =
      buildWord10 x y ++ List.replicate a true ++ List.replicate b false := by
  induction x generalizing y with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord10]
  | cons a' x' ih =>
    rcases y with _ | ⟨b', y'⟩
    · simp at h
    · simp only [List.concat_eq_append, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
      have hbw := ih (Nat.succ.inj (congrArg Nat.succ h))
      simp only [List.concat_eq_append] at hbw
      simp [buildWord10, hbw, List.append_assoc]

theorem buildWord00_concat {x y : List ℕ} (h : y.length = x.length + 1) (a b : ℕ) :
    buildWord00 (x.concat a) (y.concat b) =
      buildWord00 x y ++ List.replicate a true ++ List.replicate b false := by
  rcases y with _ | ⟨b₀, y'⟩
  · simp at h
  · simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hc : (b₀ :: y').concat b = b₀ :: y'.concat b := rfl
    rw [hc, buildWord00_cons (by simp [h]), buildWord00_cons h, buildWord10_concat h]
    simp only [List.append_assoc]

theorem buildWord11_concat {x y : List ℕ} (h : x.length = y.length + 1) (a b : ℕ) :
    buildWord11 (x.concat a) (y.concat b) =
      buildWord11 x y ++ List.replicate b false ++ List.replicate a true := by
  rcases x with _ | ⟨a₀, x'⟩
  · simp at h
  · simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have hc : (a₀ :: x').concat a = a₀ :: x'.concat a := rfl
    rw [hc, buildWord11_cons (by simp [h]), buildWord11_cons h.symm, buildWord01_concat h.symm]
    simp only [List.append_assoc]

theorem count_buildWord01 {x y : List ℕ} (h : y.length = x.length) :
    (buildWord01 x y).count true = x.sum ∧ (buildWord01 x y).count false = y.sum ∧
      (buildWord01 x y).length = x.sum + y.sum := by
  induction x generalizing y with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord01]
  | cons a x' ih =>
    rcases y with _ | ⟨b, y'⟩
    · simp at h
    · rcases ih (Nat.succ.inj h) with ⟨ht, hf, hl⟩
      simp only [buildWord01, List.count_append, List.count_replicate, List.length_append,
        List.length_replicate, ht, hf, hl, List.sum_cons]
      exact ⟨by simp, by simp, by omega⟩

theorem count_buildWord10 {x y : List ℕ} (h : y.length = x.length) :
    (buildWord10 x y).count true = x.sum ∧ (buildWord10 x y).count false = y.sum ∧
      (buildWord10 x y).length = x.sum + y.sum := by
  induction x generalizing y with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord10]
  | cons a x' ih =>
    rcases y with _ | ⟨b, y'⟩
    · simp at h
    · rcases ih (Nat.succ.inj h) with ⟨ht, hf, hl⟩
      simp only [buildWord10, List.count_append, List.count_replicate, List.length_append,
        List.length_replicate, ht, hf, hl, List.sum_cons]
      exact ⟨by simp, by simp, by omega⟩

theorem count_buildWord00 {x y : List ℕ} (h : y.length = x.length + 1) :
    (buildWord00 x y).count true = x.sum ∧ (buildWord00 x y).count false = y.sum ∧
      (buildWord00 x y).length = x.sum + y.sum := by
  rcases y with _ | ⟨b, y'⟩
  · simp at h
  · rcases count_buildWord10 (Nat.succ.inj h) with ⟨ht, hf, hl⟩
    rw [buildWord00_cons (Nat.succ.inj h)]
    simp only [List.count_append, List.count_replicate, List.length_append, List.length_replicate,
      ht, hf, hl, List.sum_cons]
    exact ⟨by simp, by simp, by omega⟩

theorem count_buildWord11 {x y : List ℕ} (h : x.length = y.length + 1) :
    (buildWord11 x y).count true = x.sum ∧ (buildWord11 x y).count false = y.sum ∧
      (buildWord11 x y).length = x.sum + y.sum := by
  rcases x with _ | ⟨a, x'⟩
  · simp at h
  · rcases count_buildWord01 (Nat.succ.inj h).symm with ⟨ht, hf, hl⟩
    rw [buildWord11_cons (Nat.succ.inj h).symm]
    simp only [List.count_append, List.count_replicate, List.length_append, List.length_replicate,
      ht, hf, hl, List.sum_cons]
    exact ⟨by simp, by simp, by omega⟩

private lemma head?_replicate_append {k : ℕ} (hk : 1 ≤ k) (b : Bool) (w : List Bool) :
    (List.replicate k b ++ w).head? = some b := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  simp [List.replicate_succ]

theorem head?_buildWord00 {x y : List ℕ} (h : y.length = x.length + 1) (hy : ∀ v ∈ y, 1 ≤ v) :
    (buildWord00 x y).head? = some false := by
  rcases y with _ | ⟨b, y'⟩
  · simp at h
  · rw [buildWord00_cons (Nat.succ.inj h)]
    exact head?_replicate_append (hy b List.mem_cons_self) false _

theorem head?_buildWord10 {x y : List ℕ} (hx1 : 1 ≤ x.length) (h : y.length = x.length)
    (hx : ∀ v ∈ x, 1 ≤ v) : (buildWord10 x y).head? = some true := by
  rcases x with _ | ⟨a, x'⟩
  · simp at hx1
  · rw [buildWord10_cons h]
    exact head?_replicate_append (hx a List.mem_cons_self) true _

theorem head?_buildWord11 {x y : List ℕ} (h : x.length = y.length + 1) (hx : ∀ v ∈ x, 1 ≤ v) :
    (buildWord11 x y).head? = some true := by
  rcases x with _ | ⟨a, x'⟩
  · simp at h
  · rw [buildWord11_cons (Nat.succ.inj h).symm]
    exact head?_replicate_append (hx a List.mem_cons_self) true _

theorem head?_buildWord01 {x y : List ℕ} (hy1 : 1 ≤ y.length) (h : x.length = y.length)
    (hy : ∀ v ∈ y, 1 ≤ v) : (buildWord01 x y).head? = some false := by
  rcases y with _ | ⟨b, y'⟩
  · simp at hy1
  · rw [buildWord01_cons h]
    exact head?_replicate_append (hy b List.mem_cons_self) false _

private lemma getLast?_append_replicate {w : List Bool} {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    (w ++ List.replicate k b).getLast? = some b := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rw [List.replicate_succ', ← List.append_assoc,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []), List.getLast?_singleton]

theorem getLast?_buildWord00 {x y : List ℕ} (h : y.length = x.length + 1)
    (hy : ∀ v ∈ y, 1 ≤ v) : (buildWord00 x y).getLast? = some false := by
  rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
  · simp at h
  · rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton, List.length_nil,
        Nat.zero_add] at h
      rw [List.length_eq_zero_iff.mp (Nat.succ.inj h)]
      simpa [buildWord00] using getLast?_append_replicate (w := []) (hy b (by simp)) false
    · have hlen : y'.length = x'.length + 1 := by simp [List.concat_eq_append] at h; omega
      rw [buildWord00_concat hlen a b]
      exact getLast?_append_replicate (hy b (by simp [List.concat_eq_append])) false

theorem getLast?_buildWord10 {x y : List ℕ} (hx1 : 1 ≤ x.length) (h : y.length = x.length)
    (hy : ∀ v ∈ y, 1 ≤ v) : (buildWord10 x y).getLast? = some false := by
  rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
  · simp at hx1
  · rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
    · simp at h
    · have hlen : y'.length = x'.length := by simp [List.concat_eq_append] at h; omega
      rw [buildWord10_concat hlen a b]
      exact getLast?_append_replicate (hy b (by simp [List.concat_eq_append])) false

theorem getLast?_buildWord11 {x y : List ℕ} (h : x.length = y.length + 1)
    (hx : ∀ v ∈ x, 1 ≤ v) : (buildWord11 x y).getLast? = some true := by
  rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
  · simp at h
  · rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton, List.length_nil,
        Nat.zero_add] at h
      rw [List.length_eq_zero_iff.mp (Nat.succ.inj h)]
      simpa [buildWord11] using getLast?_append_replicate (w := []) (hx a (by simp)) true
    · have hlen : x'.length = y'.length + 1 := by simp [List.concat_eq_append] at h; omega
      rw [buildWord11_concat hlen a b]
      exact getLast?_append_replicate (hx a (by simp [List.concat_eq_append])) true

theorem getLast?_buildWord01 {x y : List ℕ} (hx1 : 1 ≤ x.length) (h : y.length = x.length)
    (hx : ∀ v ∈ x, 1 ≤ v) : (buildWord01 x y).getLast? = some true := by
  rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
  · simp at hx1
  · rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
    · simp at h
    · have hlen : y'.length = x'.length := by simp [List.concat_eq_append] at h; omega
      rw [buildWord01_concat hlen a b]
      exact getLast?_append_replicate (hx a (by simp [List.concat_eq_append])) true

private lemma list_pair_concat_induction {P : List ℕ → List ℕ → Prop} (h0 : P [] [])
    (hstep : ∀ x y a b, y.length = x.length → P x y → P (x.concat a) (y.concat b)) :
    ∀ x y, y.length = x.length → P x y := by
  intro x
  induction x using List.reverseRecOn with
  | nil => intro y hy; rw [List.length_eq_zero_iff.mp hy]; exact h0
  | append_singleton x' a ih =>
    intro y hy
    rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
    · simp at hy
    · have hlen : y'.length = x'.length := by simp [List.concat_eq_append] at hy; omega
      simpa [List.concat_eq_append] using hstep x' y' a b hlen (ih y' hlen)

theorem zeroOnePairs_buildWord01 {x y : List ℕ} (h : y.length = x.length) :
    zeroOnePairs (buildWord01 x y) = exp01 x y := by
  refine list_pair_concat_induction (P := fun x y ↦ zeroOnePairs (buildWord01 x y) = exp01 x y)
    (by simp [buildWord01_def]) (fun x' y' a b hlen ih ↦ ?_) x y h
  rw [buildWord01_concat hlen, exp01_concat hlen, zeroOnePairs_append, zeroOnePairs_append,
    ih, (count_buildWord01 hlen).2.1, zeroOnePairs_replicate, zeroOnePairs_replicate,
    add_zero, add_zero]
  have hcf : (List.replicate b false).count false = b := by simp
  have hct : (List.replicate a true).count true = a := by simp
  have hcf2 : (List.replicate b false).count true = 0 := by simp [List.count_replicate]
  simp only [List.count_append, hcf, hct, hcf2, mul_zero, add_zero, (count_buildWord01 hlen).2.1]

theorem zeroOnePairs_buildWord10 {x y : List ℕ} (h : y.length = x.length) :
    zeroOnePairs (buildWord10 x y) = exp10 x y := by
  refine list_pair_concat_induction (P := fun x y ↦ zeroOnePairs (buildWord10 x y) = exp10 x y)
    (by simp [buildWord10_def]) (fun x' y' a b hlen ih ↦ ?_) x y h
  rcases eq_or_ne x' [] with rfl | hne
  · rw [List.length_eq_zero_iff.mp hlen]
    have hct : (List.replicate a true).count false = 0 := by simp [List.count_replicate]
    have hcf : (List.replicate b false).count true = 0 := by simp [List.count_replicate]
    simp [buildWord10_def, hct, hcf]
  · have hx1 : 1 ≤ x'.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
    rw [buildWord10_concat hlen, exp10_concat hx1 hlen, zeroOnePairs_append, zeroOnePairs_append,
      ih, (count_buildWord10 hlen).2.1, zeroOnePairs_replicate, zeroOnePairs_replicate,
      add_zero, add_zero]
    have hct1 : (List.replicate a true).count false = 0 := by simp [List.count_replicate]
    have hcf2 : (List.replicate b false).count true = 0 := by simp [List.count_replicate]
    simp [List.count_append, hct1, hcf2]

theorem zeroOnePairs_buildWord00 {x y : List ℕ} (h : y.length = x.length + 1) :
    zeroOnePairs (buildWord00 x y) = exp00 x y := by
  rcases y with _ | ⟨b₀, y'⟩
  · simp at h
  · have hlen := Nat.succ.inj h
    rw [buildWord00_cons hlen, zeroOnePairs_append, zeroOnePairs_buildWord10 hlen,
      zeroOnePairs_replicate, zero_add, (count_buildWord10 hlen).1,
      show (List.replicate b₀ false).count false = b₀ by simp,
      exp00_cons_eq hlen b₀, Nat.add_comm]

theorem zeroOnePairs_buildWord11 {x y : List ℕ} (h : x.length = y.length + 1) :
    zeroOnePairs (buildWord11 x y) = exp11 x y := by
  rcases x with _ | ⟨a₀, x'⟩
  · simp at h
  · have hlen := (Nat.succ.inj h).symm
    rw [buildWord11_cons hlen, zeroOnePairs_append, zeroOnePairs_buildWord01 hlen,
      zeroOnePairs_replicate, zero_add,
      show (List.replicate a₀ true).count false = 0 by simp [List.count_replicate],
      zero_mul, add_zero, exp11_cons_eq hlen.symm a₀]

private lemma foldr_max_concat (x : List ℕ) (a : ℕ) :
    (x.concat a).foldr max 0 = max (x.foldr max 0) a := by
  induction x with
  | nil => simp
  | cons c u ih =>
    simp only [List.concat_eq_append, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

private lemma listLongestRun_append_replicate_of_getLast_not {b : Bool} {w : List Bool}
    (hw : w = [] ∨ w.getLast? = some (!b)) (k : ℕ) :
    listLongestRun b (w ++ List.replicate k b) = max (listLongestRun b w) k := by
  rcases hw with rfl | hgl
  · simp
  · have hne : w ≠ [] := by intro h; simp [h] at hgl
    have hsplit : w = w.dropLast ++ [!b] := by
      have hdl := (List.dropLast_append_getLast hne).symm
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hgl
      rwa [hgl] at hdl
    have hw_run : listLongestRun b w = listLongestRun b w.dropLast := by
      conv_lhs => rw [hsplit]
      exact listLongestRun_append_replicate_not b w.dropLast 1
    have hcomb : w ++ List.replicate k b = w.dropLast ++ (!b) :: List.replicate k b := by
      conv_lhs => rw [hsplit]; simp
    rw [hcomb, listLongestRun_append_not_cons, listLongestRun_replicate_self, hw_run]

theorem listLongestRun_buildWord01 {x y : List ℕ} (h : y.length = x.length)
    (hx : ∀ v ∈ x, 1 ≤ v) (hy : ∀ v ∈ y, 1 ≤ v) :
    listLongestRun true (buildWord01 x y) = x.foldr max 0 ∧
      listLongestRun false (buildWord01 x y) = y.foldr max 0 := by
  induction x using List.reverseRecOn generalizing y with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord01]
  | append_singleton x' a ih =>
    rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
    · simp at h
    · have hlen : y'.length = x'.length := by simp [List.concat_eq_append] at h; omega
      have hx' : ∀ v ∈ x', 1 ≤ v := fun v hv ↦ hx v (by simp [hv])
      have hy' : ∀ v ∈ y', 1 ≤ v := fun v hv ↦ hy v (by simp [List.concat_eq_append, hv])
      have hb1 : 1 ≤ b := hy b (by simp [List.concat_eq_append])
      rcases ih hlen hx' hy' with ⟨iht, ihf⟩
      have hbw := buildWord01_concat hlen a b
      have hfx := foldr_max_concat x' a
      have hfy := foldr_max_concat y' b
      simp only [List.concat_eq_append] at hbw hfx hfy ⊢
      rw [hbw, hfx, hfy]
      have hlast_t : buildWord01 x' y' = [] ∨ (buildWord01 x' y').getLast? = some true := by
        rcases eq_or_ne x' [] with rfl | hne
        · rw [List.length_eq_zero_iff.mp hlen]; exact Or.inl rfl
        · exact Or.inr (getLast?_buildWord01 (List.length_pos_of_ne_nil hne) hlen hx')
      have hlast_f : (buildWord01 x' y' ++ List.replicate b false).getLast? = some false :=
        getLast?_append_replicate hb1 false
      have hnt : (!true) = false := rfl
      have hnf : (!false) = true := rfl
      refine ⟨?_, ?_⟩
      · rw [listLongestRun_append_replicate_of_getLast_not (hnt ▸ Or.inr hlast_f),
          ← hnt, listLongestRun_append_replicate_not true _ b, iht]
      · rw [← hnf, listLongestRun_append_replicate_not false _ a,
          listLongestRun_append_replicate_of_getLast_not (hnf ▸ hlast_t), ihf]

theorem listLongestRun_buildWord10 {x y : List ℕ} (h : y.length = x.length)
    (hx : ∀ v ∈ x, 1 ≤ v) (hy : ∀ v ∈ y, 1 ≤ v) :
    listLongestRun true (buildWord10 x y) = x.foldr max 0 ∧
      listLongestRun false (buildWord10 x y) = y.foldr max 0 := by
  induction x using List.reverseRecOn generalizing y with
  | nil => rw [List.length_eq_zero_iff.mp h]; simp [buildWord10]
  | append_singleton x' a ih =>
    rcases List.eq_nil_or_concat y with rfl | ⟨y', b, rfl⟩
    · simp at h
    · have hlen : y'.length = x'.length := by simp [List.concat_eq_append] at h; omega
      have hx' : ∀ v ∈ x', 1 ≤ v := fun v hv ↦ hx v (by simp [hv])
      have hy' : ∀ v ∈ y', 1 ≤ v := fun v hv ↦ hy v (by simp [List.concat_eq_append, hv])
      have ha1 : 1 ≤ a := hx a (by simp)
      rcases ih hlen hx' hy' with ⟨iht, ihf⟩
      have hbw := buildWord10_concat hlen a b
      have hfx := foldr_max_concat x' a
      have hfy := foldr_max_concat y' b
      simp only [List.concat_eq_append] at hbw hfx hfy ⊢
      rw [hbw, hfx, hfy]
      have hlast_f : buildWord10 x' y' = [] ∨ (buildWord10 x' y').getLast? = some false := by
        rcases eq_or_ne x' [] with rfl | hne
        · rw [List.length_eq_zero_iff.mp hlen]; exact Or.inl rfl
        · exact Or.inr (getLast?_buildWord10 (List.length_pos_of_ne_nil hne) hlen hy')
      have hlast_t : (buildWord10 x' y' ++ List.replicate a true).getLast? = some true :=
        getLast?_append_replicate ha1 true
      have hnt : (!true) = false := rfl
      have hnf : (!false) = true := rfl
      refine ⟨?_, ?_⟩
      · rw [← hnt, listLongestRun_append_replicate_not true _ b,
          listLongestRun_append_replicate_of_getLast_not (hnt ▸ hlast_f), iht]
      · rw [listLongestRun_append_replicate_of_getLast_not (hnf ▸ Or.inr hlast_t),
          ← hnf, listLongestRun_append_replicate_not false _ a, ihf]

theorem listLongestRun_buildWord00 {x y : List ℕ} (h : y.length = x.length + 1)
    (hx : ∀ v ∈ x, 1 ≤ v) (hy : ∀ v ∈ y, 1 ≤ v) :
    listLongestRun true (buildWord00 x y) = x.foldr max 0 ∧
      listLongestRun false (buildWord00 x y) = y.foldr max 0 := by
  rcases y with _ | ⟨b, y'⟩
  · simp at h
  · have hlen := Nat.succ.inj h
    have hy' : ∀ v ∈ y', 1 ≤ v := fun v hv ↦ hy v (List.mem_cons_of_mem b hv)
    rcases listLongestRun_buildWord10 hlen hx hy' with ⟨ht, hf⟩
    have hnt : (!true) = false := rfl
    have hnf : (!false) = true := rfl
    rw [buildWord00_cons hlen]
    refine ⟨by rw [← hnt, listLongestRun_replicate_not_append true b, ht], ?_⟩
    rcases eq_or_ne x [] with rfl | hne
    · rw [List.length_eq_zero_iff.mp hlen]; simp [buildWord10]
    · have hhead := head?_buildWord10 (List.length_pos_of_ne_nil hne) hlen hx
      have hne_w : buildWord10 x y' ≠ [] := by intro he; rw [he] at hhead; simp at hhead
      rcases List.exists_cons_of_ne_nil hne_w with ⟨c, w', hw'⟩
      rw [hw'] at hhead ⊢
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hsep : listLongestRun false (List.replicate b false ++ true :: w') =
          max (listLongestRun false (List.replicate b false)) (listLongestRun false w') :=
        listLongestRun_append_not_cons false (List.replicate b false) w'
      have hns : listLongestRun false (true :: w') = listLongestRun false w' :=
        listLongestRun_not_cons false w'
      rw [hsep, listLongestRun_replicate_self, ← hns, ← hw', hf, List.foldr_cons]

theorem listLongestRun_buildWord11 {x y : List ℕ} (h : x.length = y.length + 1)
    (hx : ∀ v ∈ x, 1 ≤ v) (hy : ∀ v ∈ y, 1 ≤ v) :
    listLongestRun true (buildWord11 x y) = x.foldr max 0 ∧
      listLongestRun false (buildWord11 x y) = y.foldr max 0 := by
  rcases x with _ | ⟨a, x'⟩
  · simp at h
  · have hlen := (Nat.succ.inj h).symm
    have hx' : ∀ v ∈ x', 1 ≤ v := fun v hv ↦ hx v (List.mem_cons_of_mem a hv)
    rcases listLongestRun_buildWord01 hlen hx' hy with ⟨ht, hf⟩
    have hnt : (!true) = false := rfl
    have hnf : (!false) = true := rfl
    rw [buildWord11_cons hlen]
    refine ⟨?_, by rw [← hnf, listLongestRun_replicate_not_append false a, hf]⟩
    rcases eq_or_ne x' [] with rfl | hne
    · rw [List.length_eq_zero_iff.mp hlen]; simp [buildWord01]
    · have hhead := head?_buildWord01 (by rw [hlen]; exact List.length_pos_of_ne_nil hne)
        hlen.symm hy
      have hne_w : buildWord01 x' y ≠ [] := by intro he; rw [he] at hhead; simp at hhead
      rcases List.exists_cons_of_ne_nil hne_w with ⟨c, w', hw'⟩
      rw [hw'] at hhead ⊢
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hsep : listLongestRun true (List.replicate a true ++ false :: w') =
          max (listLongestRun true (List.replicate a true)) (listLongestRun true w') :=
        listLongestRun_append_not_cons true (List.replicate a true) w'
      have hns : listLongestRun true (false :: w') = listLongestRun true w' :=
        listLongestRun_not_cons true w'
      rw [hsep, listLongestRun_replicate_self, ← hns, ← hw', ht, List.foldr_cons]

private def runsOf (b : Bool) : List Bool → List ℕ
  | [] => []
  | c :: w =>
    if c = b then
      if w.head? = some b then
        match runsOf b w with
        | k :: ks => (k + 1) :: ks
        | [] => [1]
      else 1 :: runsOf b w
    else runsOf b w

private lemma runsOf_replicate_not_append (b : Bool) (k : ℕ) (w : List Bool) :
    runsOf b (List.replicate k (!b) ++ w) = runsOf b w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : (!b) ≠ b := by cases b <;> decide
    simp [List.replicate_succ, runsOf, hne, ih]

private lemma runsOf_replicate_append {b : Bool} {k : ℕ} (hk : 1 ≤ k) {w : List Bool}
    (hw : w.head? ≠ some b) :
    runsOf b (List.replicate k b ++ w) = k :: runsOf b w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp [runsOf, hw]
  | succ m ih =>
    have hhead : (List.replicate (m + 1) b ++ w).head? = some b := by simp [List.replicate_succ]
    rw [List.replicate_succ, List.cons_append]
    conv_lhs => unfold runsOf
    rw [ite_eq_left rfl, ite_eq_left hhead, ih]

private lemma runsOf_buildWord01_10 :
    (∀ x y, y.length = x.length → (∀ v ∈ x, 1 ≤ v) → (∀ v ∈ y, 1 ≤ v) →
      runsOf true (buildWord01 x y) = x ∧ runsOf false (buildWord01 x y) = y) ∧
    (∀ x y, y.length = x.length → (∀ v ∈ x, 1 ≤ v) → (∀ v ∈ y, 1 ≤ v) →
      runsOf true (buildWord10 x y) = x ∧ runsOf false (buildWord10 x y) = y) := by
  have h01 : ∀ x y, y.length = x.length → (∀ v ∈ x, 1 ≤ v) → (∀ v ∈ y, 1 ≤ v) →
      runsOf true (buildWord01 x y) = x ∧ runsOf false (buildWord01 x y) = y := by
    intro x
    induction x with
    | nil => intro y hy _ _; rw [List.length_eq_zero_iff.mp hy]; simp [buildWord01, runsOf]
    | cons a x' ih =>
      intro y hy hx hy0
      rcases y with _ | ⟨b, y'⟩
      · simp at hy
      · have hlen := Nat.succ.inj hy
        have ha1 := hx a List.mem_cons_self
        have hb1 := hy0 b List.mem_cons_self
        have hx' : ∀ v ∈ x', 1 ≤ v := fun v hv ↦ hx v (List.mem_cons_of_mem a hv)
        have hy' : ∀ v ∈ y', 1 ≤ v := fun v hv ↦ hy0 v (List.mem_cons_of_mem b hv)
        rcases ih y' hlen hx' hy' with ⟨iht, ihf⟩
        have hht : (buildWord01 x' y').head? ≠ some true := by
          rcases eq_or_ne x' [] with rfl | hne
          · rw [List.length_eq_zero_iff.mp hlen]; simp [buildWord01]
          · rw [head?_buildWord01 (by rw [hlen]; exact List.length_pos_of_ne_nil hne)
              hlen.symm hy']
            simp
        have hhf : (List.replicate a true ++ buildWord01 x' y').head? ≠ some false := by
          rw [head?_replicate_append ha1 true _]; simp
        simp only [buildWord01, List.append_assoc]
        have hr1 := runsOf_replicate_not_append true b (List.replicate a true ++ buildWord01 x' y')
        have hr2 := runsOf_replicate_not_append false a (buildWord01 x' y')
        change runsOf true (List.replicate b false ++ _) = _ at hr1
        change runsOf false (List.replicate a true ++ _) = _ at hr2
        rw [hr1, runsOf_replicate_append ha1 hht, iht,
          runsOf_replicate_append hb1 hhf, hr2, ihf]
        exact ⟨rfl, rfl⟩
  refine ⟨h01, fun x ↦ ?_⟩
  induction x with
  | nil => intro y hy _ _; rw [List.length_eq_zero_iff.mp hy]; simp [buildWord10, runsOf]
  | cons a x' ih =>
    intro y hy hx hy0
    rcases y with _ | ⟨b, y'⟩
    · simp at hy
    · have hlen := Nat.succ.inj hy
      have ha1 := hx a List.mem_cons_self
      have hb1 := hy0 b List.mem_cons_self
      have hx' : ∀ v ∈ x', 1 ≤ v := fun v hv ↦ hx v (List.mem_cons_of_mem a hv)
      have hy' : ∀ v ∈ y', 1 ≤ v := fun v hv ↦ hy0 v (List.mem_cons_of_mem b hv)
      rcases ih y' hlen hx' hy' with ⟨iht, ihf⟩
      have hhf : (buildWord10 x' y').head? ≠ some false := by
        rcases eq_or_ne x' [] with rfl | hne
        · rw [List.length_eq_zero_iff.mp hlen]; simp [buildWord10]
        · rw [head?_buildWord10 (List.length_pos_of_ne_nil hne) hlen hx']; simp
      have hht : (List.replicate b false ++ buildWord10 x' y').head? ≠ some true := by
        rw [head?_replicate_append hb1 false _]; simp
      simp only [buildWord10, List.append_assoc]
      have hr1 := runsOf_replicate_not_append true b (buildWord10 x' y')
      have hr2 := runsOf_replicate_not_append false a (List.replicate b false ++ buildWord10 x' y')
      change runsOf true (List.replicate b false ++ _) = _ at hr1
      change runsOf false (List.replicate a true ++ _) = _ at hr2
      rw [runsOf_replicate_append ha1 hht, hr1, iht, hr2, runsOf_replicate_append hb1 hhf, ihf]
      exact ⟨rfl, rfl⟩

private lemma runsOf_buildWord00 {x y : List ℕ} (h : y.length = x.length + 1)
    (hx : ∀ v ∈ x, 1 ≤ v) (hy : ∀ v ∈ y, 1 ≤ v) :
    runsOf true (buildWord00 x y) = x ∧ runsOf false (buildWord00 x y) = y := by
  rcases y with _ | ⟨b, y'⟩
  · simp at h
  · have hlen := Nat.succ.inj h
    have hy' : ∀ v ∈ y', 1 ≤ v := fun v hv ↦ hy v (List.mem_cons_of_mem b hv)
    rcases runsOf_buildWord01_10.2 x y' hlen hx hy' with ⟨ht, hf⟩
    have hhf : (buildWord10 x y').head? ≠ some false := by
      rcases eq_or_ne x [] with rfl | hne
      · rw [List.length_eq_zero_iff.mp hlen]; simp [buildWord10]
      · rw [head?_buildWord10 (List.length_pos_of_ne_nil hne) hlen hx]; simp
    have hr1 := runsOf_replicate_not_append true b (buildWord10 x y')
    change runsOf true (List.replicate b false ++ _) = _ at hr1
    rw [buildWord00_cons hlen, hr1, ht, runsOf_replicate_append (hy b List.mem_cons_self) hhf, hf]
    exact ⟨rfl, rfl⟩

private lemma runsOf_buildWord11 {x y : List ℕ} (h : x.length = y.length + 1)
    (hx : ∀ v ∈ x, 1 ≤ v) (hy : ∀ v ∈ y, 1 ≤ v) :
    runsOf true (buildWord11 x y) = x ∧ runsOf false (buildWord11 x y) = y := by
  rcases x with _ | ⟨a, x'⟩
  · simp at h
  · have hlen := (Nat.succ.inj h).symm
    have hx' : ∀ v ∈ x', 1 ≤ v := fun v hv ↦ hx v (List.mem_cons_of_mem a hv)
    rcases runsOf_buildWord01_10.1 x' y hlen hx' hy with ⟨ht, hf⟩
    have hht : (buildWord01 x' y).head? ≠ some true := by
      rcases eq_or_ne x' [] with rfl | hne
      · rw [List.length_eq_zero_iff.mp hlen]; simp [buildWord01]
      · rw [head?_buildWord01 (by rw [hlen]; exact List.length_pos_of_ne_nil hne)
          hlen.symm hy]
        simp
    have hr2 := runsOf_replicate_not_append false a (buildWord01 x' y)
    change runsOf false (List.replicate a true ++ _) = _ at hr2
    rw [buildWord11_cons hlen, runsOf_replicate_append (hx a List.mem_cons_self) hht, ht, hr2, hf]
    exact ⟨rfl, rfl⟩

private lemma exists_replicate_append_of_head? {w : List Bool} {b : Bool}
    (hw : w.head? = some b) :
    ∃ k w', 1 ≤ k ∧ w = List.replicate k b ++ w' ∧ w'.head? ≠ some b ∧ w'.length < w.length := by
  induction w with
  | nil => simp at hw
  | cons c u ih =>
    simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    by_cases hu : u.head? = some c
    · rcases ih hu with ⟨k, w', hk, rfl, hw', hlt⟩
      exact ⟨k + 1, w', by omega, by simp [List.replicate_succ], hw',
        by simp only [List.length_cons] at hlt ⊢; omega⟩
    · exact ⟨1, u, le_rfl, rfl, hu, Nat.lt_succ_self _⟩

private lemma runsOf_reconstruct (w : List Bool) (hw : w ≠ []) :
    (∀ v ∈ runsOf true w, 1 ≤ v) ∧ (∀ v ∈ runsOf false w, 1 ≤ v) ∧
      (runsOf true w).sum = w.count true ∧ (runsOf false w).sum = w.count false ∧
      ((w.head? = some false ∧ w.getLast? = some false →
          (runsOf false w).length = (runsOf true w).length + 1 ∧
          buildWord00 (runsOf true w) (runsOf false w) = w) ∧
       (w.head? = some true ∧ w.getLast? = some false →
          1 ≤ (runsOf true w).length ∧ (runsOf false w).length = (runsOf true w).length ∧
          buildWord10 (runsOf true w) (runsOf false w) = w) ∧
       (w.head? = some true ∧ w.getLast? = some true →
          (runsOf true w).length = (runsOf false w).length + 1 ∧
          buildWord11 (runsOf true w) (runsOf false w) = w) ∧
       (w.head? = some false ∧ w.getLast? = some true →
          1 ≤ (runsOf true w).length ∧ (runsOf false w).length = (runsOf true w).length ∧
          buildWord01 (runsOf true w) (runsOf false w) = w)) := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    subst hn
    rcases List.exists_cons_of_ne_nil hw with ⟨b, u0, hbu0⟩
    have hhead_b : w.head? = some b := by simp [hbu0]
    rcases exists_replicate_append_of_head? hhead_b with ⟨k, w', hk, rfl, hw'h, hlt⟩
    rcases eq_or_ne w' [] with rfl | hw'ne
    · simp only [List.append_nil]
      cases b
      · have hr_t : runsOf true (List.replicate k false) = [] := by
          simpa [runsOf] using runsOf_replicate_not_append true k []
        have hr_f : runsOf false (List.replicate k false) = [k] := by
          simpa [runsOf] using runsOf_replicate_append (b := false) hk (w := []) (by simp)
        have hhd : (List.replicate k false).head? = some false :=
          by simpa using head?_replicate_append hk false []
        have hgl : (List.replicate k false).getLast? = some false :=
          getLast?_append_replicate (w := []) hk false
        rw [hr_t, hr_f, hhd, hgl]
        simp [hk, List.count_replicate, buildWord00]
      · have hr_t : runsOf true (List.replicate k true) = [k] := by
          simpa [runsOf] using runsOf_replicate_append (b := true) hk (w := []) (by simp)
        have hr_f : runsOf false (List.replicate k true) = [] := by
          simpa [runsOf] using runsOf_replicate_not_append false k []
        have hhd : (List.replicate k true).head? = some true :=
          by simpa using head?_replicate_append hk true []
        have hgl : (List.replicate k true).getLast? = some true :=
          getLast?_append_replicate (w := []) hk true
        rw [hr_t, hr_f, hhd, hgl]
        simp [hk, List.count_replicate, buildWord11]
    · rcases ih w'.length hlt w' hw'ne rfl with ⟨hpt, hpf, hst, hsf, h00, h10, h11, h01⟩
      have hw'_head : w'.head? = some (!b) := by
        rcases List.exists_cons_of_ne_nil hw'ne with ⟨d, _, hd⟩
        rw [hd, List.head?_cons] at hw'h ⊢
        cases b <;> cases d <;> simp_all
      have hgl_eq : (List.replicate k b ++ w').getLast? = w'.getLast? :=
        List.getLast?_append_of_ne_nil _ hw'ne
      have hhd_eq : (List.replicate k b ++ w').head? = some b := hhead_b
      cases b
      · have hr_t : runsOf true (List.replicate k false ++ w') = runsOf true w' :=
          runsOf_replicate_not_append true k w'
        have hr_f : runsOf false (List.replicate k false ++ w') = k :: runsOf false w' :=
          runsOf_replicate_append hk hw'h
        rw [hr_t, hr_f, hhd_eq, hgl_eq]
        have hct0 : (List.replicate k false).count true = 0 := by simp [List.count_replicate]
        have hcf0 : (List.replicate k false).count false = k := by simp
        refine ⟨hpt, fun v hv ↦ (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hk) (hpf v),
          by simp [hst, hct0], by simp [hsf, hcf0], ?_, by simp, by simp, ?_⟩
        · rintro ⟨_, hgl⟩
          rcases h10 ⟨hw'_head, hgl⟩ with ⟨_, hlen, hbw⟩
          exact ⟨by simp [hlen], by rw [buildWord00_cons hlen, hbw]⟩
        · rintro ⟨_, hgl⟩
          rcases h11 ⟨hw'_head, hgl⟩ with ⟨hlen, hbw⟩
          exact ⟨by omega, by simp [hlen], by rw [buildWord01_cons hlen, hbw]⟩
      · have hr_t : runsOf true (List.replicate k true ++ w') = k :: runsOf true w' :=
          runsOf_replicate_append hk hw'h
        have hr_f : runsOf false (List.replicate k true ++ w') = runsOf false w' :=
          runsOf_replicate_not_append false k w'
        rw [hr_t, hr_f, hhd_eq, hgl_eq]
        have hct0 : (List.replicate k true).count true = k := by simp
        have hcf0 : (List.replicate k true).count false = 0 := by simp [List.count_replicate]
        refine ⟨fun v hv ↦ (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hk) (hpt v), hpf,
          by simp [hst, hct0], by simp [hsf, hcf0], by simp, ?_, ?_, by simp⟩
        · rintro ⟨_, hgl⟩
          rcases h00 ⟨hw'_head, hgl⟩ with ⟨hlen, hbw⟩
          exact ⟨by simp, by simp [hlen], by rw [buildWord10_cons hlen, hbw]⟩
        · rintro ⟨_, hgl⟩
          rcases h01 ⟨hw'_head, hgl⟩ with ⟨_, hlen, hbw⟩
          exact ⟨by simp [hlen], by rw [buildWord11_cons hlen, hbw]⟩

private lemma count_true_of_len_count_false {w : List Bool} {m r : ℕ}
    (hlen : w.length = m + r) (hf : w.count false = r) : w.count true = m := by
  have hc := count_true_add_count_false w
  omega

private lemma sum_quadrant_bij (q : ℝ) (m r : ℕ) (b₁ b₂ : Bool)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (expFn : List ℕ → List ℕ → ℕ) (bwFn : List ℕ → List ℕ → List Bool)
    (S : Finset ℕ) (ℓ₁ ℓ₂ : ℕ → ℕ)
    (hℓ_inj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ℓ₁ s₁ = ℓ₁ s₂ → ℓ₂ s₁ = ℓ₂ s₂ → s₁ = s₂)
    (hfwd : ∀ w, w.length = m + r → w.count false = r → w.head? = some b₁ → w.getLast? = some b₂ →
      P₁ (listLongestRun true w) → P₂ (listLongestRun false w) →
      ∃ s ∈ S, (runsOf true w).length = ℓ₁ s ∧ (runsOf false w).length = ℓ₂ s ∧
        bwFn (runsOf true w) (runsOf false w) = w)
    (hbwd : ∀ s ∈ S, ∀ x y,
      x ∈ posCompositionsOfLength (ℓ₁ s) m → y ∈ posCompositionsOfLength (ℓ₂ s) r →
      (bwFn x y).length = m + r ∧ (bwFn x y).count false = r ∧
        (bwFn x y).head? = some b₁ ∧ (bwFn x y).getLast? = some b₂ ∧
        listLongestRun true (bwFn x y) = x.foldr max 0 ∧
        listLongestRun false (bwFn x y) = y.foldr max 0 ∧
        zeroOnePairs (bwFn x y) = expFn x y ∧
        runsOf true (bwFn x y) = x ∧ runsOf false (bwFn x y) = y) :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.head? = some b₁ ∧ w.getLast? = some b₂ ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ S,
      runPairQSum q expFn
        ((posCompositionsOfLength (ℓ₁ s) m).filter fun x ↦ P₁ (x.foldr max 0))
        ((posCompositionsOfLength (ℓ₂ s) r).filter fun y ↦ P₂ (y.foldr max 0)) := by
  let X := fun s ↦ (posCompositionsOfLength (ℓ₁ s) m).filter fun x ↦ P₁ (x.foldr max 0)
  let Y := fun s ↦ (posCompositionsOfLength (ℓ₂ s) r).filter fun y ↦ P₂ (y.foldr max 0)
  let T := S.sigma fun s ↦ X s ×ˢ Y s
  have hrhs : (∑ s ∈ S, runPairQSum q expFn (X s) (Y s)) =
      ∑ p ∈ T, q ^ expFn p.2.1 p.2.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [runPairQSum_def, ← Finset.sum_product']
  rw [hrhs]
  refine (Finset.sum_bij (fun p _ ↦ bwFn p.2.1 p.2.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hs, hxy⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_filter.mp hx with ⟨hx0, hP1⟩
    rcases Finset.mem_filter.mp hy with ⟨hy0, hP2⟩
    rcases hbwd p.1 hs p.2.1 p.2.2 hx0 hy0 with ⟨hlen, hcf, hhd, hgl, hl1, hl2, _, _, _⟩
    exact Finset.mem_filter.mpr ⟨mem_allBoolWords_iff.mpr hlen, hcf, hhd, hgl,
      hl1 ▸ hP1, hl2 ▸ hP2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨s₁, ⟨x₁, y₁⟩⟩
    rcases p₂ with ⟨s₂, ⟨x₂, y₂⟩⟩
    rcases Finset.mem_sigma.mp hp₁ with ⟨hs₁, hxy₁⟩
    rcases Finset.mem_product.mp hxy₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hs₂, hxy₂⟩
    rcases Finset.mem_product.mp hxy₂ with ⟨hx₂, hy₂⟩
    have hx₁0 := (Finset.mem_filter.mp hx₁).1
    have hy₁0 := (Finset.mem_filter.mp hy₁).1
    have hx₂0 := (Finset.mem_filter.mp hx₂).1
    have hy₂0 := (Finset.mem_filter.mp hy₂).1
    have hb₁ := hbwd s₁ hs₁ x₁ y₁ hx₁0 hy₁0
    have hb₂ := hbwd s₂ hs₂ x₂ y₂ hx₂0 hy₂0
    have hxeq : x₁ = x₂ := by rw [← hb₁.2.2.2.2.2.2.2.1, heq, hb₂.2.2.2.2.2.2.2.1]
    have hyeq : y₁ = y₂ := by rw [← hb₁.2.2.2.2.2.2.2.2, heq, hb₂.2.2.2.2.2.2.2.2]
    have hlen1 : ℓ₁ s₁ = ℓ₁ s₂ := by
      rw [← (mem_posCompositionsOfLength_iff.mp hx₁0).1, hxeq,
        (mem_posCompositionsOfLength_iff.mp hx₂0).1]
    have hlen2 : ℓ₂ s₁ = ℓ₂ s₂ := by
      rw [← (mem_posCompositionsOfLength_iff.mp hy₁0).1, hyeq,
        (mem_posCompositionsOfLength_iff.mp hy₂0).1]
    have hseq : s₁ = s₂ := hℓ_inj s₁ hs₁ s₂ hs₂ hlen1 hlen2
    subst hseq; subst hxeq; subst hyeq; rfl
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwlen, hcf, hhd, hgl, hP1, hP2⟩
    rw [mem_allBoolWords_iff] at hwlen
    have hwne : w ≠ [] := by intro h; simp [h] at hhd
    rcases runsOf_reconstruct w hwne with ⟨hpt, hpf, hst, hsf, _⟩
    have hct := count_true_of_len_count_false hwlen hcf
    rcases hfwd w hwlen hcf hhd hgl hP1 hP2 with ⟨s, hs, hl1, hl2, hbw⟩
    have hx0 : runsOf true w ∈ posCompositionsOfLength (ℓ₁ s) m :=
      mem_posCompositionsOfLength_iff.mpr ⟨hl1, hpt, hst.trans hct⟩
    have hy0 : runsOf false w ∈ posCompositionsOfLength (ℓ₂ s) r :=
      mem_posCompositionsOfLength_iff.mpr ⟨hl2, hpf, hsf.trans hcf⟩
    have hbx := hbwd s hs (runsOf true w) (runsOf false w) hx0 hy0
    refine ⟨⟨s, (runsOf true w, runsOf false w)⟩, Finset.mem_sigma.mpr ⟨hs,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx0, by rwa [← hbx.2.2.2.2.1, hbw]⟩,
        Finset.mem_filter.mpr ⟨hy0, by rwa [← hbx.2.2.2.2.2.1, hbw]⟩⟩⟩, hbw⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hs, hxy⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [(hbwd p.1 hs p.2.1 p.2.2
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1).2.2.2.2.2.2.1]

/-- Bijects the $q$-inversion generating sum over binary words of length `m + r` with `r`
failures starting in `false` and ending in `false` onto $(0, 0)$-alternating composition sums. -/
theorem sum_words_quadrant00_eq (q : ℝ) (m r : ℕ)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.head? = some false ∧ w.getLast? = some false ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 r,
      runPairQSum q exp00
        ((posCompositionsOfLength (s - 1) m).filter fun x ↦ P₁ (x.foldr max 0))
        ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0)) := by
  refine sum_quadrant_bij q m r false false P₁ P₂ exp00 buildWord00 (Finset.Icc 1 r)
    (· - 1) id (fun _ _ _ _ _ h ↦ h) ?_ ?_
  · intro w hlen hcf hhd hgl _ _
    have hwne : w ≠ [] := by intro h; simp [h] at hhd
    rcases runsOf_reconstruct w hwne with ⟨_, hpf, _, hsf, h00, _, _, _⟩
    rcases h00 ⟨hhd, hgl⟩ with ⟨hlen_rel, hbw⟩
    have hlen_le := length_le_sum_of_forall_pos hpf
    have hs1 : 1 ≤ (runsOf false w).length := by
      rcases eq_or_ne (runsOf false w) [] with he | hne
      · simp [he] at hlen_rel
      · exact List.length_pos_of_ne_nil hne
    exact ⟨(runsOf false w).length, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, by omega, rfl, hbw⟩
  · intro s hs x y hx hy
    rw [Finset.mem_Icc] at hs
    rcases mem_posCompositionsOfLength_iff.mp hx with ⟨hxlen, hxpos, hxsum⟩
    rcases mem_posCompositionsOfLength_iff.mp hy with ⟨hylen, hypos, hysum⟩
    have hrel : y.length = x.length + 1 := by simp only [id] at hylen; omega
    rcases count_buildWord00 hrel with ⟨_, hcf, hlen⟩
    rcases listLongestRun_buildWord00 hrel hxpos hypos with ⟨hl1, hl2⟩
    rcases runsOf_buildWord00 hrel hxpos hypos with ⟨hr1, hr2⟩
    exact ⟨by omega, hcf.trans hysum, head?_buildWord00 hrel hypos,
      getLast?_buildWord00 hrel hypos, hl1, hl2, zeroOnePairs_buildWord00 hrel, hr1, hr2⟩

/-- Bijects the $q$-inversion generating sum over binary words of length `m + r` with `r`
failures starting in `true` and ending in `false` onto $(1, 0)$-alternating composition sums. -/
theorem sum_words_quadrant10_eq (q : ℝ) (m r : ℕ)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.head? = some true ∧ w.getLast? = some false ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 r,
      runPairQSum q exp10
        ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
        ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0)) := by
  refine sum_quadrant_bij q m r true false P₁ P₂ exp10 buildWord10 (Finset.Icc 1 r)
    id id (fun _ _ _ _ _ h ↦ h) ?_ ?_
  · intro w hlen hcf hhd hgl _ _
    have hwne : w ≠ [] := by intro h; simp [h] at hhd
    rcases runsOf_reconstruct w hwne with ⟨_, hpf, _, hsf, _, h10, _, _⟩
    rcases h10 ⟨hhd, hgl⟩ with ⟨hs1, hlen_rel, hbw⟩
    have hlen_le := length_le_sum_of_forall_pos hpf
    exact ⟨(runsOf true w).length, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, rfl, hlen_rel, hbw⟩
  · intro s hs x y hx hy
    rw [Finset.mem_Icc] at hs
    rcases mem_posCompositionsOfLength_iff.mp hx with ⟨hxlen, hxpos, hxsum⟩
    rcases mem_posCompositionsOfLength_iff.mp hy with ⟨hylen, hypos, hysum⟩
    have hrel : y.length = x.length := by simp only [id] at hxlen hylen; omega
    rcases count_buildWord10 hrel with ⟨_, hcf, hlen⟩
    rcases listLongestRun_buildWord10 hrel hxpos hypos with ⟨hl1, hl2⟩
    rcases runsOf_buildWord01_10.2 x y hrel hxpos hypos with ⟨hr1, hr2⟩
    exact ⟨by omega, hcf.trans hysum,
      head?_buildWord10 (by simp only [id] at hxlen; omega) hrel hxpos,
      getLast?_buildWord10 (by simp only [id] at hxlen; omega) hrel hypos,
      hl1, hl2, zeroOnePairs_buildWord10 hrel, hr1, hr2⟩

/-- Bijects the $q$-inversion generating sum over binary words of length `m + r` with `r`
failures starting in `true` and ending in `true` onto $(1, 1)$-alternating composition sums. -/
theorem sum_words_quadrant11_eq (q : ℝ) (m r : ℕ)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.head? = some true ∧ w.getLast? = some true ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 (r + 1),
      runPairQSum q exp11
        ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
        ((posCompositionsOfLength (s - 1) r).filter fun y ↦ P₂ (y.foldr max 0)) := by
  refine sum_quadrant_bij q m r true true P₁ P₂ exp11 buildWord11 (Finset.Icc 1 (r + 1))
    id (· - 1) (fun _ _ _ _ h _ ↦ h) ?_ ?_
  · intro w hlen hcf hhd hgl _ _
    have hwne : w ≠ [] := by intro h; simp [h] at hhd
    rcases runsOf_reconstruct w hwne with ⟨_, hpf, _, hsf, _, _, h11, _⟩
    rcases h11 ⟨hhd, hgl⟩ with ⟨hlen_rel, hbw⟩
    have hlen_le := length_le_sum_of_forall_pos hpf
    have hs1 : 1 ≤ (runsOf true w).length := by
      rcases eq_or_ne (runsOf true w) [] with he | hne
      · simp [he] at hlen_rel
      · exact List.length_pos_of_ne_nil hne
    exact ⟨(runsOf true w).length, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, rfl, by omega, hbw⟩
  · intro s hs x y hx hy
    rw [Finset.mem_Icc] at hs
    rcases mem_posCompositionsOfLength_iff.mp hx with ⟨hxlen, hxpos, hxsum⟩
    rcases mem_posCompositionsOfLength_iff.mp hy with ⟨hylen, hypos, hysum⟩
    have hrel : x.length = y.length + 1 := by simp only [id] at hxlen; omega
    rcases count_buildWord11 hrel with ⟨_, hcf, hlen⟩
    rcases listLongestRun_buildWord11 hrel hxpos hypos with ⟨hl1, hl2⟩
    rcases runsOf_buildWord11 hrel hxpos hypos with ⟨hr1, hr2⟩
    exact ⟨by omega, hcf.trans hysum, head?_buildWord11 hrel hxpos,
      getLast?_buildWord11 hrel hxpos, hl1, hl2, zeroOnePairs_buildWord11 hrel, hr1, hr2⟩

/-- Bijects the $q$-inversion generating sum over binary words of length `m + r` with `r`
failures starting in `false` and ending in `true` onto $(0, 1)$-alternating composition sums. -/
theorem sum_words_quadrant01_eq (q : ℝ) (m r : ℕ)
    (P₁ P₂ : ℕ → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ w ∈ (allBoolWords (m + r)).filter (fun w ↦
        w.count false = r ∧ w.head? = some false ∧ w.getLast? = some true ∧
          P₁ (listLongestRun true w) ∧ P₂ (listLongestRun false w)),
      q ^ zeroOnePairs w =
    ∑ s ∈ Finset.Icc 1 r,
      runPairQSum q exp01
        ((posCompositionsOfLength s m).filter fun x ↦ P₁ (x.foldr max 0))
        ((posCompositionsOfLength s r).filter fun y ↦ P₂ (y.foldr max 0)) := by
  refine sum_quadrant_bij q m r false true P₁ P₂ exp01 buildWord01 (Finset.Icc 1 r)
    id id (fun _ _ _ _ _ h ↦ h) ?_ ?_
  · intro w hlen hcf hhd hgl _ _
    have hwne : w ≠ [] := by intro h; simp [h] at hhd
    rcases runsOf_reconstruct w hwne with ⟨_, hpf, _, hsf, _, _, _, h01⟩
    rcases h01 ⟨hhd, hgl⟩ with ⟨hs1, hlen_rel, hbw⟩
    have hlen_le := length_le_sum_of_forall_pos hpf
    exact ⟨(runsOf true w).length, Finset.mem_Icc.mpr ⟨hs1, by omega⟩, rfl, hlen_rel, hbw⟩
  · intro s hs x y hx hy
    rw [Finset.mem_Icc] at hs
    rcases mem_posCompositionsOfLength_iff.mp hx with ⟨hxlen, hxpos, hxsum⟩
    rcases mem_posCompositionsOfLength_iff.mp hy with ⟨hylen, hypos, hysum⟩
    have hrel : y.length = x.length := by simp only [id] at hxlen hylen; omega
    rcases count_buildWord01 hrel with ⟨_, hcf, hlen⟩
    rcases listLongestRun_buildWord01 hrel hxpos hypos with ⟨hl1, hl2⟩
    rcases runsOf_buildWord01_10.1 x y hrel hxpos hypos with ⟨hr1, hr2⟩
    exact ⟨by omega, hcf.trans hysum,
      head?_buildWord01 (by simp only [id] at hylen; omega) hrel.symm hypos,
      getLast?_buildWord01 (by simp only [id] at hxlen; omega) hrel hxpos,
      hl1, hl2, zeroOnePairs_buildWord01 hrel, hr1, hr2⟩

end Papers.arxiv_2206_13053
