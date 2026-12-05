module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Ikenmeyer, Igor Pak, and Greta Panova, "Positivity of the Symmetric Group Characters
Is as Hard as the Polynomial Time Hierarchy", arXiv:2207.05423 (IMRN 2023,
https://doi.org/10.1093/imrn/rnad273), https://arxiv.org/abs/2207.05423. Original paper copyright
(c) 2022-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.CountingComplexity.CountingProblems

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Unary and Binary Complexity of the Character-Difference Construction

Formalizes the complexity-theoretic analysis of the explicit character-difference list construction
`charDiffLists` of Ikenmeyer, Pak, and Panova (`arXiv:2207.05423`, Proposition `p:char-part3`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Variants and equivalences**: `charDiffLists`, the single-pass sorted variant
  `charDiffListsOfSorted` (equal on weakly decreasing `d`), and the descending counting-sort
  variant `charDiffListsCountingSort` (equal for all `c, d`).
* **Polynomial-time upper bounds**: `computableInPolyTime_charDiffLists_unary` over prefix-free
  unary list encodings `encodeNatListUnary` and `computableInPolyTime_charDiffLists_binary` over
  binary list encodings `encodeBinaryNatList`.
* **Linear-time lower bounds**: `not_computableInTime_linear_charDiffLists_unary` (quadratic
  blowup) and `not_computableInTime_linear_charDiffLists_binary` ($\Omega(r \cdot 2^r)$ bit-length
  blowup).
-/

public section

namespace Papers.arxiv_2207_05423

open Computability

/-! ### Section 1: Character-Difference Lists and Sorting Equivalences -/

/-- Explicit construction of the two positive lists `(lamList, alphaList)` realizing a difference
of ordered set partition counts as a single Specht character value. -/
@[expose] def charDiffLists (c d : List ℕ) : List ℕ × List ℕ :=
  let dPos := (d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)
  let m := max (c.foldl max 0) (dPos.foldl max 0) + 5
  let b := (m + 4) :: (m + 1) :: dPos
  let p := b.length + 1
  (b.map (p * ·), (p * 2 + 1) :: (p * m - 1) :: ((m - 3) :: c).map (p * ·))

/-- Unfolding lemma for `charDiffLists`. -/
theorem charDiffLists_def (c d : List ℕ) :
    charDiffLists c d =
      let dPos := (d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)
      let m := max (c.foldl max 0) (dPos.foldl max 0) + 5
      let b := (m + 4) :: (m + 1) :: dPos
      let p := b.length + 1
      (b.map (p * ·), (p * 2 + 1) :: (p * m - 1) :: ((m - 3) :: c).map (p * ·)) := by rfl

/-- Single-pass variant of `charDiffLists` omitting `mergeSort` when `d` is already sorted. -/
@[expose] def charDiffListsOfSorted (c d : List ℕ) : List ℕ × List ℕ :=
  let dPos := d.filter (fun x ↦ decide (0 < x))
  let m := max (c.foldl max 0) (dPos.foldl max 0) + 5
  let b := (m + 4) :: (m + 1) :: dPos
  let p := b.length + 1
  (b.map (p * ·), (p * 2 + 1) :: (p * m - 1) :: ((m - 3) :: c).map (p * ·))

/-- Unfolding lemma for `charDiffListsOfSorted`. -/
theorem charDiffListsOfSorted_def (c d : List ℕ) :
    charDiffListsOfSorted c d =
      let dPos := d.filter (fun x ↦ decide (0 < x))
      let m := max (c.foldl max 0) (dPos.foldl max 0) + 5
      let b := (m + 4) :: (m + 1) :: dPos
      let p := b.length + 1
      (b.map (p * ·), (p * 2 + 1) :: (p * m - 1) :: ((m - 3) :: c).map (p * ·)) := by rfl

/-- Descending counting-sort variant of `charDiffLists`. -/
@[expose] def charDiffListsCountingSort (c d : List ℕ) : List ℕ × List ℕ :=
  let dPos := (List.range (d.foldl max 0 + 1)).reverse.flatMap
    (fun v ↦ if 0 < v then List.replicate (d.count v) v else [])
  let m := max (c.foldl max 0) (dPos.foldl max 0) + 5
  let b := (m + 4) :: (m + 1) :: dPos
  let p := b.length + 1
  (b.map (p * ·), (p * 2 + 1) :: (p * m - 1) :: ((m - 3) :: c).map (p * ·))

/-- Unfolding lemma for `charDiffListsCountingSort`. -/
theorem charDiffListsCountingSort_def (c d : List ℕ) :
    charDiffListsCountingSort c d =
      let dPos := (List.range (d.foldl max 0 + 1)).reverse.flatMap
        (fun v ↦ if 0 < v then List.replicate (d.count v) v else [])
      let m := max (c.foldl max 0) (dPos.foldl max 0) + 5
      let b := (m + 4) :: (m + 1) :: dPos
      let p := b.length + 1
      (b.map (p * ·), (p * 2 + 1) :: (p * m - 1) :: ((m - 3) :: c).map (p * ·)) := by rfl

private lemma mergeSort_ge_pairwise (b : List ℕ) : (b.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := by
  have hp := List.pairwise_mergeSort (le := fun x y : ℕ ↦ decide (x ≥ y))
    (fun x y z hxy hyz ↦ decide_eq_true (le_trans (of_decide_eq_true hyz) (of_decide_eq_true hxy)))
    (fun x y ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total y x) b
  exact hp.imp fun h ↦ of_decide_eq_true h

/-- When `d` is weakly decreasing, `charDiffLists` agrees with the single-pass
`charDiffListsOfSorted`. -/
theorem charDiffLists_eq_of_pairwise {c d : List ℕ} (hd : d.Pairwise (· ≥ ·)) :
    charDiffLists c d = charDiffListsOfSorted c d := by
  have hfilt : (d.filter (fun x ↦ decide (0 < x))).Pairwise (· ≥ ·) := hd.filter _
  have hsort : (d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·) =
      d.filter (fun x ↦ decide (0 < x)) :=
    (List.mergeSort_perm _ _).eq_of_pairwise' (mergeSort_ge_pairwise _) hfilt
  rw [charDiffLists_def, charDiffListsOfSorted_def]
  dsimp only
  rw [hsort]

private lemma foldl_max_le_iff (l : List ℕ) (init B : ℕ) :
    l.foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ l, x ≤ B := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih (max init a), max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma le_foldl_max (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init :=
  (foldl_max_le_iff l init (l.foldl max init)).mp le_rfl

private lemma foldl_max_eq_of_pos_mem {l₁ l₂ : List ℕ}
    (h₁ : ∀ x ∈ l₁, 0 < x → x ∈ l₂) (h₂ : ∀ x ∈ l₂, 0 < x → x ∈ l₁) :
    l₁.foldl max 0 = l₂.foldl max 0 := by
  refine le_antisymm ((foldl_max_le_iff l₁ 0 _).mpr ⟨Nat.zero_le _, fun x hx ↦ ?_⟩)
    ((foldl_max_le_iff l₂ 0 _).mpr ⟨Nat.zero_le _, fun x hx ↦ ?_⟩)
  · by_cases hx0 : x = 0
    · simp [hx0]
    · exact (le_foldl_max l₂ 0).2 x (h₁ x hx (Nat.pos_of_ne_zero hx0))
  · by_cases hx0 : x = 0
    · simp [hx0]
    · exact (le_foldl_max l₁ 0).2 x (h₂ x hx (Nat.pos_of_ne_zero hx0))

private lemma foldl_max_dPos (d : List ℕ) :
    ((d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)).foldl max 0 = d.foldl max 0 := by
  refine foldl_max_eq_of_pos_mem (fun x hx _ ↦ ?_) (fun x hx hpos ↦ ?_)
  · exact (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp hx)).1
  · exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨hx, decide_eq_true hpos⟩)

private lemma pairwise_range_lt (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, fun a ha b hb ↦ ?_⟩
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

private lemma pairwise_range_reverse_ge (n : ℕ) :
    (List.range n).reverse.Pairwise (· ≥ ·) := by
  rw [List.pairwise_reverse]
  exact (pairwise_range_lt n).imp fun h ↦ le_of_lt h

private lemma pairwise_flatMap_replicate (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (f : ℕ → ℕ) :
    (l.flatMap fun v ↦ List.replicate (f v) v).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    have ha := List.pairwise_cons.mp hl
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih ha.2, fun x hx y hy ↦ ?_⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hy
    obtain ⟨_, hy_eq⟩ := List.mem_replicate.mp hyw
    subst hy_eq
    exact ha.1 y hw

private lemma count_flatMap_replicate_of_nodup (l : List ℕ) (hl : l.Nodup) (f : ℕ → ℕ) (x : ℕ) :
    (l.flatMap fun v ↦ List.replicate (f v) v).count x = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.count_append, ih hnd.2]
    by_cases hxa : x = a
    · subst hxa
      simp [hnd.1]
    · simp [List.count_replicate, Ne.symm hxa, hxa]

private lemma count_filter_pos (d : List ℕ) (x : ℕ) :
    (d.filter (fun z ↦ decide (0 < z))).count x = if 0 < x then d.count x else 0 := by
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte]
    induction d with
    | nil => simp
    | cons y ys ih =>
      rw [List.filter_cons]
      by_cases hy : 0 < y
      · simp [hy, List.count_cons, ih]
      · have hyx : y ≠ x := fun h ↦ hy (h ▸ hx)
        simp [hy, hyx, ih]
  · simp only [hx, ↓reduceIte]
    exact List.count_eq_zero.mpr fun hm ↦ hx (of_decide_eq_true (List.mem_filter.mp hm).2)

private lemma dPos_eq_countingSort (d : List ℕ) :
    (d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·) =
      (List.range (d.foldl max 0 + 1)).reverse.flatMap
        (fun v ↦ if 0 < v then List.replicate (d.count v) v else []) := by
  let dFilt := d.filter (fun x ↦ decide (0 < x))
  let dSort := dFilt.mergeSort (· ≥ ·)
  let g (v : ℕ) : ℕ := if 0 < v then d.count v else 0
  have hrew : (fun v ↦ if 0 < v then List.replicate (d.count v) v else []) =
      (fun v ↦ List.replicate (g v) v) := funext fun v ↦ by
    dsimp only [g]
    split_ifs <;> rfl
  rw [hrew]
  let l := (List.range (d.foldl max 0 + 1)).reverse
  have hl_nd : l.Nodup := List.nodup_reverse.mpr List.nodup_range
  have hperm : dSort.Perm (l.flatMap fun v ↦ List.replicate (g v) v) := by
    refine (List.mergeSort_perm dFilt _).trans (List.perm_iff_count.mpr fun x ↦ ?_)
    rw [count_flatMap_replicate_of_nodup l hl_nd g x]
    have hfilt_cnt : dFilt.count x = g x := count_filter_pos d x
    rw [hfilt_cnt]
    by_cases hx : x ∈ l
    · simp [hx]
    · have hnot : x ∉ d := fun hxd ↦ hx (by
        simp only [l, List.mem_reverse, List.mem_range]
        exact Nat.lt_succ_of_le ((le_foldl_max d 0).2 x hxd))
      have hc0 : d.count x = 0 := List.count_eq_zero.mpr hnot
      simp [hx, g, hc0]
  exact hperm.eq_of_pairwise' (mergeSort_ge_pairwise dFilt)
    (pairwise_flatMap_replicate l (pairwise_range_reverse_ge _) g)

/-- `charDiffLists` coincides with the descending counting-sort construction
`charDiffListsCountingSort`. -/
theorem charDiffLists_eq_countingSort (c d : List ℕ) :
    charDiffLists c d = charDiffListsCountingSort c d := by
  rw [charDiffLists_def, charDiffListsCountingSort_def]
  dsimp only
  rw [dPos_eq_countingSort d]

/-! ### Section 2: Unary List Encoding and Token Extraction -/

/-- Prefix-free unary encoding of `xs : List ℕ` as length token followed by element tokens. -/
@[expose] def encodeNatListUnary (xs : List ℕ) : List Bool :=
  encodeUnaryToken xs.length ++ xs.flatMap encodeUnaryToken

/-- Unfolding lemma for `encodeNatListUnary`. -/
theorem encodeNatListUnary_def (xs : List ℕ) :
    encodeNatListUnary xs = encodeUnaryToken xs.length ++ xs.flatMap encodeUnaryToken := by rfl

private lemma encodeNatListUnary_eq_flatMap (xs : List ℕ) :
    encodeNatListUnary xs = (xs.length :: xs).flatMap encodeUnaryToken := by
  rw [encodeNatListUnary_def, List.flatMap_cons]

/-- Reading token `0` of `encodeNatListUnary xs` recovers `xs.length`. -/
@[simp, grind =]
theorem nthUnaryTok_encodeNatListUnary_zero (xs : List ℕ) :
    nthUnaryTok (encodeNatListUnary xs) 0 = xs.length := by
  rw [encodeNatListUnary_eq_flatMap, nthUnaryTok_flatMap_encodeUnaryToken]
  rfl

/-- Reading token `i + 1` of `encodeNatListUnary xs` recovers `xs.getD i 0`. -/
@[simp, grind =]
theorem nthUnaryTok_encodeNatListUnary_succ (xs : List ℕ) (i : ℕ) :
    nthUnaryTok (encodeNatListUnary xs) (i + 1) = xs.getD i 0 := by
  rw [encodeNatListUnary_eq_flatMap, nthUnaryTok_flatMap_encodeUnaryToken]
  rfl

private lemma length_flatMap_encodeUnaryToken (xs : List ℕ) :
    (xs.flatMap encodeUnaryToken).length = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeUnaryToken, List.sum_cons,
      List.length_cons, ih]
    omega

private lemma length_encodeNatListUnary (xs : List ℕ) :
    (encodeNatListUnary xs).length = xs.sum + 2 * xs.length + 1 := by
  rw [encodeNatListUnary_def, List.length_append, length_encodeUnaryToken,
    length_flatMap_encodeUnaryToken]
  omega

private lemma sum_le_length_encodeNatListUnary (xs : List ℕ) :
    xs.sum ≤ (encodeNatListUnary xs).length := by
  rw [length_encodeNatListUnary]
  omega

/-! ### Section 3: Polynomial-Time Combinator Helpers -/

section PolyHelpers

private abbrev BoolList : List Bool → List Bool := id

section Comb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private abbrev PTime := @ComputableInPolyTime
private lemma pfst [Finite αΓ] [Finite βΓ] : PTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : PTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ) (b : β) :
    PTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma ple {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pmax {f g : α → ℕ} (hf : PTime ea unaryUnit f) (hg : PTime ea unaryUnit g) :
    PTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h]; omega
private lemma papp {f g : α → List Bool} (hf : PTime ea BoolList f) (hg : PTime ea BoolList g) :
    PTime ea BoolList (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma petok {f : α → ℕ} (hf : PTime ea unaryUnit f) :
    PTime ea BoolList (fun x ↦ encodeUnaryToken (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryToken
private lemma pnthTok {f : α → List Bool} {g : α → ℕ} (hf : PTime ea BoolList f)
    (hg : PTime ea unaryUnit g) : PTime ea unaryUnit (fun x ↦ nthUnaryTok (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryTok
private lemma reencode_target {f : α → β} {g : α → List βΓ}
    (hg : PTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, eb (f x) = g x) : PTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩
end Comb

private lemma foldl_max_take_succ (xs : List ℕ) (k init : ℕ) :
    (xs.take (k + 1)).foldl max init = max ((xs.take k).foldl max init) (xs.getD k 0) := by
  induction xs generalizing k init with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k' => simpa [List.take_succ_cons, List.getD_cons_succ] using ih k' (max init a)

private lemma foldl_max_le_sum (l : List ℕ) : l.foldl max 0 ≤ l.sum := by
  have h : ∀ init : ℕ, l.foldl max init ≤ max init l.sum := by
    induction l with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init
      refine (ih (max init y)).trans ?_
      simp only [List.sum_cons, max_le_iff]
      exact ⟨⟨le_max_left _ _, le_trans (Nat.le_add_right y _) (le_max_right _ _)⟩,
        le_trans (Nat.le_add_left _ y) (le_max_right _ _)⟩
  simpa using h 0

private lemma sum_take_le_sum (l : List ℕ) (k : ℕ) : (l.take k).sum ≤ l.sum := by
  have h := congrArg List.sum (List.take_append_drop k l)
  rw [List.sum_append] at h
  omega

private lemma list_range_succ_eq (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 2) = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = 0 :: (List.range n).map (· + 1) ++ [n + 1] := by rw [ih]
      _ = 0 :: (List.range n ++ [n]).map (· + 1) := by simp
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [← List.range_succ]

end PolyHelpers

/-! ### Section 4: Polynomial-Time Computability in Unary -/

section UnaryPolyTime

private lemma encUnary_id :
    PTime encodeNatListUnary BoolList encodeNatListUnary :=
  (computableInPolyTime_id BoolList).reencode fun _ ↦ rfl

private lemma pfoldl_max_unary :
    PTime encodeNatListUnary unaryUnit (fun xs ↦ xs.foldl max 0) := by
  let enc := encodeNatListUnary
  let step : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
    encodeUnaryToken (max (nthUnaryTok q.2 0) (nthUnaryTok (encodeNatListUnary q.1.1) (q.1.2 + 1)))
  have hstep : PTime (encodeProdList (encodeProdList enc unaryUnit) BoolList) BoolList step :=
    petok (pmax (pnthTok psnd (pconst _ unaryUnit 0))
      (pnthTok ((pfst.comp pfst).comp encUnary_id)
        (padd (pfst.comp psnd) (pconst _ unaryUnit 1))))
  have hbound : PTime enc unaryUnit List.length :=
    (pnthTok encUnary_id (pconst _ unaryUnit 0)).of_eq fun xs ↦
      nthUnaryTok_encodeNatListUnary_zero xs
  have hinv : ∀ xs k, iterUnary step (fun _ ↦ encodeUnaryToken 0) xs k =
      encodeUnaryToken ((xs.take k).foldl max 0) := fun xs k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [nthUnaryTok_encodeNatListUnary_succ, foldl_max_take_succ]
      congr 2
      have h0 : encodeUnaryToken ((xs.take k).foldl max 0) =
          ([(xs.take k).foldl max 0]).flatMap encodeUnaryToken := by simp
      rw [h0, nthUnaryTok_flatMap_encodeUnaryToken]
      rfl
  have hiter := hbound.iterate_unary (pconst enc BoolList (encodeUnaryToken 0)) hstep Polynomial.X
    fun xs j _ ↦ by
      rw [hinv xs j, length_encodeUnaryToken, Polynomial.eval_X]
      have h1 := (foldl_max_le_sum (xs.take j)).trans (sum_take_le_sum xs j)
      rw [length_encodeNatListUnary]
      omega
  refine (pnthTok hiter (pconst _ unaryUnit 0)).of_eq fun xs ↦ ?_
  rw [hinv xs xs.length, List.take_length]
  have h0 : encodeUnaryToken (xs.foldl max 0) = ([xs.foldl max 0]).flatMap encodeUnaryToken := by
    simp
  rw [h0, nthUnaryTok_flatMap_encodeUnaryToken]
  rfl

private lemma count_eq_range_filter (xs : List ℕ) (v : ℕ) :
    xs.count v = ((List.range xs.length).filter (fun i ↦ decide (xs.getD i 0 = v))).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, list_range_succ_eq, List.filter_cons]
    have hrest : (((List.range as.length).map (· + 1)).filter
        (fun i ↦ decide ((a :: as).getD i 0 = v))).length =
        ((List.range as.length).filter (fun i ↦ decide (as.getD i 0 = v))).length := by
      rw [List.filter_map, List.length_map]
      congr 1
    rw [List.count_cons]
    by_cases hav : a = v
    · subst hav
      simp only [beq_self_eq_true, ↓reduceIte, List.getD_cons_zero, decide_true, List.length_cons]
      rw [hrest, ih]
    · simp only [beq_iff_eq, hav, ↓reduceIte, add_zero, List.getD_cons_zero, decide_false,
        Bool.false_eq_true]
      rw [hrest, ih]

private lemma filter_pos_length_eq_range (xs : List ℕ) :
    (xs.filter (fun x ↦ decide (0 < x))).length =
      ((List.range xs.length).filter (fun i ↦ decide (0 < xs.getD i 0))).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, list_range_succ_eq, List.filter_cons, List.filter_cons]
    have hrest : (((List.range as.length).map (· + 1)).filter
        (fun i ↦ decide (0 < (a :: as).getD i 0))).length =
        ((List.range as.length).filter (fun i ↦ decide (0 < as.getD i 0))).length := by
      rw [List.filter_map, List.length_map]
      congr 1
    by_cases ha : 0 < a
    · simp only [ha, decide_true, ↓reduceIte, List.length_cons, List.getD_cons_zero]
      rw [hrest, ih]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero]
      rw [hrest, ih]

private lemma flatMap_encodeUnaryToken_eq_range (xs : List ℕ) (s : ℕ) :
    ((xs.map (s * ·)).flatMap encodeUnaryToken) =
      (List.range xs.length).flatMap (fun i ↦ encodeUnaryToken (s * xs.getD i 0)) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, List.map_cons, List.flatMap_cons]
    conv_rhs => rw [list_range_succ_eq, List.flatMap_cons, List.flatMap_map]
    simp [ih]

private lemma replicate_map_flatMap_eq_range (k v s : ℕ) :
    (((List.replicate k v).map (s * ·)).flatMap encodeUnaryToken) =
      (List.range k).flatMap (fun _ ↦ encodeUnaryToken (s * v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.flatMap_cons, ih]
    conv_rhs => rw [list_range_succ_eq, List.flatMap_cons, List.flatMap_map]

private lemma range_reverse_eq_map_sub (M : ℕ) :
    (List.range (M + 1)).reverse = (List.range (M + 1)).map (fun r ↦ M - r) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_reverse, List.length_range] at hi
  simp [List.getElem_reverse]

private lemma countingSort_flatMap_encodeUnaryToken (d : List ℕ) (s : ℕ) :
    let dPos := (List.range (d.foldl max 0 + 1)).reverse.flatMap
      (fun v ↦ if 0 < v then List.replicate (d.count v) v else [])
    (dPos.map (s * ·)).flatMap encodeUnaryToken =
      (List.range (d.foldl max 0)).flatMap fun r ↦
        (List.range (d.count (d.foldl max 0 - r))).flatMap fun _ ↦
          encodeUnaryToken (s * (d.foldl max 0 - r)) := by
  dsimp only
  set M := d.foldl max 0
  have h1 : (List.range (M + 1)).reverse.flatMap
      (fun v ↦ if 0 < v then List.replicate (d.count v) v else []) =
      (List.range M).flatMap (fun r ↦ List.replicate (d.count (M - r)) (M - r)) := by
    rw [range_reverse_eq_map_sub M, List.flatMap_map, List.range_succ, List.flatMap_append]
    have hlast : ([M].flatMap fun x ↦
        if 0 < M - x then List.replicate (d.count (M - x)) (M - x) else []) = [] := by
      simp
    rw [hlast, List.append_nil]
    refine List.flatMap_congr fun x hx ↦ ?_
    have hxm := List.mem_range.mp hx
    exact ite_eq_left_iff.mpr (by omega)
  rw [h1, List.map_flatMap, List.flatMap_assoc]
  refine List.flatMap_congr fun r _ ↦ ?_
  exact replicate_map_flatMap_eq_range (d.count (M - r)) (M - r) s

/-- `charDiffLists` is computable in polynomial time under the prefix-free unary list encoding. -/
theorem computableInPolyTime_charDiffLists_unary :
    ComputableInPolyTime
      (encodeProdList encodeNatListUnary encodeNatListUnary)
      (encodeProdList encodeNatListUnary encodeNatListUnary)
      (fun p ↦ charDiffLists p.1 p.2) := by
  let enc := encodeProdList encodeNatListUnary encodeNatListUnary
  let encR := encodeProdList enc unaryUnit
  let encRI := encodeProdList encR unaryUnit
  have hcL : PTime enc BoolList (fun p : List ℕ × List ℕ ↦ encodeNatListUnary p.1) :=
    pfst.comp encUnary_id
  have hdL : PTime enc BoolList (fun p : List ℕ × List ℕ ↦ encodeNatListUnary p.2) :=
    psnd.comp encUnary_id
  have hcLen : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦ p.1.length) :=
    (pnthTok hcL (pconst _ unaryUnit 0)).of_eq fun p ↦ nthUnaryTok_encodeNatListUnary_zero p.1
  have hdLen : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦ p.2.length) :=
    (pnthTok hdL (pconst _ unaryUnit 0)).of_eq fun p ↦ nthUnaryTok_encodeNatListUnary_zero p.2
  have hcMax : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦ p.1.foldl max 0) :=
    pfst.comp pfoldl_max_unary
  have hdMax : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦ p.2.foldl max 0) :=
    psnd.comp pfoldl_max_unary
  have hlenDPos : PTime enc unaryUnit
      (fun p : List ℕ × List ℕ ↦
        ((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length) :=
    hdLen.count_lt (plt (pconst _ unaryUnit 0)
      ((pnthTok (pfst.comp hdL) (padd psnd (pconst _ unaryUnit 1))).of_eq fun q ↦
        nthUnaryTok_encodeNatListUnary_succ q.1.2 q.2))
  have hm : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦
      max (p.1.foldl max 0) (p.2.foldl max 0) + 5) :=
    padd (pmax hcMax hdMax) (pconst _ unaryUnit 5)
  have hscale : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦
      ((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) :=
    padd hlenDPos (pconst _ unaryUnit 3)
  have hcnt : PTime encR unaryUnit (fun q : (List ℕ × List ℕ) × ℕ ↦
      ((List.range q.1.2.length).filter
        (fun i ↦ decide (q.1.2.getD i 0 = q.1.2.foldl max 0 - q.2))).length) := by
    have hvalI : PTime encRI unaryUnit (fun s : ((List ℕ × List ℕ) × ℕ) × ℕ ↦
        s.1.1.2.getD s.2 0) :=
      (pnthTok ((pfst.comp pfst).comp hdL) (padd psnd (pconst _ unaryUnit 1))).of_eq fun s ↦
        nthUnaryTok_encodeNatListUnary_succ s.1.1.2 s.2
    have htarget : PTime encRI unaryUnit (fun s : ((List ℕ × List ℕ) × ℕ) × ℕ ↦
        s.1.1.2.foldl max 0 - s.1.2) :=
      psub ((pfst.comp pfst).comp hdMax) (pfst.comp psnd)
    exact (pfst.comp hdLen).count_lt (peq hvalI htarget)
  have hdPosEnc : PTime enc BoolList (fun p : List ℕ × List ℕ ↦
      (List.range (p.2.foldl max 0)).flatMap fun r ↦
        (List.range ((List.range p.2.length).filter
          (fun i ↦ decide (p.2.getD i 0 = p.2.foldl max 0 - r))).length).flatMap fun _ ↦
            encodeUnaryToken
              ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
                (p.2.foldl max 0 - r))) :=
    hdMax.build_flatMap_bool
      (hcnt.build_flatMap_bool
        (petok (pmul ((pfst.comp pfst).comp hscale)
          (psub ((pfst.comp pfst).comp hdMax) (pfst.comp psnd)))))
  have hf1_enc : PTime enc BoolList (fun p : List ℕ × List ℕ ↦
      encodeUnaryToken
        (((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 2) ++
      encodeUnaryToken
        ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
          (max (p.1.foldl max 0) (p.2.foldl max 0) + 5 + 4)) ++
      encodeUnaryToken
        ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
          (max (p.1.foldl max 0) (p.2.foldl max 0) + 5 + 1)) ++
      (List.range (p.2.foldl max 0)).flatMap fun r ↦
        (List.range ((List.range p.2.length).filter
          (fun i ↦ decide (p.2.getD i 0 = p.2.foldl max 0 - r))).length).flatMap fun _ ↦
            encodeUnaryToken
              ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
                (p.2.foldl max 0 - r))) :=
    papp (papp (papp (petok (padd hlenDPos (pconst _ unaryUnit 2)))
      (petok (pmul hscale (padd hm (pconst _ unaryUnit 4)))))
      (petok (pmul hscale (padd hm (pconst _ unaryUnit 1))))) hdPosEnc
  have hf1 : PTime enc encodeNatListUnary (fun p ↦ (charDiffLists p.1 p.2).1) := by
    refine reencode_target hf1_enc fun ⟨c, d⟩ ↦ ?_
    dsimp only
    rw [charDiffLists_eq_countingSort, charDiffListsCountingSort_def]
    dsimp only
    set dPos := (List.range (d.foldl max 0 + 1)).reverse.flatMap
      (fun v ↦ if 0 < v then List.replicate (d.count v) v else [])
    have hdPos_eq : dPos = (d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·) :=
      (dPos_eq_countingSort d).symm
    have hmax_eq : dPos.foldl max 0 = d.foldl max 0 := by rw [hdPos_eq, foldl_max_dPos]
    have hlen_eq : dPos.length =
        ((List.range d.length).filter (fun i ↦ decide (0 < d.getD i 0))).length := by
      rw [hdPos_eq, (List.mergeSort_perm _ _).length_eq, filter_pos_length_eq_range]
    rw [hmax_eq, encodeNatListUnary_def]
    simp only [List.length_map, List.length_cons, List.map_cons, List.flatMap_cons, hlen_eq]
    rw [countingSort_flatMap_encodeUnaryToken]
    simp only [count_eq_range_filter, List.append_assoc]
  have hcTail : PTime enc BoolList (fun p : List ℕ × List ℕ ↦
      (List.range p.1.length).flatMap fun i ↦
        encodeUnaryToken
          ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
            p.1.getD i 0)) :=
    hcLen.build_flatMap_bool
      (petok (pmul (pfst.comp hscale)
        ((pnthTok (pfst.comp hcL) (padd psnd (pconst _ unaryUnit 1))).of_eq fun q ↦
          nthUnaryTok_encodeNatListUnary_succ q.1.1 q.2)))
  have hf2_enc : PTime enc BoolList (fun p : List ℕ × List ℕ ↦
      encodeUnaryToken (p.1.length + 3) ++
      encodeUnaryToken
        ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) * 2 +
          1) ++
      encodeUnaryToken
        ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
          (max (p.1.foldl max 0) (p.2.foldl max 0) + 5) - 1) ++
      encodeUnaryToken
        ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
          (max (p.1.foldl max 0) (p.2.foldl max 0) + 5 - 3)) ++
      (List.range p.1.length).flatMap fun i ↦
        encodeUnaryToken
          ((((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) *
            p.1.getD i 0)) :=
    papp (papp (papp (papp (petok (padd hcLen (pconst _ unaryUnit 3)))
      (petok (padd (pmul hscale (pconst _ unaryUnit 2)) (pconst _ unaryUnit 1))))
      (petok (psub (pmul hscale hm) (pconst _ unaryUnit 1))))
      (petok (pmul hscale (psub hm (pconst _ unaryUnit 3))))) hcTail
  have hf2 : PTime enc encodeNatListUnary (fun p ↦ (charDiffLists p.1 p.2).2) := by
    refine reencode_target hf2_enc fun ⟨c, d⟩ ↦ ?_
    dsimp only
    rw [charDiffLists_def]
    dsimp only
    rw [foldl_max_dPos, encodeNatListUnary_def]
    have hlen_eq : ((d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)).length =
        ((List.range d.length).filter (fun i ↦ decide (0 < d.getD i 0))).length := by
      rw [(List.mergeSort_perm _ _).length_eq, filter_pos_length_eq_range]
    simp only [List.length_cons, List.length_map, List.map_cons, List.flatMap_cons, hlen_eq]
    rw [flatMap_encodeUnaryToken_eq_range]
    simp only [List.append_assoc]
  exact hf1.prodMk hf2

end UnaryPolyTime

/-! ### Section 5: Polynomial-Time Computability in Binary -/

section BinaryPolyTime

private lemma natOfBitsPoly : PTime BoolList encodeBinaryNat natOfBits :=
  reencode_target computableInPolyTime_stripTrailingFalse fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma encBinPoly : PTime encodeBinaryNat BoolList encodeBinaryNat :=
  (computableInPolyTime_id BoolList).reencode fun _ ↦ rfl

private lemma paddB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PTime ea encodeBinaryNat f) (hg : PTime ea encodeBinaryNat g) :
    PTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_binary

private lemma psubB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PTime ea encodeBinaryNat f) (hg : PTime ea encodeBinaryNat g) :
    PTime ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_binary

private lemma pmulB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PTime ea encodeBinaryNat f) (hg : PTime ea encodeBinaryNat g) :
    PTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary

private lemma pleB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PTime ea encodeBinaryNat f) (hg : PTime ea encodeBinaryNat g) :
    PTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary

private lemma pltB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PTime ea encodeBinaryNat f) (hg : PTime ea encodeBinaryNat g) :
    PTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binary

private lemma peqB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PTime ea encodeBinaryNat f) (hg : PTime ea encodeBinaryNat g) :
    PTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary

private lemma pmaxB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : PTime ea encodeBinaryNat f) (hg : PTime ea encodeBinaryNat g) :
    PTime ea encodeBinaryNat (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (pleB hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h]; omega

private lemma length_encodeBinaryNat_le_self (k : ℕ) : (encodeBinaryNat k).length ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : encodeBinaryNat k = decide (k % 2 = 1) :: encodeBinaryNat (k / 2) := by
        rw [encodeBinaryNat_def, encodeBinaryNat_def]
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · rw [show 2 * m / 2 = m by omega, show (2 * m) % 2 = 0 by omega,
            Nat.bit0_bits m (by omega)]
          rfl
        · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega,
            Nat.bit1_bits m]
          rfl
      rw [h1, List.length_cons]
      have hdiv := ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide))
      omega

private lemma computableInPolyTime_unary_to_binary :
    PTime unaryUnit encodeBinaryNat id := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hstep : PTime (encodeProdList (encodeProdList unaryUnit unaryUnit) BoolList) BoolList step :=
    (paddB (psnd.comp natOfBitsPoly) (pconst _ encodeBinaryNat 1)).comp encBinPoly
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iterUnary_succ, ih]; dsimp only [step]; rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary (pconst _ BoolList []) hstep
    Polynomial.X fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
      exact (length_encodeBinaryNat_le_self j).trans hj
  exact (hiter.comp natOfBitsPoly).of_eq fun n ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv n n, natOfBits_encodeBinaryNat]

private lemma foldl_max_zero_eq_zero_or_mem (l : List ℕ) (init : ℕ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    rw [List.foldl_cons]
    rcases ih (max init a) with h | h
    · rw [h]
      rcases le_total init a with hle | hle
      · right; simp [max_eq_right hle]
      · left; simp [max_eq_left hle]
    · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma length_encodeBinaryNat_le_encodeBinaryNatList {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    (encodeBinaryNat x).length ≤ (encodeBinaryNatList xs).length := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
      fun bs ↦ by induction bs with | nil => rfl | cons _ _ ihb => simp; omega
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact (ih hmem).trans (by omega)

private lemma pfoldl_max_binary :
    PTime encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.foldl max 0) := by
  let step : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat (max (natOfBits q.2) (q.1.1.getD q.1.2 0))
  have hstep :
      PTime (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) BoolList) BoolList
        step :=
    (pmaxB (psnd.comp natOfBitsPoly) (pfst.comp computableInPolyTime_getD_binaryNatList)).comp
      encBinPoly
  have hinv : ∀ xs k, iterUnary step (fun _ ↦ []) xs k =
      encodeBinaryNat ((xs.take k).foldl max 0) := fun xs k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat, foldl_max_take_succ]
  have hiter := computableInPolyTime_length_binaryNatList.iterate_unary (pconst _ BoolList [])
    hstep Polynomial.X fun xs j _ ↦ by
      rw [hinv xs j, Polynomial.eval_X]
      rcases foldl_max_zero_eq_zero_or_mem (xs.take j) 0 with h0 | hmem
      · rw [h0]; simp
      · exact length_encodeBinaryNat_le_encodeBinaryNatList (List.mem_of_mem_take hmem)
  exact (hiter.comp natOfBitsPoly).of_eq fun xs ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv xs xs.length, List.take_length, natOfBits_encodeBinaryNat]

private def rankPos (d : List ℕ) (i : ℕ) : ℕ :=
  ((List.range d.length).filter fun j ↦
    decide (0 < d.getD j 0) &&
      (decide (d.getD i 0 < d.getD j 0) ||
        (decide (d.getD j 0 = d.getD i 0) && decide (j < i)))).length

private def posIdxs (d : List ℕ) : List ℕ :=
  (List.range d.length).filter fun i ↦ decide (0 < d.getD i 0)

private lemma posIdxs_pairwise (d : List ℕ) : (posIdxs d).Pairwise (· < ·) :=
  (pairwise_range_lt d.length).filter _

private lemma posIdxs_map_eq (d : List ℕ) :
    (posIdxs d).map (fun i ↦ d.getD i 0) = d.filter (fun x ↦ decide (0 < x)) := by
  induction d with
  | nil => simp [posIdxs]
  | cons a as ih =>
    rw [posIdxs, List.length_cons, list_range_succ_eq, List.filter_cons, List.filter_cons]
    have hrest : (((List.range as.length).map (· + 1)).filter
        (fun i ↦ decide (0 < (a :: as).getD i 0))).map (fun i ↦ (a :: as).getD i 0) =
        (posIdxs as).map (fun i ↦ as.getD i 0) := by
      rw [List.filter_map, List.map_map]
      rfl
    by_cases ha : 0 < a
    · simp only [List.getD_cons_zero, ha, decide_true, ↓reduceIte, List.map_cons, hrest, ih]
    · simp only [List.getD_cons_zero, ha, decide_false, Bool.false_eq_true, ↓reduceIte,
        hrest, ih]

private lemma filter_and {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter fun a ↦ p a && q a) = (l.filter p).filter q := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;> cases hqa : q a <;>
      simp only [List.filter_cons, hpa, hqa, Bool.true_and, Bool.false_and, ↓reduceIte,
        Bool.false_eq_true, ih]

private lemma foldl_none_if {α β : Type*} (l : List α) (P : α → Bool) (v : α → β)
    (init : β) (hnone : ∀ a ∈ l, P a = false) :
    l.foldl (fun acc a ↦ if P a then v a else acc) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, hnone x (List.mem_cons_self ..)]
    exact ih init fun a ha ↦ hnone a (List.mem_cons_of_mem _ ha)

private lemma foldl_unique_if {α β : Type*} (l : List α) (P : α → Bool) (v : α → β)
    (init : β) (a₀ : α) (ha₀ : a₀ ∈ l) (hP₀ : P a₀ = true)
    (huniq : ∀ a ∈ l, P a = true → a = a₀) :
    l.foldl (fun acc a ↦ if P a then v a else acc) init = v a₀ := by
  induction l generalizing init with
  | nil => cases ha₀
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hPx : P x = true
    · obtain rfl : x = a₀ := huniq x (List.mem_cons_self ..) hPx
      simp only [hPx, ↓reduceIte]
      by_cases hmem : x ∈ xs
      · exact ih (v x) hmem fun a ha hPa ↦ huniq a (List.mem_cons_of_mem _ ha) hPa
      · have hnone : ∀ a ∈ xs, P a = false := fun a ha ↦ by
          by_contra hpa
          have heq := huniq a (List.mem_cons_of_mem _ ha) (Bool.eq_true_of_not_eq_false hpa)
          exact hmem (heq ▸ ha)
        exact foldl_none_if xs P v (v x) hnone
    · have hne : P x = false := Bool.eq_false_iff.mpr hPx
      have hmem : a₀ ∈ xs := (List.mem_cons.mp ha₀).resolve_left fun h ↦ by subst h; exact hPx hP₀
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih init hmem fun a ha hPa ↦ huniq a (List.mem_cons_of_mem _ ha) hPa

private lemma length_filter_lt_of_mem_not_mem {α : Type*} {l : List α} {p : α → Bool}
    {a : α} (ha : a ∈ l) (hpa : p a = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le p xs)
    · have hlt := ih hxs
      by_cases hpx : p x = true
      · rw [List.filter_cons, hpx]
        simp only [↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ hlt
      · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
        rw [List.filter_cons, hpxf]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_lt hlt

private lemma rankPos_lt_of_mem {d : List ℕ} {i : ℕ} (hi : i < d.length)
    (hpos : 0 < d.getD i 0) :
    rankPos d i < (d.filter (fun x ↦ decide (0 < x))).length := by
  have hi_mem : i ∈ posIdxs d := List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hpos⟩
  have hpi : (decide (d.getD i 0 < d.getD i 0) ||
      (decide (d.getD i 0 = d.getD i 0) && decide (i < i))) = false := by simp
  rw [← posIdxs_map_eq, List.length_map, rankPos, filter_and]
  exact length_filter_lt_of_mem_not_mem hi_mem hpi

private lemma rankPos_equiv (d : List ℕ) :
    let dFilt := d.filter (fun x ↦ decide (0 < x))
    let dPos := dFilt.mergeSort (· ≥ ·)
    ∀ r : ℕ, dPos.getD r 0 = (List.range d.length).foldl (fun acc i ↦
      if decide (0 < d.getD i 0) && decide (rankPos d i = r) then d.getD i 0 else acc) 0 := by
  intro dFilt dPos r
  set N := dFilt.length
  have hN : (posIdxs d).length = N := by
    dsimp only [N, dFilt]; rw [← posIdxs_map_eq d, List.length_map]
  let idxAt : Fin N → ℕ := fun k ↦ (posIdxs d)[k.1]'(by rw [hN]; exact k.isLt)
  have hidx_lt : ∀ k : Fin N, idxAt k < d.length := fun k ↦ by
    have hm := List.getElem_mem (by rw [hN]; exact k.isLt : k.1 < (posIdxs d).length)
    exact List.mem_range.mp (List.mem_filter.mp hm).1
  have hidx_pos : ∀ k : Fin N, 0 < d.getD (idxAt k) 0 := fun k ↦ by
    have hm := List.getElem_mem (by rw [hN]; exact k.isLt : k.1 < (posIdxs d).length)
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  have hidx_val : ∀ k : Fin N, d.getD (idxAt k) 0 = dFilt[k.1] := fun k ↦ by
    have hk_len : k.1 < ((posIdxs d).map (fun i ↦ d.getD i 0)).length := by
      rw [List.length_map, hN]; exact k.isLt
    have h := congrArg (fun l : List ℕ ↦ l.getD k.1 0) (posIdxs_map_eq d)
    rw [List.getD_eq_getElem _ 0 hk_len, List.getElem_map] at h
    rw [List.getD_eq_getElem dFilt 0 k.isLt] at h
    exact h
  have hidx_mono : ∀ k₁ k₂ : Fin N, idxAt k₁ < idxAt k₂ ↔ k₁.1 < k₂.1 := fun k₁ k₂ ↦ by
    have hpw := List.pairwise_iff_getElem.mp (posIdxs_pairwise d)
    constructor
    · intro h
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
      · exact absurd (Fin.ext heq ▸ rfl : idxAt k₁ = idxAt k₂) (Nat.ne_of_lt h)
      · exact Nat.not_lt_of_gt (hpw k₂.1 k₁.1 (by rw [hN]; exact k₂.isLt)
          (by rw [hN]; exact k₁.isLt) hlt) h
    · intro h
      exact hpw k₁.1 k₂.1 (by rw [hN]; exact k₁.isLt) (by rw [hN]; exact k₂.isLt) h
  let ltIdx : Fin N → Fin N → Prop := fun l k ↦
    dFilt[k.1] < dFilt[l.1] ∨ (dFilt[l.1] = dFilt[k.1] ∧ l.1 < k.1)
  have hirr : ∀ k, ¬ ltIdx k k := fun k h ↦ by dsimp only [ltIdx] at h; omega
  have htr : ∀ {a b c}, ltIdx a b → ltIdx b c → ltIdx a c := fun h1 h2 ↦ by
    dsimp only [ltIdx] at h1 h2 ⊢; omega
  have htri : ∀ {a b}, a ≠ b → ltIdx a b ∨ ltIdx b a := fun {a b} hne ↦ by
    have : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h); dsimp only [ltIdx]; omega
  let rCard (k : Fin N) : ℕ := (Finset.univ.filter fun l : Fin N ↦ ltIdx l k).card
  have hrLt : ∀ k : Fin N, rCard k < N := fun k ↦ by
    have hss : (Finset.univ.filter fun l : Fin N ↦ ltIdx l k) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hmem : k ∈ Finset.univ.filter (fun l : Fin N ↦ ltIdx l k) := h.symm ▸ Finset.mem_univ k
        exact hirr k (Finset.mem_filter.mp hmem).2⟩
    simpa [rCard] using Finset.card_lt_card hss
  let rankFin : Fin N → Fin N := fun k ↦ ⟨rCard k, hrLt k⟩
  have hmono : ∀ {l k}, ltIdx l k → (rankFin l).1 < (rankFin k).1 := fun {l k} hlk ↦ by
    have hsub : (Finset.univ.filter fun m : Fin N ↦ ltIdx m l) ⊆
        Finset.univ.filter fun m : Fin N ↦ ltIdx m k := fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr (Finset.mem_filter.mp hm).2 hlk⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk⟩,
        fun hl ↦ hirr l (Finset.mem_filter.mp hl).2⟩)
  have hinj : Function.Injective rankFin := fun a b hab ↦ by
    by_contra hne
    rcases htri hne with h | h
    · exact Nat.ne_of_lt (hmono h) (congrArg Fin.val hab)
    · exact Nat.ne_of_gt (hmono h) (congrArg Fin.val hab)
  let e : Fin N ≃ Fin N := Equiv.ofBijective rankFin
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hrank_eq : ∀ k : Fin N, rankPos d (idxAt k) = (e k).1 := fun k ↦ by
    rw [rankPos, filter_and]
    change ((posIdxs d).filter fun j ↦
        decide (d.getD (idxAt k) 0 < d.getD j 0) ||
          (decide (d.getD j 0 = d.getD (idxAt k) 0) && decide (j < idxAt k))).length = rCard k
    have hmap : posIdxs d = (List.finRange N).map idxAt :=
      List.ext_getElem (by simp [hN]) fun i hi _ ↦ by simp [idxAt]
    rw [hmap, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
    congr 1; ext l
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_univ, hidx_val, hidx_mono, ltIdx]
  let ys : List ℕ := List.ofFn fun q : Fin N ↦ dFilt[(e.symm q).1]
  have hperm : ys.Perm dFilt := by
    rw [List.perm_iff_count]; intro v
    have hcnt : ∀ (f : Fin N → ℕ),
        (List.ofFn f).count v = (Finset.univ.filter fun k : Fin N ↦ f k = v).card := fun f ↦ by
      have hof : List.ofFn f = (List.finRange N).map f :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hof, List.count_eq_length_filter, List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
      congr 1; ext k
      simp [Finset.mem_filter, Finset.mem_univ]
    have hd_ofFn : dFilt = List.ofFn fun k : Fin N ↦ dFilt[k.1] :=
      List.ext_getElem (by simp [N]) fun i _ _ ↦ by simp
    conv_rhs => rw [hd_ofFn]
    rw [hcnt, hcnt]
    exact Finset.card_bij (fun q _ ↦ e.symm q)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun k hk ↦ ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hk).2⟩, e.symm_apply_apply k⟩)
  have hpw : ys.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    simp only [ys, List.length_ofFn] at ha hb
    simp only [ys, List.getElem_ofFn, ge_iff_le]
    by_contra hlt
    have hm := hmono (Or.inl (Nat.lt_of_not_ge hlt))
    change (e (e.symm ⟨b, hb⟩)).1 < (e (e.symm ⟨a, ha⟩)).1 at hm
    rw [e.apply_symm_apply, e.apply_symm_apply] at hm
    exact Nat.not_lt_of_gt hab hm
  have hdPos_eq : dPos = ys :=
    ((List.mergeSort_perm dFilt _).trans hperm.symm).eq_of_pairwise' (mergeSort_ge_pairwise dFilt)
      hpw
  by_cases hr : r < N
  · let k : Fin N := e.symm ⟨r, hr⟩
    let i₀ : ℕ := idxAt k
    have hi₀_mem : i₀ ∈ List.range d.length := List.mem_range.mpr (hidx_lt k)
    have hP₀ : (decide (0 < d.getD i₀ 0) && decide (rankPos d i₀ = r)) = true := by
      dsimp only [i₀]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hidx_pos k, by rw [hrank_eq k]; simp [k]⟩
    have huniq : ∀ i ∈ List.range d.length,
        (decide (0 < d.getD i 0) && decide (rankPos d i = r)) = true → i = i₀ := fun i hi hP ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
      have him : i ∈ posIdxs d := List.mem_filter.mpr ⟨hi, decide_eq_true hP.1⟩
      obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp him
      have hk'_N : k' < N := hN ▸ hk'
      let kf : Fin N := ⟨k', hk'_N⟩
      have heq : e kf = e k := by
        apply Fin.ext
        rw [← hrank_eq kf, ← hrank_eq k]
        exact hP.2.trans (by simp [k, hrank_eq])
      exact congrArg idxAt (e.injective heq)
    rw [foldl_unique_if _ _ _ 0 i₀ hi₀_mem hP₀ huniq, hidx_val k, hdPos_eq]
    have hry : r < ys.length := by simpa [ys] using hr
    rw [List.getD_eq_getElem ys 0 hry]
    simp [ys, k]
  · have hnone : ∀ i ∈ List.range d.length,
        (decide (0 < d.getD i 0) && decide (rankPos d i = r)) = false := fun i hi ↦ by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hpos : 0 < d.getD i 0
      · right
        have hlt := rankPos_lt_of_mem (List.mem_range.mp hi) hpos
        dsimp only [N, dFilt] at hr
        omega
      · left; exact hpos
    rw [foldl_none_if _ _ _ 0 hnone, List.getD_eq_default]
    rw [(List.mergeSort_perm _ _).length_eq]
    omega

private lemma pdPos_getD_binary :
    PTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ ((q.1.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)).getD q.2 0) :=
  by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  let dOf (s : ((List ℕ × ℕ) × ℕ) × ℕ) := s.1.1.1
  let iOf (s : ((List ℕ × ℕ) × ℕ) × ℕ) := s.1.2
  let jOf (s : ((List ℕ × ℕ) × ℕ) × ℕ) := s.2
  have hd_i : PTime encIJ encodeBinaryNat (fun s ↦ (dOf s).getD (iOf s) 0) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_getD_binaryNatList
  have hd_j : PTime encIJ encodeBinaryNat (fun s ↦ (dOf s).getD (jOf s) 0) :=
    (((pfst.comp pfst).comp pfst).prodMk psnd).comp computableInPolyTime_getD_binaryNatList
  have hpred : PTime encIJ encodeBool (fun s ↦
      decide (0 < (dOf s).getD (jOf s) 0) &&
        (decide ((dOf s).getD (iOf s) 0 < (dOf s).getD (jOf s) 0) ||
          (decide ((dOf s).getD (jOf s) 0 = (dOf s).getD (iOf s) 0) &&
            decide (jOf s < iOf s)))) :=
    (pltB (pconst _ encodeBinaryNat 0) hd_j).and
      ((pltB hd_i hd_j).or ((peqB hd_j hd_i).and (plt psnd (pfst.comp psnd))))
  have hrank : PTime encI unaryUnit (fun q : (List ℕ × ℕ) × ℕ ↦ rankPos q.1.1 q.2) :=
    ((pfst.comp pfst).comp computableInPolyTime_length_binaryNatList).count_lt hpred
  let encIS := encodeProdList encI BoolList
  let step : ((List ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    if decide (0 < q.1.1.1.getD q.1.2 0) && decide (rankPos q.1.1.1 q.1.2 = q.1.1.2) then
      encodeBinaryNat (q.1.1.1.getD q.1.2 0)
    else q.2
  have hd_val : PTime encIS encodeBinaryNat (fun q ↦ q.1.1.1.getD q.1.2 0) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_getD_binaryNatList
  have hcond : PTime encIS encodeBool (fun q ↦
      decide (0 < q.1.1.1.getD q.1.2 0) && decide (rankPos q.1.1.1 q.1.2 = q.1.1.2)) :=
    (pltB (pconst _ encodeBinaryNat 0) hd_val).and
      (peq (pfst.comp hrank) ((pfst.comp pfst).comp psnd))
  have hstep : PTime encIS BoolList step :=
    ComputableInPolyTime.ite hcond (hd_val.comp encBinPoly) psnd
  let fn (d : List ℕ) (r k : ℕ) : ℕ :=
    (List.range k).foldl (fun acc i ↦
      if decide (0 < d.getD i 0) && decide (rankPos d i = r) then d.getD i 0 else acc) 0
  have hinv : ∀ q k, iterUnary step (fun _ ↦ []) q k = encodeBinaryNat (fn q.1 q.2 k) :=
    fun ⟨d, r⟩ k ↦ by
      induction k with
      | zero => simp [fn]
      | succ k ih =>
        rw [iterUnary_succ, ih]
        dsimp only [step, fn]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        split_ifs <;> rfl
  have hfn_mem : ∀ d r k, fn d r k = 0 ∨ ∃ i < k, fn d r k = d.getD i 0 := fun d r k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      dsimp only [fn] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs
      · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
      · rcases ih with h0 | ⟨i, hi, heq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, heq⟩
  have hiter := (pfst.comp computableInPolyTime_length_binaryNatList).iterate_unary
    (pconst enc BoolList []) hstep Polynomial.X fun ⟨d, r⟩ j hj ↦ by
      rw [hinv (d, r) j, Polynomial.eval_X, length_encodeProdList]
      rcases hfn_mem d r j with h0 | ⟨i, hi, heq⟩
      · rw [h0]; simp
      · rw [heq]
        have hil : i < d.length := hi.trans_le hj
        rw [List.getD_eq_getElem d 0 hil]
        exact (length_encodeBinaryNat_le_encodeBinaryNatList (List.getElem_mem hil)).trans
          (Nat.le_add_right _ _)
  exact (hiter.comp natOfBitsPoly).of_eq fun ⟨d, r⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv (d, r) d.length, natOfBits_encodeBinaryNat]
    dsimp only [fn]
    exact (rankPos_equiv d r).symm

/-- `charDiffLists` is computable in polynomial time under the LSB-first binary list encoding
`encodeBinaryNatList`. -/
theorem computableInPolyTime_charDiffLists_binary :
    ComputableInPolyTime
      (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (fun p ↦ charDiffLists p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNatList encodeBinaryNatList
  let encK := encodeProdList enc unaryUnit
  have hcLen : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦ p.1.length) :=
    pfst.comp computableInPolyTime_length_binaryNatList
  have hdLen : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦ p.2.length) :=
    psnd.comp computableInPolyTime_length_binaryNatList
  have hlenDPos : PTime enc unaryUnit (fun p : List ℕ × List ℕ ↦
      ((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length) :=
    hdLen.count_lt (pltB (pconst _ encodeBinaryNat 0)
      (((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_getD_binaryNatList))
  have hm : PTime enc encodeBinaryNat (fun p : List ℕ × List ℕ ↦
      max (p.1.foldl max 0) (p.2.foldl max 0) + 5) :=
    paddB (pmaxB (pfst.comp pfoldl_max_binary) (psnd.comp pfoldl_max_binary))
      (pconst _ encodeBinaryNat 5)
  have hscale : PTime enc encodeBinaryNat (fun p : List ℕ × List ℕ ↦
      ((List.range p.2.length).filter (fun i ↦ decide (0 < p.2.getD i 0))).length + 3) :=
    (padd hlenDPos (pconst _ unaryUnit 3)).comp computableInPolyTime_unary_to_binary
  have hmK : PTime encK encodeBinaryNat (fun q : (List ℕ × List ℕ) × ℕ ↦
      max (q.1.1.foldl max 0) (q.1.2.foldl max 0) + 5) := pfst.comp hm
  have hscaleK : PTime encK encodeBinaryNat (fun q : (List ℕ × List ℕ) × ℕ ↦
      ((List.range q.1.2.length).filter (fun i ↦ decide (0 < q.1.2.getD i 0))).length + 3) :=
    pfst.comp hscale
  have hk0 : PTime encK encodeBool (fun q : (List ℕ × List ℕ) × ℕ ↦ decide (q.2 = 0)) :=
    peq psnd (pconst _ unaryUnit 0)
  have hk1 : PTime encK encodeBool (fun q : (List ℕ × List ℕ) × ℕ ↦ decide (q.2 = 1)) :=
    peq psnd (pconst _ unaryUnit 1)
  have hk2 : PTime encK encodeBool (fun q : (List ℕ × List ℕ) × ℕ ↦ decide (q.2 = 2)) :=
    peq psnd (pconst _ unaryUnit 2)
  have hdPosK : PTime encK encodeBinaryNat (fun q : (List ℕ × List ℕ) × ℕ ↦
      ((q.1.2.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)).getD (q.2 - 2) 0) :=
    ((pfst.comp psnd).prodMk (psub psnd (pconst _ unaryUnit 2))).comp pdPos_getD_binary
  have helem1 : PTime encK encodeBinaryNat (fun q : (List ℕ × List ℕ) × ℕ ↦
      (((List.range q.1.2.length).filter (fun i ↦ decide (0 < q.1.2.getD i 0))).length + 3) *
        (if decide (q.2 = 0) then max (q.1.1.foldl max 0) (q.1.2.foldl max 0) + 5 + 4
         else if decide (q.2 = 1) then max (q.1.1.foldl max 0) (q.1.2.foldl max 0) + 5 + 1
         else ((q.1.2.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)).getD (q.2 - 2) 0)) :=
    pmulB hscaleK
      (ComputableInPolyTime.ite hk0 (paddB hmK (pconst _ encodeBinaryNat 4))
        (ComputableInPolyTime.ite hk1 (paddB hmK (pconst _ encodeBinaryNat 1)) hdPosK))
  have hf1 : PTime enc encodeBinaryNatList (fun p ↦ (charDiffLists p.1 p.2).1) := by
    refine ((padd hlenDPos (pconst _ unaryUnit 2)).build_binaryNatList helem1).of_eq fun ⟨c, d⟩ ↦ ?_
    dsimp only
    rw [charDiffLists_def]
    dsimp only
    rw [foldl_max_dPos]
    set dPos := (d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)
    have hlen_eq : dPos.length =
        ((List.range d.length).filter (fun i ↦ decide (0 < d.getD i 0))).length := by
      rw [(List.mergeSort_perm _ _).length_eq, filter_pos_length_eq_range]
    set m := max (c.foldl max 0) (d.foldl max 0) + 5
    set s := dPos.length + 3
    have hs_eq : ((m + 4) :: (m + 1) :: dPos).length + 1 = s := by simp [s]
    rw [hs_eq]
    dsimp only [s]
    simp only [← hlen_eq]
    rw [list_range_succ_eq, List.map_cons, List.map_map]
    simp only [decide_true, ↓reduceIte, Function.comp_def, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, decide_false, Bool.false_eq_true]
    rw [list_range_succ_eq, List.map_cons, List.map_map]
    simp only [↓reduceIte, decide_true, Function.comp_def, List.map_cons]
    refine congrArg (_ :: ·) (congrArg (_ :: ·) ?_)
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have hne1 : decide (i + 1 + 1 = 1) = false := by simp
    rw [hne1]
    simp only [Bool.false_eq_true, ↓reduceIte, show i + 1 + 1 - 2 = i by omega,
      List.getD_eq_getElem dPos 0 hi]
  have hcTailK : PTime encK encodeBinaryNat (fun q : (List ℕ × List ℕ) × ℕ ↦
      q.1.1.getD (q.2 - 3) 0) :=
    ((pfst.comp pfst).prodMk (psub psnd (pconst _ unaryUnit 3))).comp
      computableInPolyTime_getD_binaryNatList
  have helem2 : PTime encK encodeBinaryNat (fun q : (List ℕ × List ℕ) × ℕ ↦
      if decide (q.2 = 0) then
        (((List.range q.1.2.length).filter (fun i ↦ decide (0 < q.1.2.getD i 0))).length + 3) * 2 +
          1
      else if decide (q.2 = 1) then
        (((List.range q.1.2.length).filter (fun i ↦ decide (0 < q.1.2.getD i 0))).length + 3) *
          (max (q.1.1.foldl max 0) (q.1.2.foldl max 0) + 5) - 1
      else if decide (q.2 = 2) then
        (((List.range q.1.2.length).filter (fun i ↦ decide (0 < q.1.2.getD i 0))).length + 3) *
          (max (q.1.1.foldl max 0) (q.1.2.foldl max 0) + 5 - 3)
      else
        (((List.range q.1.2.length).filter (fun i ↦ decide (0 < q.1.2.getD i 0))).length + 3) *
          q.1.1.getD (q.2 - 3) 0) :=
    ComputableInPolyTime.ite hk0
      (paddB (pmulB hscaleK (pconst _ encodeBinaryNat 2)) (pconst _ encodeBinaryNat 1))
      (ComputableInPolyTime.ite hk1 (psubB (pmulB hscaleK hmK) (pconst _ encodeBinaryNat 1))
        (ComputableInPolyTime.ite hk2 (pmulB hscaleK (psubB hmK (pconst _ encodeBinaryNat 3)))
          (pmulB hscaleK hcTailK)))
  have hf2 : PTime enc encodeBinaryNatList (fun p ↦ (charDiffLists p.1 p.2).2) := by
    refine ((padd hcLen (pconst _ unaryUnit 3)).build_binaryNatList helem2).of_eq fun ⟨c, d⟩ ↦ ?_
    dsimp only
    rw [charDiffLists_def]
    dsimp only
    rw [foldl_max_dPos]
    set dPos := (d.filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·)
    have hlen_eq : dPos.length =
        ((List.range d.length).filter (fun i ↦ decide (0 < d.getD i 0))).length := by
      rw [(List.mergeSort_perm _ _).length_eq, filter_pos_length_eq_range]
    set m := max (c.foldl max 0) (d.foldl max 0) + 5
    set s := dPos.length + 3
    have hs_eq : ((m + 4) :: (m + 1) :: dPos).length + 1 = s := by simp [s]
    rw [hs_eq]
    dsimp only [s]
    simp only [← hlen_eq]
    rw [list_range_succ_eq, List.map_cons, List.map_map]
    simp only [decide_true, ↓reduceIte, Function.comp_def, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, decide_false, Bool.false_eq_true]
    rw [list_range_succ_eq, List.map_cons, List.map_map]
    simp only [↓reduceIte, decide_true, Function.comp_def]
    rw [list_range_succ_eq, List.map_cons, List.map_map]
    simp only [↓reduceIte, show (2 : ℕ) = 1 ↔ False by decide, decide_false, Bool.false_eq_true,
      decide_true, Function.comp_def, List.map_cons]
    refine congrArg (_ :: ·) (congrArg (_ :: ·) (congrArg (_ :: ·) ?_))
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have hne1 : decide (i + 1 + 1 + 1 = 1) = false := by simp
    have hne2 : decide (i + 1 + 1 + 1 = 2) = false := by simp
    rw [hne1, hne2]
    simp only [Bool.false_eq_true, ↓reduceIte, show i + 1 + 1 + 1 - 3 = i by omega,
      List.getD_eq_getElem c 0 hi]
  exact hf1.prodMk hf2

end BinaryPolyTime

/-! ### Section 6: Linear-Time Impossibility in Unary and Binary -/

section LinearLowerBounds

private lemma replicate_one_filter_pos (k : ℕ) :
    (List.replicate k 1).filter (fun x ↦ decide (0 < x)) = List.replicate k 1 :=
  List.filter_eq_self.mpr fun x hx ↦ by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    decide

private lemma replicate_one_mergeSort_ge (k : ℕ) :
    (List.replicate k 1).mergeSort (· ≥ ·) = List.replicate k 1 :=
  (List.mergeSort_perm _ _).eq_of_pairwise' (mergeSort_ge_pairwise _)
    (List.pairwise_replicate.mpr (Or.inr le_rfl))

private lemma foldl_max_replicate_one_le (k : ℕ) : (List.replicate k 1).foldl max 0 ≤ 1 := by
  refine (foldl_max_le_iff _ 0 1).mpr ⟨by omega, fun x hx ↦ ?_⟩
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
  exact le_rfl

private lemma foldl_max_replicate_one_succ (k : ℕ) :
    (List.replicate (k + 1) 1).foldl max 0 = 1 := by
  refine le_antisymm (foldl_max_replicate_one_le (k + 1)) ?_
  exact (le_foldl_max (List.replicate (k + 1) 1) 0).2 1
    (List.mem_replicate.mpr ⟨Nat.succ_ne_zero k, rfl⟩)

private lemma charDiffLists_replicate_one_fst (k : ℕ) :
    (charDiffLists (List.replicate (k + 6) 1) (List.replicate k 1)).1 =
      ((10 :: 7 :: List.replicate k 1).map ((k + 3) * ·)) := by
  rw [charDiffLists_def]
  dsimp only
  have hdPos : ((List.replicate k 1).filter (fun x ↦ decide (0 < x))).mergeSort (· ≥ ·) =
      List.replicate k 1 := by
    rw [replicate_one_filter_pos, replicate_one_mergeSort_ge]
  rw [hdPos, foldl_max_replicate_one_succ (k + 5)]
  have hm : max 1 ((List.replicate k 1).foldl max 0) + 5 = 6 := by
    have := foldl_max_replicate_one_le k
    omega
  rw [hm]
  simp only [List.length_cons, List.length_replicate]

private lemma linear_output_length_bound {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} {c d : ℕ}
    (M : Turing.TM2ComputableInTime ea eb f) (hM : ∀ n, M.time n ≤ c * n + d) (a : α) :
    (eb (f a)).length ≤
      (1 + c * M.tm.stepPushBound) * (ea a).length + d * M.tm.stepPushBound := by
  have hout := ((M.outputsFun a).mono (hM (ea a).length)).length_le
  simp only [List.length_map] at hout
  have hexp : (ea a).length + (c * (ea a).length + d) * M.tm.stepPushBound =
      (1 + c * M.tm.stepPushBound) * (ea a).length + d * M.tm.stepPushBound := by
    ring
  omega

/-- `charDiffLists` cannot be computed in deterministic linear time under the unary encoding. -/
theorem not_computableInTime_linear_charDiffLists_unary (c d : ℕ) :
    ¬ ComputableInTime
      (encodeProdList encodeNatListUnary encodeNatListUnary)
      (encodeProdList encodeNatListUnary encodeNatListUnary)
      (fun n ↦ c * n + d)
      (fun p ↦ charDiffLists p.1 p.2) := by
  intro hlin
  rcases computableInTime_iff.mp hlin with ⟨M, hM⟩
  set C := 1 + c * M.tm.stepPushBound
  set D := d * M.tm.stepPushBound
  let k := 6 * C + D + 1
  let p := (List.replicate (k + 6) 1, List.replicate k 1)
  have hbound := linear_output_length_bound M hM p
  have hin : (encodeProdList encodeNatListUnary encodeNatListUnary p).length = 6 * k + 20 := by
    rw [length_encodeProdList, length_encodeNatListUnary, length_encodeNatListUnary]
    simp [p, List.sum_replicate, List.length_replicate]
    omega
  have hout : (k + 3) * (k + 17) ≤
      (encodeProdList encodeNatListUnary encodeNatListUnary (charDiffLists p.1 p.2)).length := by
    rw [length_encodeProdList]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (sum_le_length_encodeNatListUnary (charDiffLists p.1 p.2).1)
    dsimp only [p]
    rw [charDiffLists_replicate_one_fst]
    simp only [List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, smul_eq_mul]
    ring_nf
    exact le_rfl
  have hC1 : 1 ≤ C := by omega
  have hineq : C * (6 * k + 20) + D < (k + 3) * (k + 17) := by
    have hk1 : 6 * C * k + D * k + k = k * k := by dsimp only [k]; ring
    have hDk : D ≤ D * k := Nat.le_mul_of_pos_right D (by omega)
    have hCk : 20 * C ≤ 20 * k := Nat.mul_le_mul_left 20 (by omega)
    nlinarith
  rw [hin] at hbound
  change (encodeProdList encodeNatListUnary encodeNatListUnary (charDiffLists p.1 p.2)).length ≤
    C * (6 * k + 20) + D at hbound
  omega

private lemma length_encodeBinaryNatList_replicate_one (k : ℕ) :
    (encodeBinaryNatList (List.replicate k 1)).length = 4 * k := by
  have h1 : encodeBinaryNat 1 = [true] := by rw [encodeBinaryNat_def, Nat.one_bits]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, encodeBinaryNatList_cons, h1, List.flatMap_cons, List.flatMap_nil]
    simp [ih]
    omega

private lemma length_encodeBinaryNatList_ge_of_forall {l : List ℕ} {L : ℕ}
    (hL : ∀ x ∈ l, L ≤ (encodeBinaryNat x).length) :
    l.length * (2 * L + 2) ≤ (encodeBinaryNatList l).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
      fun bs ↦ by
      induction bs with | nil => rfl | cons _ _ ihb => simp; omega
    have hx := hL x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    have hmul : (xs.length + 1) * (2 * L + 2) = xs.length * (2 * L + 2) + (2 * L + 2) := by ring
    omega

private lemma length_encodeBinaryNat_ge_of_two_pow_lt {n r : ℕ} (h : 2 ^ r < n) :
    r + 1 ≤ (encodeBinaryNat n).length := by
  have hlt : 2 ^ r < 2 ^ (encodeBinaryNat n).length := by
    refine h.trans ?_
    simpa [natOfBits_encodeBinaryNat] using natOfBits_lt_two_pow (encodeBinaryNat n)
  exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)

/-- `charDiffLists` cannot be computed in deterministic linear time under the binary encoding. -/
theorem not_computableInTime_linear_charDiffLists_binary (c d : ℕ) :
    ¬ ComputableInTime
      (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (fun n ↦ c * n + d)
      (fun p ↦ charDiffLists p.1 p.2) := by
  intro hlin
  rcases computableInTime_iff.mp hlin with ⟨M, hM⟩
  set C := 1 + c * M.tm.stepPushBound
  set D := d * M.tm.stepPushBound
  let r := 16 * C + D
  let k := 2 ^ (r + 1)
  let p := (List.replicate (k + 6) 1, List.replicate k 1)
  have hbound := linear_output_length_bound M hM p
  have hin : (encodeProdList encodeBinaryNatList encodeBinaryNatList p).length = 8 * k + 24 := by
    rw [length_encodeProdList, length_encodeBinaryNatList_replicate_one,
      length_encodeBinaryNatList_replicate_one]
    omega
  have hlen_elem : ∀ x ∈ (charDiffLists p.1 p.2).1, r + 2 ≤ (encodeBinaryNat x).length := by
    intro x hx
    dsimp only [p] at hx
    rw [charDiffLists_replicate_one_fst] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy1 : 1 ≤ y := by
      rcases List.mem_cons.mp hy with rfl | hy2
      · omega
      · rcases List.mem_cons.mp hy2 with rfl | hy3
        · omega
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy3
          exact le_rfl
    have hpow : 2 ^ (r + 1) < (k + 3) * y := by
      have hk1 : 2 ^ (r + 1) < k + 3 := by dsimp only [k]; omega
      exact hk1.trans_le (Nat.le_mul_of_pos_right _ hy1)
    exact length_encodeBinaryNat_ge_of_two_pow_lt hpow
  have hout : k * (2 * r + 6) ≤
      (encodeProdList encodeBinaryNatList encodeBinaryNatList (charDiffLists p.1 p.2)).length := by
    rw [length_encodeProdList]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (length_encodeBinaryNatList_ge_of_forall hlen_elem)
    have hlen1 : k ≤ (charDiffLists p.1 p.2).1.length := by
      dsimp only [p]
      rw [charDiffLists_replicate_one_fst]
      simp; omega
    exact Nat.mul_le_mul hlen1 (by omega)
  have hk_pos : 1 ≤ k := Nat.one_le_two_pow
  have hineq : C * (8 * k + 24) + D < k * (2 * r + 6) := by
    have hr_eq : 2 * r + 6 = 8 * C + (24 * C + D) + (D + 6) := by dsimp only [r]; ring
    have h24 : (24 * C + D) ≤ (24 * C + D) * k := Nat.le_mul_of_pos_right _ hk_pos
    nlinarith
  rw [hin] at hbound
  change (encodeProdList encodeBinaryNatList encodeBinaryNatList (charDiffLists p.1 p.2)).length ≤
    C * (8 * k + 24) + D at hbound
  omega

end LinearLowerBounds

end Papers.arxiv_2207_05423
