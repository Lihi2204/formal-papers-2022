module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Summation Problem Revisited
   -- More Robust Computation", arXiv:2211.04402, https://arxiv.org/abs/2211.04402. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2211_04402.CompensatedSum

import Mathlib.Tactic

/-!
# Exact Sign of Sum Algorithm (ESSA)

Formalizes Section 4 (Eq. (12): positive/negative split) and Section 4.1 (Algorithm 2:
Exact Sign of Sum Algorithm — ESSA, Ratschek–Rokne 1999 / Gavrilova–Gavrilov–Rokne 1996,
`paper.md:266-320`) of Vaclav Skala, *Summation Problem Revisited -- More Robust Computation*
(`arXiv:2211.04402`).

## Main definitions

- `Papers.«arxiv-2211.04402».posPart`, `negPart`: Sign-splitting decomposition (Eq. (12)).
- `Papers.«arxiv-2211.04402».insertDesc`, `insertDescPos`, `sortDesc`: Descending insertion
  operations maintaining sorted positive lists.
- `Papers.«arxiv-2211.04402».essaStep`, `essaCore`: Single step and full recursive execution
  of ESSA (Algorithm 2, `paper.md:280-318`, with the variable-name repair `v` for `u` in
  Case `E₁ < F₁` at `paper.md:311`).

## Main results

- `sum_eq_posPart_sub_negPart`: Exact sign-split identity
  `xs.sum = (posPart xs).sum - (negPart xs).sum` (Eq. (12)).
- `essaStep_preserves_diff`, `essaStep_length_le`, `essaStep_sum_lt`: Every non-terminal ESSA
  step preserves `∑ A - ∑ B`, never increases `|A| + |B|`, and strictly decreases `∑ A + ∑ B`.
- `essaStep_isBinaryFloat`: Zero-rounding-error exactness in precision-`p` binary floating point
  whenever `|A|, |B| ≤ 2^(p - 1)`.
- `essaCore_correct`: Total correctness of `essaCore` (`essaCore A B = compare A.sum B.sum`) on
  all descending positive lists.
- `exists_common_dyadic_grid` and `essa_exact_sign_real`: Lift to arbitrary finite lists of
  precision-`p` binary floating-point numbers.
-/

public section

namespace Papers.arxiv_2211_04402

/-! ### Section 4 Eq. (12): Positive / Negative Split -/

/-- Extract the strictly positive entries of a real list (array `A` in Eq. (12),
`paper.md:268-273`). -/
noncomputable def posPart : List ℝ → List ℝ
  | [] => []
  | x :: xs => by classical exact if 0 < x then x :: posPart xs else posPart xs

/-- Extract the negated strictly negative entries of a real list (array `B` in Eq. (12),
`paper.md:268-273`). -/
noncomputable def negPart : List ℝ → List ℝ
  | [] => []
  | x :: xs => by classical exact if x < 0 then (-x) :: negPart xs else negPart xs

/-- Exact sign-split identity from Section 4 Eq. (12) (`paper.md:271`):
`xs.sum = (posPart xs).sum - (negPart xs).sum`. -/
theorem sum_eq_posPart_sub_negPart (xs : List ℝ) :
    xs.sum = (posPart xs).sum - (negPart xs).sum := by
  classical
  induction xs with
  | nil => simp [posPart, negPart]
  | cons x rest ih =>
    simp only [posPart, negPart, List.sum_cons]
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have hnotpos : ¬ (0 < x) := not_lt.mpr hneg.le
      simp only [hneg, hnotpos, ↓reduceIte, List.sum_cons]
      linarith
    · simp only [lt_irrefl, ↓reduceIte]
      linarith
    · have hnotneg : ¬ (x < 0) := not_lt.mpr hpos.le
      simp only [hpos, hnotneg, ↓reduceIte, List.sum_cons]
      linarith

/-- Every entry of `posPart xs` is strictly positive. -/
theorem posPart_pos {xs : List ℝ} {a : ℝ} (ha : a ∈ posPart xs) : 0 < a := by
  classical
  induction xs with
  | nil => simp [posPart] at ha
  | cons x rest ih =>
    simp only [posPart] at ha
    split_ifs at ha with hx
    · rcases List.mem_cons.mp ha with rfl | hmem
      · exact hx
      · exact ih hmem
    · exact ih ha

/-- Every entry of `negPart xs` is strictly positive. -/
theorem negPart_pos {xs : List ℝ} {b : ℝ} (hb : b ∈ negPart xs) : 0 < b := by
  classical
  induction xs with
  | nil => simp [negPart] at hb
  | cons x rest ih =>
    simp only [negPart] at hb
    split_ifs at hb with hx
    · rcases List.mem_cons.mp hb with rfl | hmem
      · linarith
      · exact ih hmem
    · exact ih hb

/-- Total length of the positive and negative parts never exceeds `xs.length`. -/
theorem splitPosNeg_length_le (xs : List ℝ) :
    (posPart xs).length + (negPart xs).length ≤ xs.length := by
  classical
  induction xs with
  | nil => simp [posPart, negPart]
  | cons x rest ih =>
    simp only [posPart, negPart, List.length_cons]
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have hnotpos : ¬ (0 < x) := not_lt.mpr hneg.le
      simp only [hneg, hnotpos, ↓reduceIte, List.length_cons]
      omega
    · simp only [lt_irrefl, ↓reduceIte]
      omega
    · have hnotneg : ¬ (x < 0) := not_lt.mpr hpos.le
      simp only [hpos, hnotneg, ↓reduceIte, List.length_cons]
      omega

/-! ### Descending Sorted Positive Lists -/

/-- Insert `x : ℕ` into a descending list while preserving descending order. -/
def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

/-- Insert `x : ℕ` into a descending list only when `x ≠ 0` (Step 4 of Algorithm 2,
`paper.md:315-316`). -/
def insertDescPos (x : ℕ) (xs : List ℕ) : List ℕ :=
  if x = 0 then xs else insertDesc x xs

/-- Sort a `List ℕ` in descending order by insertion sort. -/
def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- `insertDesc` adds `x` to the list sum. -/
@[simp] theorem insertDesc_sum (x : ℕ) (xs : List ℕ) :
    (insertDesc x xs).sum = x + xs.sum := by
  induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    split_ifs
    · simp only [List.sum_cons]
    · simp only [List.sum_cons, ih]; omega

/-- `insertDescPos` adds `x` to the list sum (including when `x = 0`). -/
@[simp] theorem insertDescPos_sum (x : ℕ) (xs : List ℕ) :
    (insertDescPos x xs).sum = x + xs.sum := by
  unfold insertDescPos
  split_ifs with hx
  · subst hx; simp
  · exact insertDesc_sum x xs

/-- `insertDesc` increases list length by `1`. -/
@[simp] theorem insertDesc_length (x : ℕ) (xs : List ℕ) :
    (insertDesc x xs).length = xs.length + 1 := by
  induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    split_ifs
    · simp only [List.length_cons]
    · simp only [List.length_cons, ih]

/-- `insertDescPos` increases list length by at most `1`. -/
theorem insertDescPos_length_le (x : ℕ) (xs : List ℕ) :
    (insertDescPos x xs).length ≤ xs.length + 1 := by
  unfold insertDescPos
  split_ifs
  · omega
  · rw [insertDesc_length]

/-- Membership characterization for `insertDesc`. -/
theorem mem_insertDesc {x y : ℕ} {xs : List ℕ} :
    y ∈ insertDesc x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons z zs ih =>
    unfold insertDesc
    split_ifs
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

/-- `insertDesc` preserves descending sortedness (`List.Pairwise (· ≥ ·)`). -/
theorem insertDesc_pairwise {x : ℕ} {xs : List ℕ} (hxs : xs.Pairwise (· ≥ ·)) :
    (insertDesc x xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    rcases List.pairwise_cons.mp hxs with ⟨hy, hys⟩
    split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hle
      · exact le_trans (hy z hmem) hle
    · refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases mem_insertDesc.mp hz with rfl | hmem
      · omega
      · exact hy z hmem

/-- `insertDescPos` preserves descending sortedness. -/
theorem insertDescPos_pairwise {x : ℕ} {xs : List ℕ} (hxs : xs.Pairwise (· ≥ ·)) :
    (insertDescPos x xs).Pairwise (· ≥ ·) := by
  unfold insertDescPos
  split_ifs
  · exact hxs
  · exact insertDesc_pairwise hxs

/-- `insertDescPos` preserves strict positivity of all list elements. -/
theorem insertDescPos_pos {x : ℕ} {xs : List ℕ} (hxs : ∀ y ∈ xs, 0 < y) :
    ∀ y ∈ insertDescPos x xs, 0 < y := by
  unfold insertDescPos
  split_ifs with hx
  · exact hxs
  · intro y hy
    rcases mem_insertDesc.mp hy with rfl | hmem
    · omega
    · exact hxs y hmem

/-- `sortDesc` preserves the list sum. -/
@[simp] theorem sortDesc_sum (xs : List ℕ) : (sortDesc xs).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sortDesc, ih]

/-- `sortDesc` preserves list length. -/
@[simp] theorem sortDesc_length (xs : List ℕ) : (sortDesc xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sortDesc, ih]

/-- Membership characterization for `sortDesc`. -/
theorem mem_sortDesc {y : ℕ} {xs : List ℕ} : y ∈ sortDesc xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortDesc]
  | cons x rest ih => simp [sortDesc, mem_insertDesc, ih]

/-- `sortDesc` produces a descending sorted list. -/
theorem sortDesc_pairwise (xs : List ℕ) : (sortDesc xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [sortDesc]
  | cons x rest ih => exact insertDesc_pairwise ih

/-! ### Section 4.1: Exact Sign of Sum Algorithm (Algorithm 2) -/

/-- One iteration of Algorithm 2 (ESSA, `paper.md:280-318`) on descending positive lists
`A, B : List ℕ` (representing positive dyadic floats on a common grid `2^eMin`).
Returns `Sum.inl ord` if a Step 1 basis condition terminates the algorithm, or
`Sum.inr (A', B')` for the updated lists produced by Steps 3–4 (with the variable-name repair
`v` for `u` in Case `E₁ < F₁` at `paper.md:311`). -/
def essaStep (A B : List ℕ) : Ordering ⊕ (List ℕ × List ℕ) :=
  match A, B with
  | [], [] => Sum.inl Ordering.eq
  | _ :: _, [] => Sum.inl Ordering.gt
  | [], _ :: _ => Sum.inl Ordering.lt
  | a₁ :: as, b₁ :: bs =>
    if a₁ = 0 then
      Sum.inr (as, b₁ :: bs)
    else if b₁ = 0 then
      Sum.inr (a₁ :: as, bs)
    else
      let k := as.length + 1
      let l := bs.length + 1
      let E₁ := Nat.log 2 a₁
      let F₁ := Nat.log 2 b₁
      if l * 2 ^ (F₁ + 1) ≤ a₁ then
        Sum.inl Ordering.gt
      else if k * 2 ^ (E₁ + 1) ≤ b₁ then
        Sum.inl Ordering.lt
      else if E₁ = F₁ then
        if b₁ ≤ a₁ then
          Sum.inr (insertDescPos (a₁ - b₁) as, bs)
        else
          Sum.inr (as, insertDescPos (b₁ - a₁) bs)
      else if F₁ < E₁ then
        let u := 2 ^ (F₁ + 1)
        let a' := a₁ - u
        let a'' := u - b₁
        Sum.inr (insertDescPos a'' (insertDescPos a' as), bs)
      else
        let v := 2 ^ (E₁ + 1)
        let b' := b₁ - v
        let b'' := v - a₁
        Sum.inr (as, insertDescPos b'' (insertDescPos b' bs))

private lemma essaStep_measure_lt {A B A' B' : List ℕ}
    (hstep : essaStep A B = Sum.inr (A', B')) :
    Prod.Lex (· < ·) (· < ·) (A'.sum + B'.sum, A'.length + B'.length)
      (A.sum + B.sum, A.length + B.length) := by
  cases A with
  | nil =>
    cases B <;> simp [essaStep] at hstep
  | cons a₁ as =>
    cases B with
    | nil => simp [essaStep] at hstep
    | cons b₁ bs =>
      unfold essaStep at hstep
      dsimp only at hstep
      split_ifs at hstep with ha0 hb0 h14 h15 heq hle hgt
      · rcases Sum.inr.inj hstep with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        subst ha0
        rw [show (0 :: as).sum + (b₁ :: bs).sum = as.sum + (b₁ :: bs).sum by simp]
        exact Prod.Lex.right _ (by simp)
      · rcases Sum.inr.inj hstep with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        subst hb0
        rw [show (a₁ :: as).sum + (0 :: bs).sum = (a₁ :: as).sum + bs.sum by simp]
        exact Prod.Lex.right _ (by simp)
      · rcases Sum.inr.inj hstep with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine Prod.Lex.left _ _ ?_
        simp only [insertDescPos_sum, List.sum_cons]
        omega
      · rcases Sum.inr.inj hstep with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine Prod.Lex.left _ _ ?_
        simp only [insertDescPos_sum, List.sum_cons]
        omega
      · rcases Sum.inr.inj hstep with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine Prod.Lex.left _ _ ?_
        have hu_le : 2 ^ (Nat.log 2 b₁ + 1) ≤ a₁ := by
          have hpow : 2 ^ (Nat.log 2 b₁ + 1) ≤ 2 ^ Nat.log 2 a₁ :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          exact le_trans hpow (Nat.pow_log_le_self 2 ha0)
        have hb_lt : b₁ < 2 ^ (Nat.log 2 b₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) b₁
        simp only [insertDescPos_sum, List.sum_cons]
        omega
      · rcases Sum.inr.inj hstep with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        refine Prod.Lex.left _ _ ?_
        have hlt : Nat.log 2 a₁ < Nat.log 2 b₁ := by omega
        have hv_le : 2 ^ (Nat.log 2 a₁ + 1) ≤ b₁ := by
          have hpow : 2 ^ (Nat.log 2 a₁ + 1) ≤ 2 ^ Nat.log 2 b₁ :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          exact le_trans hpow (Nat.pow_log_le_self 2 hb0)
        have ha_lt : a₁ < 2 ^ (Nat.log 2 a₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) a₁
        simp only [insertDescPos_sum, List.sum_cons]
        omega

private def wrapSum {α β : Type} : (x : α ⊕ β) → α ⊕ { b : β // x = Sum.inr b }
  | Sum.inl a => Sum.inl a
  | Sum.inr b => Sum.inr ⟨b, rfl⟩

/-- Full recursive execution of ESSA (Algorithm 2, `paper.md:275-320`), terminating
unconditionally by well-founded recursion on `(A.sum + B.sum, A.length + B.length)`. -/
def essaCore (A B : List ℕ) : Ordering :=
  match wrapSum (essaStep A B) with
  | Sum.inl ord => ord
  | Sum.inr p => essaCore p.val.1 p.val.2
termination_by (A.sum + B.sum, A.length + B.length)
decreasing_by
  exact essaStep_measure_lt p.property

private lemma wrapSum_inl {α β : Type} {x : α ⊕ β} {a : α} (h : x = Sum.inl a) :
    wrapSum x = Sum.inl a := by
  subst h; rfl

private lemma wrapSum_inr {α β : Type} {x : α ⊕ β} {b : β} (h : x = Sum.inr b) :
    wrapSum x = Sum.inr ⟨b, h⟩ := by
  subst h; rfl

private lemma essaCore_of_inl {A B : List ℕ} {ord : Ordering}
    (h : essaStep A B = Sum.inl ord) : essaCore A B = ord := by
  rw [essaCore, wrapSum_inl h]

private lemma essaCore_of_inr {A B A' B' : List ℕ}
    (h : essaStep A B = Sum.inr (A', B')) : essaCore A B = essaCore A' B' := by
  rw [essaCore, wrapSum_inr h]

/-- Soundness of ESSA basis condition 1.4 (`paper.md:285`): if `B = b₁ :: bs` is sorted
descending with `0 < b₁` and `a₁ ≥ (bs.length + 1) * 2^(F₁ + 1)`, then `B.sum < a₁`. -/
theorem essa_basis_14 {a₁ b₁ : ℕ} {bs : List ℕ}
    (hB : (b₁ :: bs).Pairwise (· ≥ ·))
    (h14 : (bs.length + 1) * 2 ^ (Nat.log 2 b₁ + 1) ≤ a₁) :
    (b₁ :: bs).sum < a₁ := by
  have hb_lt : b₁ < 2 ^ (Nat.log 2 b₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) b₁
  have hle_all : ∀ x ∈ bs, x ≤ b₁ := (List.pairwise_cons.mp hB).1
  have hbs_le : bs.sum ≤ bs.length * b₁ := by
    clear hB h14 hb_lt
    induction bs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.sum_cons, List.length_cons]
      have hy : y ≤ b₁ := hle_all y (List.mem_cons_self ..)
      have hys : ys.sum ≤ ys.length * b₁ := ih fun z hz ↦ hle_all z (List.mem_cons_of_mem y hz)
      nlinarith
  have hsum_le : (b₁ :: bs).sum ≤ (bs.length + 1) * b₁ := by
    simp only [List.sum_cons]
    nlinarith
  have hstrict : (bs.length + 1) * b₁ < (bs.length + 1) * 2 ^ (Nat.log 2 b₁ + 1) :=
    Nat.mul_lt_mul_of_pos_left hb_lt (Nat.succ_pos _)
  omega

/-- Every non-terminal ESSA step on positive lists preserves the exact signed difference
`∑ A - ∑ B`, never increases total list length `|A| + |B|`, strictly decreases `∑ A + ∑ B`,
and preserves descending sortedness and positivity. -/
theorem essaStep_invariants {A B A' B' : List ℕ}
    (hA_sort : A.Pairwise (· ≥ ·)) (hB_sort : B.Pairwise (· ≥ ·))
    (hA_pos : ∀ a ∈ A, 0 < a) (hB_pos : ∀ b ∈ B, 0 < b)
    (hstep : essaStep A B = Sum.inr (A', B')) :
    ((A'.sum : ℤ) - (B'.sum : ℤ) = (A.sum : ℤ) - (B.sum : ℤ)) ∧
    (A'.length + B'.length ≤ A.length + B.length) ∧
    (A'.sum + B'.sum < A.sum + B.sum) ∧
    A'.Pairwise (· ≥ ·) ∧ B'.Pairwise (· ≥ ·) ∧
    (∀ a ∈ A', 0 < a) ∧ (∀ b ∈ B', 0 < b) := by
  cases A with
  | nil => cases B <;> simp [essaStep] at hstep
  | cons a₁ as =>
    cases B with
    | nil => simp [essaStep] at hstep
    | cons b₁ bs =>
      have ha₁_pos : 0 < a₁ := hA_pos a₁ (List.mem_cons_self ..)
      have hb₁_pos : 0 < b₁ := hB_pos b₁ (List.mem_cons_self ..)
      have ha0 : a₁ ≠ 0 := Nat.ne_of_gt ha₁_pos
      have hb0 : b₁ ≠ 0 := Nat.ne_of_gt hb₁_pos
      have has_sort : as.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hA_sort).2
      have hbs_sort : bs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hB_sort).2
      have has_pos : ∀ a ∈ as, 0 < a := fun a ha ↦ hA_pos a (List.mem_cons_of_mem _ ha)
      have hbs_pos : ∀ b ∈ bs, 0 < b := fun b hb ↦ hB_pos b (List.mem_cons_of_mem _ hb)
      unfold essaStep at hstep
      simp only [ha0, hb0, ↓reduceIte] at hstep
      split_ifs at hstep with h14 h15 heq hle hgt
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_, insertDescPos_pairwise has_sort, hbs_sort,
          insertDescPos_pos has_pos, hbs_pos⟩
        · simp only [insertDescPos_sum, List.sum_cons]
          omega
        · have h1 := insertDescPos_length_le (a₁ - b₁) as
          simp only [List.length_cons]; omega
        · simp only [insertDescPos_sum, List.sum_cons]; omega
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_, has_sort, insertDescPos_pairwise hbs_sort,
          has_pos, insertDescPos_pos hbs_pos⟩
        · simp only [insertDescPos_sum, List.sum_cons]
          omega
        · have h1 := insertDescPos_length_le (b₁ - a₁) bs
          simp only [List.length_cons]; omega
        · simp only [insertDescPos_sum, List.sum_cons]; omega
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        have hu_le : 2 ^ (Nat.log 2 b₁ + 1) ≤ a₁ :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 ha0)
        have hb_lt : b₁ < 2 ^ (Nat.log 2 b₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) b₁
        refine ⟨?_, ?_, ?_,
          insertDescPos_pairwise (insertDescPos_pairwise has_sort), hbs_sort,
          insertDescPos_pos (insertDescPos_pos has_pos), hbs_pos⟩
        · simp only [insertDescPos_sum, List.sum_cons]
          omega
        · have h1 := insertDescPos_length_le (a₁ - 2 ^ (Nat.log 2 b₁ + 1)) as
          have h2 := insertDescPos_length_le (2 ^ (Nat.log 2 b₁ + 1) - b₁)
            (insertDescPos (a₁ - 2 ^ (Nat.log 2 b₁ + 1)) as)
          simp only [List.length_cons]; omega
        · simp only [insertDescPos_sum, List.sum_cons]; omega
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        have hlt : Nat.log 2 a₁ < Nat.log 2 b₁ := by omega
        have hv_le : 2 ^ (Nat.log 2 a₁ + 1) ≤ b₁ :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 hb0)
        have ha_lt : a₁ < 2 ^ (Nat.log 2 a₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) a₁
        refine ⟨?_, ?_, ?_,
          has_sort, insertDescPos_pairwise (insertDescPos_pairwise hbs_sort),
          has_pos, insertDescPos_pos (insertDescPos_pos hbs_pos)⟩
        · simp only [insertDescPos_sum, List.sum_cons]
          omega
        · have h1 := insertDescPos_length_le (b₁ - 2 ^ (Nat.log 2 a₁ + 1)) bs
          have h2 := insertDescPos_length_le (2 ^ (Nat.log 2 a₁ + 1) - a₁)
            (insertDescPos (b₁ - 2 ^ (Nat.log 2 a₁ + 1)) bs)
          simp only [List.length_cons]; omega
        · simp only [insertDescPos_sum, List.sum_cons]; omega

/-- **Zero-Rounding-Error Exactness of ESSA in Precision-`p` Binary Floating Point**:
if every scaled element `(a : ℝ) * 2^eMin` in `A` and `B` is a precision-`p` binary float
(`p ≥ 1`) and `A.length ≤ 2^(p - 1)`, `B.length ≤ 2^(p - 1)`, then every element produced by
a non-terminal ESSA step is also an exact precision-`p` binary float. -/
theorem essaStep_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (eMin : ℤ) {A B A' B' : List ℕ}
    (hA_pos : ∀ a ∈ A, 0 < a) (hB_pos : ∀ b ∈ B, 0 < b)
    (hA_fl : ∀ a ∈ A, IsBinaryFloat p ((a : ℝ) * (2 : ℝ) ^ eMin))
    (hB_fl : ∀ b ∈ B, IsBinaryFloat p ((b : ℝ) * (2 : ℝ) ^ eMin))
    (hA_len : A.length ≤ 2 ^ (p - 1)) (hB_len : B.length ≤ 2 ^ (p - 1))
    (hstep : essaStep A B = Sum.inr (A', B')) :
    (∀ a ∈ A', IsBinaryFloat p ((a : ℝ) * (2 : ℝ) ^ eMin)) ∧
    (∀ b ∈ B', IsBinaryFloat p ((b : ℝ) * (2 : ℝ) ^ eMin)) := by
  have hsub_exact : ∀ (x y : ℕ), 0 < x → 0 < y →
      IsBinaryFloat p ((x : ℝ) * (2 : ℝ) ^ eMin) →
      IsBinaryFloat p ((y : ℝ) * (2 : ℝ) ^ eMin) →
      Nat.log 2 y < Nat.log 2 x →
      x < 2 ^ (p - 1) * 2 ^ (Nat.log 2 y + 1) →
      IsBinaryFloat p (((x - 2 ^ (Nat.log 2 y + 1) : ℕ) : ℝ) * (2 : ℝ) ^ eMin) ∧
      IsBinaryFloat p (((2 ^ (Nat.log 2 y + 1) - y : ℕ) : ℝ) * (2 : ℝ) ^ eMin) := by
    intro x y hx_pos hy_pos hx_fl hy_fl hlog_lt hx_lt
    set Ex := Nat.log 2 x
    set Fy := Nat.log 2 y
    have hpow_le_x : 2 ^ Ex ≤ x := Nat.pow_log_le_self 2 (Nat.ne_of_gt hx_pos)
    have hx_lt_pow : x < 2 ^ (Ex + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have hpow_le_y : 2 ^ Fy ≤ y := Nat.pow_log_le_self 2 (Nat.ne_of_gt hy_pos)
    have hy_lt_pow : y < 2 ^ (Fy + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
    have hu_le_x : 2 ^ (Fy + 1) ≤ x :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpow_le_x
    have hpow_lt : 2 ^ Ex < 2 ^ (Fy + p) := by
      have hmul : 2 ^ (p - 1) * 2 ^ (Fy + 1) = 2 ^ (Fy + p) := by
        rw [← pow_add]; congr 1; omega
      omega
    have hEx_lt : Ex < Fy + p := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    constructor
    · -- `x - 2^(Fy + 1)` is exact on grid `2^(Ex + eMin + 1 - p)`
      have hx_ge : (2 : ℝ) ^ ((Ex : ℤ) + eMin) ≤ |(x : ℝ) * (2 : ℝ) ^ eMin| := by
        rw [abs_of_pos (by positivity), zpow_add₀ h2ne, zpow_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_le_x) (by positivity)
      obtain ⟨kx, hkx⟩ := hx_fl.exists_int_mul_zpow_of_le_abs (Or.inr hx_ge)
      set grid : ℤ := (Ex : ℤ) + eMin + 1 - (p : ℤ)
      have hdiff_nonneg : 0 ≤ ((Fy + 1 : ℕ) : ℤ) + eMin - grid := by omega
      let d : ℕ := (((Fy + 1 : ℕ) : ℤ) + eMin - grid).toNat
      have hd : (d : ℤ) = ((Fy + 1 : ℕ) : ℤ) + eMin - grid := Int.toNat_of_nonneg hdiff_nonneg
      have hu_eq : ((2 ^ (Fy + 1) : ℕ) : ℝ) * (2 : ℝ) ^ eMin =
          (((2 : ℤ) ^ d : ℤ) : ℝ) * (2 : ℝ) ^ grid := by
        have hexp : ((Fy + 1 : ℕ) : ℤ) + eMin = (d : ℤ) + grid := by omega
        calc ((2 ^ (Fy + 1) : ℕ) : ℝ) * (2 : ℝ) ^ eMin
            = (2 : ℝ) ^ (((Fy + 1 : ℕ) : ℤ) + eMin) := by
                rw [zpow_add₀ h2ne, zpow_natCast]; push_cast; rfl
          _ = (2 : ℝ) ^ ((d : ℤ) + grid) := by rw [hexp]
          _ = (((2 : ℤ) ^ d : ℤ) : ℝ) * (2 : ℝ) ^ grid := by
                rw [zpow_add₀ h2ne, zpow_natCast]; push_cast; rfl
      have hval_eq : (((x - 2 ^ (Fy + 1) : ℕ) : ℝ) * (2 : ℝ) ^ eMin) =
          ((kx - (2 : ℤ) ^ d : ℤ) : ℝ) * (2 : ℝ) ^ grid := by
        rw [Nat.cast_sub hu_le_x, sub_mul, hkx, hu_eq]
        push_cast
        ring
      have hbound : |(((x - 2 ^ (Fy + 1) : ℕ) : ℝ) * (2 : ℝ) ^ eMin)| <
          (2 : ℝ) ^ (grid + (p : ℤ)) := by
        have hgs : grid + (p : ℤ) = ((Ex + 1 : ℕ) : ℤ) + eMin := by omega
        rw [hgs, abs_of_nonneg (by positivity), zpow_add₀ h2ne, zpow_natCast]
        have hlt_sub : ((x - 2 ^ (Fy + 1) : ℕ) : ℝ) < (2 : ℝ) ^ (Ex + 1) := by
          have : x - 2 ^ (Fy + 1) < 2 ^ (Ex + 1) := by omega
          exact_mod_cast this
        exact mul_lt_mul_of_pos_right hlt_sub (by positivity)
      exact isBinaryFloat_of_int_mul_zpow hval_eq hbound
    · -- `2^(Fy + 1) - y` is exact on grid `2^(Fy + eMin + 1 - p)`
      have hy_ge : (2 : ℝ) ^ ((Fy : ℤ) + eMin) ≤ |(y : ℝ) * (2 : ℝ) ^ eMin| := by
        rw [abs_of_pos (by positivity), zpow_add₀ h2ne, zpow_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_le_y) (by positivity)
      obtain ⟨ky, hky⟩ := hy_fl.exists_int_mul_zpow_of_le_abs (Or.inr hy_ge)
      set grid : ℤ := (Fy : ℤ) + eMin + 1 - (p : ℤ)
      have hu_eq : ((2 ^ (Fy + 1) : ℕ) : ℝ) * (2 : ℝ) ^ eMin =
          (((2 : ℤ) ^ p : ℤ) : ℝ) * (2 : ℝ) ^ grid := by
        have hexp : ((Fy + 1 : ℕ) : ℤ) + eMin = (p : ℤ) + grid := by omega
        calc ((2 ^ (Fy + 1) : ℕ) : ℝ) * (2 : ℝ) ^ eMin
            = (2 : ℝ) ^ (((Fy + 1 : ℕ) : ℤ) + eMin) := by
                rw [zpow_add₀ h2ne, zpow_natCast]; push_cast; rfl
          _ = (2 : ℝ) ^ ((p : ℤ) + grid) := by rw [hexp]
          _ = (((2 : ℤ) ^ p : ℤ) : ℝ) * (2 : ℝ) ^ grid := by
                rw [zpow_add₀ h2ne, zpow_natCast]; push_cast; rfl
      have hval_eq : (((2 ^ (Fy + 1) - y : ℕ) : ℝ) * (2 : ℝ) ^ eMin) =
          (((2 : ℤ) ^ p - ky : ℤ) : ℝ) * (2 : ℝ) ^ grid := by
        rw [Nat.cast_sub hy_lt_pow.le, sub_mul, hu_eq, hky]
        push_cast
        ring
      have hbound : |(((2 ^ (Fy + 1) - y : ℕ) : ℝ) * (2 : ℝ) ^ eMin)| <
          (2 : ℝ) ^ (grid + (p : ℤ)) := by
        have hgs : grid + (p : ℤ) = ((Fy + 1 : ℕ) : ℤ) + eMin := by omega
        rw [hgs, abs_of_nonneg (by positivity), zpow_add₀ h2ne, zpow_natCast]
        have hlt_sub : ((2 ^ (Fy + 1) - y : ℕ) : ℝ) < (2 : ℝ) ^ (Fy + 1) := by
          have : 2 ^ (Fy + 1) - y < 2 ^ (Fy + 1) := by omega
          exact_mod_cast this
        exact mul_lt_mul_of_pos_right hlt_sub (by positivity)
      exact isBinaryFloat_of_int_mul_zpow hval_eq hbound
  have hmem_ins : ∀ {z : ℕ} {xs : List ℕ},
      (z ≠ 0 → IsBinaryFloat p ((z : ℝ) * (2 : ℝ) ^ eMin)) →
      (∀ w ∈ xs, IsBinaryFloat p ((w : ℝ) * (2 : ℝ) ^ eMin)) →
      ∀ w ∈ insertDescPos z xs, IsBinaryFloat p ((w : ℝ) * (2 : ℝ) ^ eMin) := by
    intro z xs hz hxs w hw
    unfold insertDescPos at hw
    split_ifs at hw with hz0
    · exact hxs w hw
    · rcases mem_insertDesc.mp hw with rfl | hmem
      · exact hz hz0
      · exact hxs w hmem
  cases A with
  | nil => cases B <;> simp [essaStep] at hstep
  | cons a₁ as =>
    cases B with
    | nil => simp [essaStep] at hstep
    | cons b₁ bs =>
      have ha₁_pos : 0 < a₁ := hA_pos a₁ (List.mem_cons_self ..)
      have hb₁_pos : 0 < b₁ := hB_pos b₁ (List.mem_cons_self ..)
      have ha0 : a₁ ≠ 0 := Nat.ne_of_gt ha₁_pos
      have hb0 : b₁ ≠ 0 := Nat.ne_of_gt hb₁_pos
      have ha₁_fl := hA_fl a₁ (List.mem_cons_self ..)
      have hb₁_fl := hB_fl b₁ (List.mem_cons_self ..)
      have has_fl : ∀ a ∈ as, IsBinaryFloat p ((a : ℝ) * (2 : ℝ) ^ eMin) :=
        fun a ha ↦ hA_fl a (List.mem_cons_of_mem _ ha)
      have hbs_fl : ∀ b ∈ bs, IsBinaryFloat p ((b : ℝ) * (2 : ℝ) ^ eMin) :=
        fun b hb ↦ hB_fl b (List.mem_cons_of_mem _ hb)
      unfold essaStep at hstep
      simp only [ha0, hb0, ↓reduceIte] at hstep
      split_ifs at hstep with h14 h15 heq hle hgt
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        refine ⟨hmem_ins (fun _ ↦ ?_) has_fl, hbs_fl⟩
        have hst : IsBinaryFloat p ((a₁ : ℝ) * (2 : ℝ) ^ eMin - (b₁ : ℝ) * (2 : ℝ) ^ eMin) := by
          have ha_lo : 2 ^ Nat.log 2 a₁ ≤ a₁ := Nat.pow_log_le_self 2 ha0
          have ha_hi : a₁ < 2 ^ (Nat.log 2 a₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) a₁
          have hb_lo : 2 ^ Nat.log 2 b₁ ≤ b₁ := Nat.pow_log_le_self 2 hb0
          have hb_hi : b₁ < 2 ^ (Nat.log 2 b₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) b₁
          have h2a : a₁ ≤ 2 * b₁ := by
            rw [heq] at ha_hi
            have : 2 ^ (Nat.log 2 b₁ + 1) = 2 * 2 ^ Nat.log 2 b₁ := by rw [pow_succ, mul_comm]
            omega
          refine sterbenz_lemma ha₁_fl hb₁_fl (by positivity) ?_ ?_
          · have : (b₁ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast hle
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ eMin := by positivity
            nlinarith
          · have : (a₁ : ℝ) ≤ 2 * (b₁ : ℝ) := by exact_mod_cast h2a
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ eMin := by positivity
            nlinarith
        simpa [Nat.cast_sub hle, sub_mul] using hst
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        refine ⟨has_fl, hmem_ins (fun _ ↦ ?_) hbs_fl⟩
        have hba : a₁ ≤ b₁ := by omega
        have hst : IsBinaryFloat p ((b₁ : ℝ) * (2 : ℝ) ^ eMin - (a₁ : ℝ) * (2 : ℝ) ^ eMin) := by
          have ha_lo : 2 ^ Nat.log 2 a₁ ≤ a₁ := Nat.pow_log_le_self 2 ha0
          have hb_hi : b₁ < 2 ^ (Nat.log 2 b₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) b₁
          have h2b : b₁ ≤ 2 * a₁ := by
            rw [← heq] at hb_hi
            have : 2 ^ (Nat.log 2 a₁ + 1) = 2 * 2 ^ Nat.log 2 a₁ := by rw [pow_succ, mul_comm]
            omega
          refine sterbenz_lemma hb₁_fl ha₁_fl (by positivity) ?_ ?_
          · have : (a₁ : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hba
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ eMin := by positivity
            nlinarith
          · have : (b₁ : ℝ) ≤ 2 * (a₁ : ℝ) := by exact_mod_cast h2b
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ eMin := by positivity
            nlinarith
        simpa [Nat.cast_sub hba, sub_mul] using hst
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        have hlt : a₁ < 2 ^ (p - 1) * 2 ^ (Nat.log 2 b₁ + 1) := by
          have h14' : a₁ < (bs.length + 1) * 2 ^ (Nat.log 2 b₁ + 1) := by omega
          have hbl : bs.length + 1 ≤ 2 ^ (p - 1) := by simpa using hB_len
          exact lt_of_lt_of_le h14' (Nat.mul_le_mul_right _ hbl)
        have ⟨h1, h2⟩ := hsub_exact a₁ b₁ ha₁_pos hb₁_pos ha₁_fl hb₁_fl hgt hlt
        exact ⟨hmem_ins (fun _ ↦ h2) (hmem_ins (fun _ ↦ h1) has_fl), hbs_fl⟩
      · rcases Prod.mk.inj (Sum.inr.inj hstep) with ⟨rfl, rfl⟩
        have hlog_lt : Nat.log 2 a₁ < Nat.log 2 b₁ := by omega
        have hlt : b₁ < 2 ^ (p - 1) * 2 ^ (Nat.log 2 a₁ + 1) := by
          have h15' : b₁ < (as.length + 1) * 2 ^ (Nat.log 2 a₁ + 1) := by omega
          have hal : as.length + 1 ≤ 2 ^ (p - 1) := by simpa using hA_len
          exact lt_of_lt_of_le h15' (Nat.mul_le_mul_right _ hal)
        have ⟨h1, h2⟩ := hsub_exact b₁ a₁ hb₁_pos ha₁_pos hb₁_fl ha₁_fl hlog_lt hlt
        exact ⟨has_fl, hmem_ins (fun _ ↦ h2) (hmem_ins (fun _ ↦ h1) hbs_fl)⟩

/-- **Total Correctness of ESSA (`essaCore`)** (Section 4.1 Algorithm 2, `paper.md:275-320`):
for any descending sorted lists `A, B : List ℕ` of strictly positive integers,
`essaCore A B = compare A.sum B.sum`. -/
theorem essaCore_correct (A B : List ℕ)
    (hA_sort : A.Pairwise (· ≥ ·)) (hB_sort : B.Pairwise (· ≥ ·))
    (hA_pos : ∀ a ∈ A, 0 < a) (hB_pos : ∀ b ∈ B, 0 < b) :
    essaCore A B = compare A.sum B.sum := by
  cases hstep : essaStep A B with
  | inl ord =>
    rw [essaCore_of_inl hstep]
    cases A with
    | nil =>
      cases B with
      | nil =>
        simp only [essaStep, Sum.inl.injEq] at hstep
        subst hstep
        rfl
      | cons b₁ bs =>
        simp only [essaStep, Sum.inl.injEq] at hstep
        subst hstep
        have hb₁_pos : 0 < b₁ := hB_pos b₁ (List.mem_cons_self ..)
        simp only [List.sum_nil, List.sum_cons]
        exact (compare_lt_iff_lt.mpr (by omega)).symm
    | cons a₁ as =>
      cases B with
      | nil =>
        simp only [essaStep, Sum.inl.injEq] at hstep
        subst hstep
        have ha₁_pos : 0 < a₁ := hA_pos a₁ (List.mem_cons_self ..)
        simp only [List.sum_nil, List.sum_cons]
        exact (compare_gt_iff_gt.mpr (by omega)).symm
      | cons b₁ bs =>
        have ha₁_pos : 0 < a₁ := hA_pos a₁ (List.mem_cons_self ..)
        have hb₁_pos : 0 < b₁ := hB_pos b₁ (List.mem_cons_self ..)
        have ha0 : a₁ ≠ 0 := Nat.ne_of_gt ha₁_pos
        have hb0 : b₁ ≠ 0 := Nat.ne_of_gt hb₁_pos
        unfold essaStep at hstep
        simp only [ha0, hb0, ↓reduceIte] at hstep
        split_ifs at hstep with h14 h15 heq hle hgt
        · rcases Sum.inl.inj hstep with rfl
          have hlt := essa_basis_14 hB_sort h14
          have hgt_sum : (b₁ :: bs).sum < (a₁ :: as).sum := by
            simp only [List.sum_cons] at hlt ⊢; omega
          exact (compare_gt_iff_gt.mpr hgt_sum).symm
        · rcases Sum.inl.inj hstep with rfl
          have hlt := essa_basis_14 hA_sort h15
          have hlt_sum : (a₁ :: as).sum < (b₁ :: bs).sum := by
            simp only [List.sum_cons] at hlt ⊢; omega
          exact (compare_lt_iff_lt.mpr hlt_sum).symm
  | inr p =>
    rcases p with ⟨A', B'⟩
    rw [essaCore_of_inr hstep]
    have hinv := essaStep_invariants hA_sort hB_sort hA_pos hB_pos hstep
    have ih := essaCore_correct A' B' hinv.2.2.2.1 hinv.2.2.2.2.1
      hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2
    rw [ih]
    have hdiff := hinv.1
    rcases lt_trichotomy A.sum B.sum with hlt | heq | hgt
    · rw [compare_lt_iff_lt.mpr hlt, compare_lt_iff_lt.mpr (by omega)]
    · rw [compare_eq_iff_eq.mpr heq, compare_eq_iff_eq.mpr (by omega)]
    · rw [compare_gt_iff_gt.mpr hgt, compare_gt_iff_gt.mpr (by omega)]
termination_by (A.sum + B.sum, A.length + B.length)
decreasing_by
  exact essaStep_measure_lt hstep

/-! ### Lifting ESSA to Arbitrary Finite Lists of Binary Floating-Point Numbers -/

/-- Any finite list of precision-`p` binary floating-point numbers admits a common dyadic grid
`2^eMin` such that every entry is an integer multiple of `2^eMin`. -/
theorem exists_common_dyadic_grid {p : ℕ} (xs : List ℝ)
    (hxs : ∀ x ∈ xs, IsBinaryFloat p x) :
    ∃ eMin : ℤ, ∀ x ∈ xs, ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ eMin := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x rest ih =>
    obtain ⟨m₀, e₀, _, hx⟩ := isBinaryFloat_iff.mp (hxs x (List.mem_cons_self ..))
    obtain ⟨e₁, hrest⟩ := ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
    refine ⟨min e₀ e₁, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · let d : ℕ := (e₀ - min e₀ e₁).toNat
      have hd : (d : ℤ) = e₀ - min e₀ e₁ := Int.toNat_of_nonneg (by omega)
      refine ⟨m₀ * (2 : ℤ) ^ d, ?_⟩
      have hexp : e₀ = (d : ℤ) + min e₀ e₁ := by omega
      calc y = (m₀ : ℝ) * (2 : ℝ) ^ e₀ := hx
        _ = (m₀ : ℝ) * (2 : ℝ) ^ ((d : ℤ) + min e₀ e₁) :=
            congrArg (fun k : ℤ ↦ (m₀ : ℝ) * (2 : ℝ) ^ k) hexp
        _ = ((m₀ * (2 : ℤ) ^ d : ℤ) : ℝ) * (2 : ℝ) ^ min e₀ e₁ := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
            push_cast; ring
    · obtain ⟨m, hm⟩ := hrest y hmem
      let d : ℕ := (e₁ - min e₀ e₁).toNat
      have hd : (d : ℤ) = e₁ - min e₀ e₁ := Int.toNat_of_nonneg (by omega)
      refine ⟨m * (2 : ℤ) ^ d, ?_⟩
      have hexp : e₁ = (d : ℤ) + min e₀ e₁ := by omega
      calc y = (m : ℝ) * (2 : ℝ) ^ e₁ := hm
        _ = (m : ℝ) * (2 : ℝ) ^ ((d : ℤ) + min e₀ e₁) :=
            congrArg (fun k : ℤ ↦ (m : ℝ) * (2 : ℝ) ^ k) hexp
        _ = ((m * (2 : ℤ) ^ d : ℤ) : ℝ) * (2 : ℝ) ^ min e₀ e₁ := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
            push_cast; ring

/-- Exact sign determination for any real sum `∑ a_i - ∑ b_j` whose positive summands lie on a
common dyadic grid `2^eMin`: sorting the positive integer mantissas descending and running
`essaCore` returns the exact sign of the real sum. -/
theorem essa_exact_sign_real (eMin : ℤ) (A B : List ℕ)
    (hA_pos : ∀ a ∈ A, 0 < a) (hB_pos : ∀ b ∈ B, 0 < b) :
    let aReals := A.map (fun a : ℕ ↦ (a : ℝ) * (2 : ℝ) ^ eMin)
    let bReals := B.map (fun b : ℕ ↦ (b : ℝ) * (2 : ℝ) ^ eMin)
    (essaCore (sortDesc A) (sortDesc B) = Ordering.gt ↔ bReals.sum < aReals.sum) ∧
    (essaCore (sortDesc A) (sortDesc B) = Ordering.lt ↔ aReals.sum < bReals.sum) ∧
    (essaCore (sortDesc A) (sortDesc B) = Ordering.eq ↔ aReals.sum = bReals.sum) := by
  have hA_sort : (sortDesc A).Pairwise (· ≥ ·) := sortDesc_pairwise A
  have hB_sort : (sortDesc B).Pairwise (· ≥ ·) := sortDesc_pairwise B
  have hA_pos' : ∀ a ∈ sortDesc A, 0 < a := fun a ha ↦ hA_pos a (mem_sortDesc.mp ha)
  have hB_pos' : ∀ b ∈ sortDesc B, 0 < b := fun b hb ↦ hB_pos b (mem_sortDesc.mp hb)
  have hcorr : essaCore (sortDesc A) (sortDesc B) = compare A.sum B.sum := by
    simpa [sortDesc_sum] using essaCore_correct (sortDesc A) (sortDesc B) hA_sort hB_sort
      hA_pos' hB_pos'
  have hsum_map : ∀ (L : List ℕ),
      (L.map (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ eMin)).sum = (L.sum : ℝ) * (2 : ℝ) ^ eMin := by
    intro L
    induction L with
    | nil => simp
    | cons n ns ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      ring
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ eMin := by positivity
  rw [hcorr]
  dsimp only
  rw [hsum_map A, hsum_map B]
  refine ⟨?_, ?_, ?_⟩
  · rw [compare_gt_iff_gt, mul_lt_mul_iff_left₀ hpow_pos]
    exact_mod_cast Iff.rfl
  · rw [compare_lt_iff_lt, mul_lt_mul_iff_left₀ hpow_pos]
    exact_mod_cast Iff.rfl
  · rw [compare_eq_iff_eq, mul_right_cancel_iff_of_pos hpow_pos]
    exact_mod_cast Iff.rfl

/-- Concrete non-degenerate witness for ESSA: on `A = [26, 18]` and `B = [45]`,
`essaCore` executes multi-step alternating splits and returns `Ordering.lt` matching
`26 + 18 = 44 < 45`. -/
theorem essa_nonvacuity :
    essaCore (sortDesc [26, 18]) (sortDesc [45]) = Ordering.lt := by
  have h := essaCore_correct (sortDesc [26, 18]) (sortDesc [45])
    (sortDesc_pairwise _) (sortDesc_pairwise _)
    (fun a ha ↦ by
      have hm := mem_sortDesc.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> norm_num)
    (fun b hb ↦ by
      have hm := mem_sortDesc.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl; norm_num)
  rw [h, sortDesc_sum, sortDesc_sum]
  decide

end Papers.arxiv_2211_04402
