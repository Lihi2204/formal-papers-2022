module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import PaperLib.Combinatorics.LatticePath.ExcursionArea

/-!
# Motzkin Words, Modified Motzkin Words, and Motzkin Ballot Paths

List-based Motzkin words bridged to `Combinatorics.MotzkinPath n 0 0`, modified Motzkin words
on $\{h, u, d, *\}$, star-position indices, Motzkin reversal $M^R$, and Motzkin ballot paths
$\mathcal{T}_{n,k}$ with counts $T_{n,k}$.

## Main declarations

- `StarMotzkinStep`, `motzkinStepToStar`, `starToMotzkinStep?`: letters $\{h, u, d, *\}$ and
  maps to and from `Combinatorics.MotzkinStep`.
- `IsMotzkinStepList`, `MotzkinListWord`, `motzkinListEquivMotzkinPath`, `card_motzkinListWord`,
  `reverseMotzkinList`: list Motzkin words, cardinality `Nat.motzkin n`, and reversal $M^R$.
- `eraseStars`, `IsStarMotzkinList`, `StarMotzkinWord`, `positionsWhere`, `starIndices`,
  `countBeforeStar`: modified Motzkin words on $\{h, u, d, *\}$ and star-position helpers.
- `IsMotzkinBallot`, `MotzkinBallotPath`, `motzkinBallot`, `IsMotzkinBallotList`,
  `motzkinBallotListEquiv`: Motzkin ballot paths $\mathcal{T}_{n,k}$ and $T_{n,k}$.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:221–224`: Motzkin paths $\mathcal{M}_n$, Motzkin numbers $M_n$, and modified Motzkin
  words $\mathcal{M}^*_n$.
- `main.tex:412–416`: Motzkin ballot paths $\mathcal{T}_{n,k}$, numbers $T_{n,k}$, and reversal
  $M^R$.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

private lemma take_filterMap_eq_filterMap_take {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (k : ℕ), ∃ k' ≤ l.length, (l.filterMap f).take k = (l.take k').filterMap f
  | [], _ => ⟨0, Nat.le_refl 0, by simp⟩
  | a :: as, k => by
    cases hfa : f a with
    | none =>
      obtain ⟨k', hk', hEq⟩ := take_filterMap_eq_filterMap_take f as k
      exact ⟨k' + 1, Nat.succ_le_succ hk', by simp [hfa, List.take_succ_cons, hEq]⟩
    | some b => cases k with
      | zero => exact ⟨0, Nat.zero_le _, by simp⟩
      | succ k =>
        obtain ⟨k', hk', hEq⟩ := take_filterMap_eq_filterMap_take f as k
        exact ⟨k' + 1, Nat.succ_le_succ hk', by simp [hfa, List.take_succ_cons, hEq]⟩

private lemma count_filterMap_eq_countP {α β : Type*} [DecidableEq β]
    (f : α → Option β) (b : β) (l : List α) :
    (l.filterMap f).count b = l.countP (fun a ↦ f a == some b) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hfa : f a with
    | none => simp [hfa, ih]
    | some y => by_cases hy : y = b <;> simp [hfa, hy, ih]

/-! ### Modified Motzkin alphabet and Motzkin list words -/

/-- Letters of a modified Motzkin word $\{h, u, d, *\}$. -/
inductive StarMotzkinStep : Type
  | up : StarMotzkinStep | level : StarMotzkinStep
  | down : StarMotzkinStep | star : StarMotzkinStep
  deriving DecidableEq, Repr

instance instFintypeStarMotzkinStep : Fintype StarMotzkinStep where
  elems := ⟨[StarMotzkinStep.up, .level, .down, .star], by decide⟩
  complete c := by cases c <;> simp

/-- Embedding of `Combinatorics.MotzkinStep` into `StarMotzkinStep`. -/
def motzkinStepToStar : Combinatorics.MotzkinStep → StarMotzkinStep
  | .up => .up | .level => .level | .down => .down

@[simp] theorem motzkinStepToStar_up : motzkinStepToStar .up = .up := by
  unfold motzkinStepToStar; rfl
@[simp] theorem motzkinStepToStar_level : motzkinStepToStar .level = .level := by
  unfold motzkinStepToStar; rfl
@[simp] theorem motzkinStepToStar_down : motzkinStepToStar .down = .down := by
  unfold motzkinStepToStar; rfl

/-- Projection erasing `.star` to `none`. -/
def starToMotzkinStep? : StarMotzkinStep → Option Combinatorics.MotzkinStep
  | .up => some .up | .level => some .level | .down => some .down | .star => none

@[simp] theorem starToMotzkinStep?_up : starToMotzkinStep? .up = some .up := by
  unfold starToMotzkinStep?; rfl
@[simp] theorem starToMotzkinStep?_level : starToMotzkinStep? .level = some .level := by
  unfold starToMotzkinStep?; rfl
@[simp] theorem starToMotzkinStep?_down : starToMotzkinStep? .down = some .down := by
  unfold starToMotzkinStep?; rfl
@[simp] theorem starToMotzkinStep?_star : starToMotzkinStep? .star = none := by
  unfold starToMotzkinStep?; rfl

@[simp] theorem starToMotzkinStep?_motzkinStepToStar (s : Combinatorics.MotzkinStep) :
    starToMotzkinStep? (motzkinStepToStar s) = some s := by cases s <;> simp

/-- Motzkin condition on a list of `Combinatorics.MotzkinStep`. -/
def IsMotzkinStepList (w : List Combinatorics.MotzkinStep) : Prop :=
  (∀ k ≤ w.length, (w.take k).count .down ≤ (w.take k).count .up) ∧ w.count .up = w.count .down

theorem isMotzkinStepList_iff (w : List Combinatorics.MotzkinStep) :
    IsMotzkinStepList w ↔
      (∀ k ≤ w.length, (w.take k).count .down ≤ (w.take k).count .up) ∧
        w.count .up = w.count .down := Iff.rfl

instance instDecidablePredIsMotzkinStepList : DecidablePred IsMotzkinStepList := fun w ↦
  decidable_of_iff
    ((∀ k : Fin (w.length + 1), (w.take k.1).count .down ≤ (w.take k.1).count .up) ∧
      w.count .up = w.count .down)
    (by
      rw [isMotzkinStepList_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 ⟨k, Nat.lt_succ_of_le hk⟩, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ h1 k.1 (Nat.lt_succ_iff.mp k.isLt), h2⟩⟩)

/-- Motzkin words of length `n` represented as lists of `Combinatorics.MotzkinStep`. -/
abbrev MotzkinListWord (n : ℕ) : Type :=
  { w : List Combinatorics.MotzkinStep // w.length = n ∧ IsMotzkinStepList w }

/-- Extensionality for `MotzkinListWord n` on underlying lists. -/
@[ext] theorem MotzkinListWord.ext {n : ℕ} {w₁ w₂ : MotzkinListWord n} (h : w₁.1 = w₂.1) :
    w₁ = w₂ := Subtype.ext h

private lemma sum_delta_ofFn_motzkin {m : ℕ} (f : Fin m → Combinatorics.MotzkinStep) :
    ((List.ofFn f).count .up : ℤ) - ((List.ofFn f).count .down : ℤ) =
      ∑ i : Fin m, (f i).delta := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]; have ih' := ih (fun i ↦ f i.succ)
    cases h0 : f 0 <;> simp only [List.count_cons, h0, beq_self_eq_true, ↓reduceIte,
      beq_iff_eq, Combinatorics.MotzkinStep.delta_up, Combinatorics.MotzkinStep.delta_level,
      Combinatorics.MotzkinStep.delta_down, reduceCtorEq] at * <;> omega

private lemma sum_delta_take_ofFn_motzkin {m : ℕ} (f : Fin m → Combinatorics.MotzkinStep)
    (k : ℕ) :
    ((List.ofFn f).take k |>.count .up : ℤ) - ((List.ofFn f).take k |>.count .down : ℤ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), (f i).delta := by
  have htake : (List.ofFn f).take k = List.ofFn (fun i : Fin (min k m) ↦ f ⟨i.1, by omega⟩) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [htake, sum_delta_ofFn_motzkin]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun i _ ↦ by simp [lt_min_iff.mp i.isLt])
    (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.1, lt_min_iff.mpr ⟨hj, j.isLt⟩⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Equivalence between `MotzkinListWord n` and `Combinatorics.MotzkinPath n 0 0`. -/
def motzkinListEquivMotzkinPath (n : ℕ) : MotzkinListWord n ≃ Combinatorics.MotzkinPath n 0 0 where
  toFun w :=
    let f : Fin n → Combinatorics.MotzkinStep := fun i ↦ w.1[i.1]'(by rw [w.2.1]; exact i.isLt)
    have hofFn : List.ofFn f = w.1 := List.ext_getElem (by simp [w.2.1]) fun _ _ _ ↦ by simp [f]
    (Combinatorics.motzkinPathEquivStepSeq n).symm
      ⟨fun i ↦ (f i).delta, fun i ↦ (f i).delta_mem_values,
        by have hs := sum_delta_ofFn_motzkin f
           have hw := (isMotzkinStepList_iff w.1).mp w.2.2
           rw [hofFn, hw.2, sub_self] at hs; exact hs.symm,
        fun k hk ↦ by
          have hs := sum_delta_take_ofFn_motzkin f k; rw [hofFn] at hs
          have hle := ((isMotzkinStepList_iff w.1).mp w.2.2).1 k (by rw [w.2.1]; exact hk)
          dsimp only; omega⟩
  invFun ω :=
    let w := List.ofFn ω.step
    ⟨w, by simp [w], (isMotzkinStepList_iff w).mpr
      ⟨fun k hk ↦ by
        simp only [w, List.length_ofFn] at hk
        have hs := sum_delta_take_ofFn_motzkin ω.step k
        have hht := ω.height_eq_add_sum_delta ⟨k, Nat.lt_succ_of_le hk⟩
        simp only [Nat.cast_zero, zero_add] at hht
        change ((w.take k).count .up : ℤ) - ((w.take k).count .down : ℤ) = _ at hs; omega,
      by
        have hs := sum_delta_ofFn_motzkin ω.step
        have htot := ω.sum_delta_eq_sub; simp only [sub_self] at htot
        change (w.count .up : ℤ) - (w.count .down : ℤ) = _ at hs; omega⟩⟩
  left_inv w := Subtype.ext <| List.ext_getElem (by simp [w.2.1]) fun i hi1 hi2 ↦ by
    simp only [List.getElem_ofFn, Combinatorics.motzkinPathEquivStepSeq_symm_apply]
    apply Combinatorics.MotzkinStep.delta_injective
    simp [Combinatorics.MotzkinPath.delta_step_ofStepSeq]
  right_inv ω := Combinatorics.MotzkinPath.step_injective <| funext fun i ↦ by
    simp only [Combinatorics.motzkinPathEquivStepSeq_symm_apply]
    apply Combinatorics.MotzkinStep.delta_injective
    simp [Combinatorics.MotzkinPath.delta_step_ofStepSeq]

@[simp] theorem step_motzkinListEquivMotzkinPath (n : ℕ) (w : MotzkinListWord n) (i : Fin n) :
    (motzkinListEquivMotzkinPath n w).step i = w.1[i.1]'(by rw [w.2.1]; exact i.isLt) := by
  unfold motzkinListEquivMotzkinPath; apply Combinatorics.MotzkinStep.delta_injective
  simp [Combinatorics.MotzkinPath.delta_step_ofStepSeq]

@[simp] theorem motzkinListEquivMotzkinPath_symm_apply_toList (n : ℕ)
    (ω : Combinatorics.MotzkinPath n 0 0) :
    ((motzkinListEquivMotzkinPath n).symm ω).1 = List.ofFn ω.step := by
  unfold motzkinListEquivMotzkinPath; rfl

instance instFintypeMotzkinListWord (n : ℕ) : Fintype (MotzkinListWord n) :=
  Fintype.ofEquiv _ (motzkinListEquivMotzkinPath n).symm

/-- The number of Motzkin list words of length `n` equals `Nat.motzkin n`. -/
theorem card_motzkinListWord (n : ℕ) : Fintype.card (MotzkinListWord n) = Nat.motzkin n := by
  rw [Fintype.card_congr (motzkinListEquivMotzkinPath n), Combinatorics.card_motzkinPath_zero]

/-! ### Reversal $M^R$ on Motzkin list words -/

/-- Reverse a list of Motzkin steps by reversing order and exchanging `.up` and `.down`. -/
def reverseMotzkinList (w : List Combinatorics.MotzkinStep) : List Combinatorics.MotzkinStep :=
  w.reverse.map Combinatorics.MotzkinStep.reverse

theorem reverseMotzkinList_def (w : List Combinatorics.MotzkinStep) :
    reverseMotzkinList w = w.reverse.map Combinatorics.MotzkinStep.reverse := by
  unfold reverseMotzkinList; rfl

@[simp] theorem length_reverseMotzkinList (w : List Combinatorics.MotzkinStep) :
    (reverseMotzkinList w).length = w.length := by simp [reverseMotzkinList_def]

@[simp] theorem reverseMotzkinList_reverseMotzkinList (w : List Combinatorics.MotzkinStep) :
    reverseMotzkinList (reverseMotzkinList w) = w := by
  rw [reverseMotzkinList_def, reverseMotzkinList_def, List.map_reverse, List.map_map]
  have hcomp : Combinatorics.MotzkinStep.reverse ∘ Combinatorics.MotzkinStep.reverse = id :=
    funext fun x ↦ by cases x <;> rfl
  rw [hcomp, List.map_id, List.reverse_reverse]

private lemma count_reverse_step (w : List Combinatorics.MotzkinStep)
    (s : Combinatorics.MotzkinStep) :
    (reverseMotzkinList w).count s = w.count s.reverse := by
  rw [reverseMotzkinList_def, List.count_eq_countP, List.countP_map, List.countP_reverse,
    List.count_eq_countP]
  congr 1; funext x; cases x <;> cases s <;> rfl

theorem isMotzkinStepList_reverseMotzkinList {w : List Combinatorics.MotzkinStep}
    (hw : IsMotzkinStepList w) : IsMotzkinStepList (reverseMotzkinList w) := by
  rw [isMotzkinStepList_iff] at hw ⊢
  refine ⟨fun k hk ↦ ?_, by simp [count_reverse_step, hw.2]⟩
  rw [length_reverseMotzkinList] at hk
  rw [reverseMotzkinList_def, ← List.map_take, List.take_reverse, ← reverseMotzkinList_def,
    count_reverse_step, count_reverse_step]
  have htake := hw.1 (w.length - k) (Nat.sub_le _ _)
  have h1 : (w.take (w.length - k)).count .up + (w.drop (w.length - k)).count .up =
      w.count .up := by
    rw [← List.count_append, List.take_append_drop]
  have h2 : (w.take (w.length - k)).count .down + (w.drop (w.length - k)).count .down =
      w.count .down := by
    rw [← List.count_append, List.take_append_drop]
  rw [Combinatorics.MotzkinStep.reverse_up, Combinatorics.MotzkinStep.reverse_down] at *
  omega

/-- Reversal involution $M \mapsto M^R$ on `MotzkinListWord n`. -/
def reverseMotzkinWordEquiv (n : ℕ) : MotzkinListWord n ≃ MotzkinListWord n where
  toFun M := ⟨reverseMotzkinList M.1, by simp [M.2.1], isMotzkinStepList_reverseMotzkinList M.2.2⟩
  invFun M := ⟨reverseMotzkinList M.1, by simp [M.2.1], isMotzkinStepList_reverseMotzkinList M.2.2⟩
  left_inv M := MotzkinListWord.ext (reverseMotzkinList_reverseMotzkinList M.1)
  right_inv M := MotzkinListWord.ext (reverseMotzkinList_reverseMotzkinList M.1)

@[simp] theorem reverseMotzkinWordEquiv_apply (n : ℕ) (M : MotzkinListWord n) :
    (reverseMotzkinWordEquiv n M).1 = reverseMotzkinList M.1 := by
  unfold reverseMotzkinWordEquiv; rfl

@[simp] theorem reverseMotzkinWordEquiv_symm_apply (n : ℕ) (M : MotzkinListWord n) :
    ((reverseMotzkinWordEquiv n).symm M).1 = reverseMotzkinList M.1 := by
  unfold reverseMotzkinWordEquiv; rfl

/-! ### Modified Motzkin words and star indices -/

/-- Erase all `.star` entries from a modified Motzkin word. -/
def eraseStars (w : List StarMotzkinStep) : List Combinatorics.MotzkinStep :=
  w.filterMap starToMotzkinStep?

theorem eraseStars_def (w : List StarMotzkinStep) :
    eraseStars w = w.filterMap starToMotzkinStep? := by unfold eraseStars; rfl
@[simp] theorem eraseStars_nil : eraseStars [] = [] := by unfold eraseStars; rfl
@[simp] theorem eraseStars_append (w₁ w₂ : List StarMotzkinStep) :
    eraseStars (w₁ ++ w₂) = eraseStars w₁ ++ eraseStars w₂ := by simp [eraseStars_def]

theorem count_eraseStars_up (w : List StarMotzkinStep) :
    (eraseStars w).count .up = w.count .up := by
  rw [eraseStars_def, count_filterMap_eq_countP]; congr 1; funext a; cases a <;> simp

theorem count_eraseStars_down (w : List StarMotzkinStep) :
    (eraseStars w).count .down = w.count .down := by
  rw [eraseStars_def, count_filterMap_eq_countP]; congr 1; funext a; cases a <;> simp

theorem count_add_star (c : StarMotzkinStep) (hc : c ≠ .star) (l : List StarMotzkinStep) :
    l.count c + l.count .star = l.countP (fun s ↦ s == c || s == .star) := by
  induction l with
  | nil => simp
  | cons a _ ih => cases a <;> cases c <;> simp_all <;> omega

/-- Predicate asserting that erasing `.star` entries from `w` leaves a Motzkin step list. -/
def IsStarMotzkinList (w : List StarMotzkinStep) : Prop := IsMotzkinStepList (eraseStars w)

theorem isStarMotzkinList_iff (w : List StarMotzkinStep) :
    IsStarMotzkinList w ↔ IsMotzkinStepList (eraseStars w) := Iff.rfl

instance instDecidablePredIsStarMotzkinList : DecidablePred IsStarMotzkinList :=
  fun w ↦ inferInstanceAs (Decidable (IsMotzkinStepList (eraseStars w)))

/-- Modified Motzkin words of length `n` on $\{h, u, d, *\}$. -/
abbrev StarMotzkinWord (n : ℕ) : Type :=
  { w : List StarMotzkinStep // w.length = n ∧ IsStarMotzkinList w }

/-- Extensionality for `StarMotzkinWord n` on underlying lists. -/
@[ext] theorem StarMotzkinWord.ext {n : ℕ} {w₁ w₂ : StarMotzkinWord n} (h : w₁.1 = w₂.1) :
    w₁ = w₂ := Subtype.ext h

instance instFintypeStarMotzkinWord (n : ℕ) : Fintype (StarMotzkinWord n) :=
  Fintype.ofEquiv { f : Fin n → StarMotzkinStep // IsStarMotzkinList (List.ofFn f) }
    { toFun := fun f ↦ ⟨List.ofFn f.1, List.length_ofFn, f.2⟩
      invFun := fun w ↦ ⟨fun i ↦ w.1[i.1]'(by rw [w.2.1]; exact i.isLt), by
        have h : List.ofFn (fun i : Fin n ↦ w.1[i.1]'(by rw [w.2.1]; exact i.isLt)) = w.1 :=
          List.ext_getElem (by simp [w.2.1]) fun _ _ _ ↦ by simp
        rw [h]; exact w.2.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun w ↦ Subtype.ext (List.ext_getElem (by simp [w.2.1]) fun _ _ _ ↦ by simp) }

/-- List of indices `≥ j` where predicate `p` holds in `w`. -/
def positionsWhere (p : StarMotzkinStep → Bool) : List StarMotzkinStep → ℕ → List ℕ
  | [], _ => []
  | c :: cs, j => if p c then j :: positionsWhere p cs (j + 1) else positionsWhere p cs (j + 1)

theorem length_positionsWhere (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (j : ℕ) : (positionsWhere p w j).length = w.countP p := by
  induction w generalizing j with
  | nil => simp [positionsWhere]
  | cons c cs ih => simp only [positionsWhere, List.countP_cons]; split_ifs <;> simp [ih]

theorem pairwise_lt_positionsWhere (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (j : ℕ) :
    (positionsWhere p w j).Pairwise (· < ·) ∧
      ∀ x ∈ positionsWhere p w j, j ≤ x ∧ x < j + w.length := by
  induction w generalizing j with
  | nil => simp [positionsWhere]
  | cons c cs ih =>
    have h := ih (j + 1); simp only [positionsWhere, List.length_cons]; split_ifs
    · refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ by have := (h.2 y hy).1; omega, h.1⟩, ?_⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by have := (h.2 x hx).1; omega, by have := (h.2 x hx).2; omega⟩
    · exact ⟨h.1, fun x hx ↦ by have := h.2 x hx; omega⟩

theorem mem_positionsWhere_iff (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (j x : ℕ) : x ∈ positionsWhere p w j ↔ j ≤ x ∧ (w[x - j]?).any p = true := by
  induction w generalizing j with
  | nil => simp [positionsWhere]
  | cons c cs ih =>
    rcases lt_trichotomy x j with hlt | rfl | hgt
    · refine ⟨fun h ↦ ?_, fun ⟨h, _⟩ ↦ by omega⟩
      simp only [positionsWhere] at h; split_ifs at h
      · rcases List.mem_cons.mp h with rfl | h
        · omega
        · exact absurd ((pairwise_lt_positionsWhere p cs (j + 1)).2 x h).1 (by omega)
      · exact absurd ((pairwise_lt_positionsWhere p cs (j + 1)).2 x h).1 (by omega)
    · simp only [positionsWhere, Nat.sub_self, List.getElem?_cons_zero, Option.any_some,
        le_refl, true_and]
      split_ifs with hp
      · simp [hp]
      · simp only [hp, Bool.false_eq_true, iff_false]
        exact fun h ↦ absurd ((pairwise_lt_positionsWhere p cs (x + 1)).2 x h).1 (by omega)
    · rw [show x - j = (x - (j + 1)) + 1 by omega, List.getElem?_cons_succ]
      simp only [positionsWhere]; split_ifs <;>
        simp [ih (j + 1), show j ≤ x by omega, show j + 1 ≤ x by omega, ne_of_gt hgt]

theorem positionsWhere_take_eq_filter (p : StarMotzkinStep → Bool)
    (w : List StarMotzkinStep) (j t : ℕ) :
    positionsWhere p (w.take t) j = (positionsWhere p w j).filter (· < j + t) := by
  induction w generalizing j t with
  | nil => simp [positionsWhere]
  | cons c cs ih => cases t with
    | zero =>
      simp only [List.take_zero, positionsWhere, Nat.add_zero]
      symm; rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_lt]
      split_ifs at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact Nat.le_of_lt ((pairwise_lt_positionsWhere p cs (j + 1)).2 x hx).1
      · exact Nat.le_of_lt ((pairwise_lt_positionsWhere p cs (j + 1)).2 x hx).1
    | succ t =>
      simp only [List.take_succ_cons, positionsWhere]
      split_ifs <;> simp [ih (j + 1) t, add_assoc, add_comm 1 t]

/-- 0-indexed positions of `.star` in `w`. -/
def starIndices (w : List StarMotzkinStep) : List ℕ :=
  positionsWhere (· == .star) w 0

theorem starIndices_length (w : List StarMotzkinStep) :
    (starIndices w).length = w.count .star := by
  unfold starIndices; rw [length_positionsWhere, List.count_eq_countP]

theorem pairwise_lt_starIndices (w : List StarMotzkinStep) :
    (starIndices w).Pairwise (· < ·) := by
  unfold starIndices; exact (pairwise_lt_positionsWhere (· == .star) w 0).1

theorem mem_starIndices_iff (w : List StarMotzkinStep) (k : ℕ) :
    k ∈ starIndices w ↔ w[k]? = some .star := by
  unfold starIndices; rw [mem_positionsWhere_iff]; cases w[k]? <;> simp

/-- Number of `c` strictly before the `idx`-th `.star` in `w` (0-indexed; `w.count c` if absent). -/
def countBeforeStar (c : StarMotzkinStep) (idx : ℕ) (w : List StarMotzkinStep) : ℕ :=
  match (starIndices w)[idx]? with | some k => (w.take k).count c | none => w.count c

theorem countBeforeStar_def (c : StarMotzkinStep) (idx : ℕ) (w : List StarMotzkinStep) :
    countBeforeStar c idx w =
      match (starIndices w)[idx]? with | some k => (w.take k).count c | none => w.count c := by
  unfold countBeforeStar; rfl

theorem countBeforeStar_of_getElem? {c : StarMotzkinStep} {idx k : ℕ}
    {w : List StarMotzkinStep} (h : (starIndices w)[idx]? = some k) :
    countBeforeStar c idx w = (w.take k).count c := by
  rw [countBeforeStar_def, h]

/-! ### Motzkin ballot paths $\mathcal{T}_{n,k}$ -/

/-- Membership predicate for Motzkin ballot paths $\mathcal{T}_{n,k}$. -/
def IsMotzkinBallot (n k : ℕ) (M : Combinatorics.MotzkinPath n 0 0) : Prop :=
  1 ≤ k ∧ ((n = k - 1 ∧ ∀ j : Fin n, M.step j = .level) ∨
    (k ≤ n ∧ (∀ j : Fin n, j.1 < k - 1 → M.step j ≠ .down) ∧
      if h : k - 1 < n then M.step ⟨k - 1, h⟩ = .down else False))

theorem isMotzkinBallot_iff (n k : ℕ) (M : Combinatorics.MotzkinPath n 0 0) :
    IsMotzkinBallot n k M ↔
      1 ≤ k ∧ ((n = k - 1 ∧ ∀ j : Fin n, M.step j = .level) ∨
        (k ≤ n ∧ (∀ j : Fin n, j.1 < k - 1 → M.step j ≠ .down) ∧
          ∃ h : k - 1 < n, M.step ⟨k - 1, h⟩ = .down)) := by
  unfold IsMotzkinBallot; constructor <;> rintro ⟨hk, h | ⟨hle, hlt, hst⟩⟩
  · exact ⟨hk, Or.inl h⟩
  · have hklt : k - 1 < n := by omega
    simp only [hklt, ↓reduceDIte] at hst
    exact ⟨hk, Or.inr ⟨hle, hlt, ⟨hklt, hst⟩⟩⟩
  · exact ⟨hk, Or.inl h⟩
  · obtain ⟨hklt, hst⟩ := hst
    exact ⟨hk, Or.inr ⟨hle, hlt, by simp [hklt, hst]⟩⟩

instance instDecidablePredIsMotzkinBallot (n k : ℕ) :
    DecidablePred (IsMotzkinBallot n k) := fun M ↦
  inferInstanceAs (Decidable (1 ≤ k ∧ ((n = k - 1 ∧ ∀ j : Fin n, M.step j = .level) ∨
    (k ≤ n ∧ (∀ j : Fin n, j.1 < k - 1 → M.step j ≠ .down) ∧
      if h : k - 1 < n then M.step ⟨k - 1, h⟩ = .down else False))))

/-- The type $\mathcal{T}_{n,k}$ of Motzkin ballot paths. -/
abbrev MotzkinBallotPath (n k : ℕ) : Type :=
  { M : Combinatorics.MotzkinPath n 0 0 // IsMotzkinBallot n k M }

/-- The Motzkin ballot number $T_{n,k} = |\mathcal{T}_{n,k}|$. -/
def motzkinBallot (n k : ℕ) : ℕ := Fintype.card (MotzkinBallotPath n k)

theorem motzkinBallot_def (n k : ℕ) :
    motzkinBallot n k = Fintype.card (MotzkinBallotPath n k) := by
  unfold motzkinBallot; rfl

/-- List characterization of `IsMotzkinBallot n k` on `List Combinatorics.MotzkinStep`. -/
def IsMotzkinBallotList (n k : ℕ) (w : List Combinatorics.MotzkinStep) : Prop :=
  1 ≤ k ∧ ((n = k - 1 ∧ ∀ c ∈ w, c = .level) ∨
    (k ≤ n ∧ (∀ j : Fin (k - 1), w[j.1]? ≠ some .down) ∧ w[k - 1]? = some .down))

theorem isMotzkinBallotList_iff (n k : ℕ) (w : List Combinatorics.MotzkinStep) :
    IsMotzkinBallotList n k w ↔
      1 ≤ k ∧ ((n = k - 1 ∧ ∀ c ∈ w, c = .level) ∨
        (k ≤ n ∧ (∀ j < k - 1, w[j]? ≠ some .down) ∧ w[k - 1]? = some .down)) := by
  unfold IsMotzkinBallotList
  exact and_congr_right fun _ ↦ or_congr_right <| and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j.1 j.isLt⟩

instance instDecidablePredIsMotzkinBallotList (n k : ℕ) :
    DecidablePred (IsMotzkinBallotList n k) := fun w ↦
  inferInstanceAs (Decidable (1 ≤ k ∧ ((n = k - 1 ∧ ∀ c ∈ w, c = .level) ∨
    (k ≤ n ∧ (∀ j : Fin (k - 1), w[j.1]? ≠ some .down) ∧ w[k - 1]? = some .down))))

/-- Equivalence between list-represented and path-represented Motzkin ballot paths. -/
def motzkinBallotListEquiv (n k : ℕ) :
    { M : MotzkinListWord n // IsMotzkinBallotList n k M.1 } ≃ MotzkinBallotPath n k :=
  (motzkinListEquivMotzkinPath n).subtypeEquiv fun M ↦ by
    rw [isMotzkinBallotList_iff, isMotzkinBallot_iff]
    refine and_congr_right fun hk ↦ or_congr ?_ ?_
    · refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h c hc ↦ ?_⟩
      · rw [step_motzkinListEquivMotzkinPath]
        exact h _ (List.getElem_mem _)
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hi' : i < n := by rwa [← M.2.1]
        simpa [step_motzkinListEquivMotzkinPath] using h ⟨i, hi'⟩
    · refine and_congr_right fun hkn ↦ and_congr ?_ ?_
      · refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
        · rw [step_motzkinListEquivMotzkinPath]
          intro heq
          have hj' : j.1 < M.1.length := by rw [M.2.1]; exact j.isLt
          exact h j.1 hj (by rw [List.getElem?_eq_getElem hj', heq])
        · have hj' : j < M.1.length := by rw [M.2.1]; omega
          rw [List.getElem?_eq_getElem hj']; intro heq
          exact h ⟨j, by omega⟩ hj (by
            rw [step_motzkinListEquivMotzkinPath]; exact Option.some.inj heq)
      · have hlt : k - 1 < n := by omega
        have hlt' : k - 1 < M.1.length := by rw [M.2.1]; exact hlt
        rw [List.getElem?_eq_getElem hlt', Option.some.injEq]
        exact ⟨fun heq ↦ ⟨hlt, by rw [step_motzkinListEquivMotzkinPath]; exact heq⟩,
          fun ⟨_, heq⟩ ↦ by rwa [step_motzkinListEquivMotzkinPath] at heq⟩

end Papers.arxiv_2205_09686
