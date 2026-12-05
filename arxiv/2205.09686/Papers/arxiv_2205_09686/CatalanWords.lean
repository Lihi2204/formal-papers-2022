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

public import Papers.arxiv_2205_09686.DyckBlocks
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.StarBijection
import Mathlib.Data.Finset.Powerset

/-!
# 3-Dimensional Catalan Words and the Section 1 Enumeration Formula

Formalization of 3-dimensional Catalan words on $\{x, y, z\}$, subword projections
$D_{xy}(C)$ and $D_{yz}(C)$, the enumeration formula
$|\{ C \in \mathcal{C}_n : D_{xy}(C) = D_{yz}(C) = D \}| = L(D)$ via binary interleaving words
between consecutive $y$'s, and concrete examples/figures from Sections 1–2.

## Main declarations

- `CatalanLetter`, `IsCatalanWord3`, `isCatalanWord3_iff`, `CatalanWord3`: 3-dimensional Catalan
  words of semilength `n` (`x ≥ y ≥ z` prefix condition and endpoint `(n, n, n)`).
- `subwordXY`, `subwordXY_toList`, `subwordYZ`, `subwordYZ_toList`: projections $D_{xy}, D_{yz}$.
- `catalanWord3SubwordEquiv`, `card_catalanWord3_subword_eq_lStat`,
  `card_catalanWord3_subwordXY_eq_subwordYZ`: bijection and enumeration formula $L(D)$.
- `subword_example_n4`, `card_catalanWord3_two`, `catalanWord3_two_examples`,
  `figure_catWord_lStat_and_total`, `figure_catWord_words`, `example_RSEx`: Section 1–2 checks.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:113–140` (Section 1, `Figure \ref{CatWord}`): `CatalanWord3`, `subwordXY`,
  `subwordYZ`, `catalanWord3SubwordEquiv`, `card_catalanWord3_subword_eq_lStat`,
  `card_catalanWord3_subwordXY_eq_subwordYZ`, `figure_catWord_lStat_and_total`,
  `figure_catWord_words`.
- `main.tex:208–257` (`Example \ref{RSEx}`, Example 2.4): `example_RSEx`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Private list and filterMap helpers -/

private lemma count_filterMap_eq_countP {α β : Type*} [DecidableEq β]
    (f : α → Option β) (b : β) (l : List α) :
    (l.filterMap f).count b = l.countP (fun a ↦ f a == some b) := by
  induction l with
  | nil => simp
  | cons a _ ih => cases hfa : f a with
    | none => simp [hfa, ih]
    | some y => by_cases hy : y = b <;> simp [hfa, hy, ih]

private lemma count_filterMap_match {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → Option β) (b : β) (a : α) (h : ∀ x, (f x == some b) = (x == a)) (l : List α) :
    (l.filterMap f).count b = l.count a := by
  rw [count_filterMap_eq_countP, List.count_eq_countP]; congr 1; exact funext h

private lemma take_filterMap_eq_filterMap_take {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (k : ℕ), ∃ k' ≤ l.length, (l.filterMap f).take k = (l.take k').filterMap f
  | [], _ => ⟨0, Nat.le_refl 0, by simp⟩
  | a :: as, k => by
    cases hfa : f a with
    | none =>
      obtain ⟨k', hk', h⟩ := take_filterMap_eq_filterMap_take f as k
      exact ⟨k' + 1, Nat.succ_le_succ hk', by simp [hfa, List.take_succ_cons, h]⟩
    | some _ => cases k with
      | zero => exact ⟨0, Nat.zero_le _, by simp⟩
      | succ k =>
        obtain ⟨k', hk', h⟩ := take_filterMap_eq_filterMap_take f as k
        exact ⟨k' + 1, Nat.succ_le_succ hk', by simp [hfa, List.take_succ_cons, h]⟩

private lemma take_filterMap_is_prefix {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (k : ℕ), ∃ m, (l.take k).filterMap f = (l.filterMap f).take m
  | [], _ | _, 0 => ⟨0, by simp⟩
  | a :: as, k + 1 => by
    obtain ⟨m, hm⟩ := take_filterMap_is_prefix f as k
    cases hfa : f a with
    | none => exact ⟨m, by simp [hfa, List.take_succ_cons, hm]⟩
    | some _ => exact ⟨m + 1, by simp [hfa, List.take_succ_cons, hm]⟩

/-! ### 3-Dimensional Catalan words -/

/-- Letters `{x, y, z}` of a 3-dimensional Catalan word. -/
inductive CatalanLetter : Type
  | x : CatalanLetter | y : CatalanLetter | z : CatalanLetter
  deriving DecidableEq, Repr

instance instFintypeCatalanLetter : Fintype CatalanLetter where
  elems := ⟨[CatalanLetter.x, .y, .z], by decide⟩
  complete c := by cases c <;> simp

/-- Predicate that `w : List CatalanLetter` is a 3-dimensional Catalan word of semilength `n`:
it represents a path from `(0, 0, 0)` to `(n, n, n)` staying in `x ≥ y ≥ z`. -/
def IsCatalanWord3 (n : ℕ) (w : List CatalanLetter) : Prop :=
  w.length = 3 * n ∧ w.count .x = n ∧ w.count .y = n ∧ w.count .z = n ∧
    ∀ k ≤ w.length, (w.take k).count .z ≤ (w.take k).count .y ∧
      (w.take k).count .y ≤ (w.take k).count .x

theorem isCatalanWord3_iff (n : ℕ) (w : List CatalanLetter) :
    IsCatalanWord3 n w ↔
      w.length = 3 * n ∧ w.count .x = n ∧ w.count .y = n ∧ w.count .z = n ∧
        ∀ k ≤ w.length, (w.take k).count .z ≤ (w.take k).count .y ∧
          (w.take k).count .y ≤ (w.take k).count .x := Iff.rfl

instance instDecidablePredIsCatalanWord3 (n : ℕ) : DecidablePred (IsCatalanWord3 n) := fun w ↦
  decidable_of_iff (w.length = 3 * n ∧ w.count .x = n ∧ w.count .y = n ∧ w.count .z = n ∧
      ∀ k : Fin (w.length + 1), (w.take k.1).count .z ≤ (w.take k.1).count .y ∧
        (w.take k.1).count .y ≤ (w.take k.1).count .x)
    (by rw [isCatalanWord3_iff]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦
          ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.isLt)⟩)

/-- Type of 3-dimensional Catalan words of semilength `n`. -/
abbrev CatalanWord3 (n : ℕ) : Type := { w : List CatalanLetter // IsCatalanWord3 n w }

/-- Extensionality for `CatalanWord3 n` in terms of underlying letter lists. -/
@[ext] theorem CatalanWord3.ext {n : ℕ} {w₁ w₂ : CatalanWord3 n} (h : w₁.1 = w₂.1) :
    w₁ = w₂ := Subtype.ext h

instance instFintypeCatalanWord3 (n : ℕ) : Fintype (CatalanWord3 n) :=
  Fintype.ofEquiv { f : Fin (3 * n) → CatalanLetter // IsCatalanWord3 n (List.ofFn f) }
    { toFun := fun f ↦ ⟨List.ofFn f.1, f.2⟩
      invFun := fun w ↦ ⟨fun i ↦ w.1[i.1]'(by
          have h := (isCatalanWord3_iff n w.1).mp w.2; omega), by
        have h : List.ofFn (fun i : Fin (3 * n) ↦ w.1[i.1]'(by
            have h := (isCatalanWord3_iff n w.1).mp w.2; omega)) = w.1 :=
          List.ext_getElem (by have h := (isCatalanWord3_iff n w.1).mp w.2; simp [h.1])
            fun _ _ _ ↦ by simp
        rw [h]; exact w.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun w ↦ Subtype.ext (List.ext_getElem
        (by have h := (isCatalanWord3_iff n w.1).mp w.2; simp [h.1]) fun _ _ _ ↦ by simp) }

/-- Endpoint condition `(x, y, z) = (n, n, n)` for a 3-dimensional Catalan word. -/
theorem IsCatalanWord3.endpoint {n : ℕ} {w : List CatalanLetter} (hw : IsCatalanWord3 n w) :
    w.count .x = n ∧ w.count .y = n ∧ w.count .z = n :=
  let h := (isCatalanWord3_iff n w).mp hw; ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Prefix condition `z ≤ y ≤ x` at every step `k` (including `k ≥ w.length`). -/
theorem IsCatalanWord3.prefix_le {n : ℕ} {w : List CatalanLetter} (hw : IsCatalanWord3 n w)
    (k : ℕ) :
    (w.take k).count .z ≤ (w.take k).count .y ∧ (w.take k).count .y ≤ (w.take k).count .x := by
  have h := (isCatalanWord3_iff n w).mp hw
  by_cases hk : k ≤ w.length
  · exact h.2.2.2.2 k hk
  · rw [List.take_of_length_le (Nat.le_of_not_ge hk), h.2.1, h.2.2.1, h.2.2.2.1]
    exact ⟨le_rfl, le_rfl⟩

/-- Endpoint condition `(x, y, z) = (n, n, n)` on `w : CatalanWord3 n`. -/
theorem CatalanWord3.endpoint {n : ℕ} (w : CatalanWord3 n) :
    w.1.count .x = n ∧ w.1.count .y = n ∧ w.1.count .z = n := IsCatalanWord3.endpoint w.2

/-- Prefix condition `z ≤ y ≤ x` at any prefix length `k` on `w : CatalanWord3 n`. -/
theorem CatalanWord3.prefix_le {n : ℕ} (w : CatalanWord3 n) (k : ℕ) :
    (w.1.take k).count .z ≤ (w.1.take k).count .y ∧
      (w.1.take k).count .y ≤ (w.1.take k).count .x := IsCatalanWord3.prefix_le w.2 k

private def xyStep? : CatalanLetter → Option DyckStep
  | .x => some .U | .y => some .D | .z => none

private def yzStep? : CatalanLetter → Option DyckStep
  | .x => none | .y => some .U | .z => some .D

/-- Projection `D_{xy}(w)` sending `x ↦ U`, `y ↦ D`, and erasing `z`. -/
def subwordXY {n : ℕ} (w : CatalanWord3 n) : DyckPathN n :=
  have hw := (isCatalanWord3_iff n w.1).mp w.2
  have hcU : ∀ l : List CatalanLetter, (l.filterMap xyStep?).count .U = l.count .x :=
    count_filterMap_match xyStep? .U .x fun a ↦ by cases a <;> rfl
  have hcD : ∀ l : List CatalanLetter, (l.filterMap xyStep?).count .D = l.count .y :=
    count_filterMap_match xyStep? .D .y fun a ↦ by cases a <;> rfl
  ⟨⟨w.1.filterMap xyStep?, by rw [hcU, hcD, hw.2.1, hw.2.2.1], fun k ↦ by
      obtain ⟨k', hk', htake⟩ := take_filterMap_eq_filterMap_take xyStep? w.1 k
      rw [htake, hcD, hcU]; exact (hw.2.2.2.2 k' hk').2⟩,
    by change (w.1.filterMap xyStep?).count .U = n; rw [hcU, hw.2.1]⟩

/-- Projection `D_{yz}(w)` sending `y ↦ U`, `z ↦ D`, and erasing `x`. -/
def subwordYZ {n : ℕ} (w : CatalanWord3 n) : DyckPathN n :=
  have hw := (isCatalanWord3_iff n w.1).mp w.2
  have hcU : ∀ l : List CatalanLetter, (l.filterMap yzStep?).count .U = l.count .y :=
    count_filterMap_match yzStep? .U .y fun a ↦ by cases a <;> rfl
  have hcD : ∀ l : List CatalanLetter, (l.filterMap yzStep?).count .D = l.count .z :=
    count_filterMap_match yzStep? .D .z fun a ↦ by cases a <;> rfl
  ⟨⟨w.1.filterMap yzStep?, by rw [hcU, hcD, hw.2.2.1, hw.2.2.2.1], fun k ↦ by
      obtain ⟨k', hk', htake⟩ := take_filterMap_eq_filterMap_take yzStep? w.1 k
      rw [htake, hcD, hcU]; exact (hw.2.2.2.2 k' hk').1⟩,
    by change (w.1.filterMap yzStep?).count .U = n; rw [hcU, hw.2.2.1]⟩

theorem subwordXY_toList {n : ℕ} (w : CatalanWord3 n) :
    (subwordXY w).1.toList =
      w.1.filterMap (fun c ↦ match c with | .x => some .U | .y => some .D | .z => none) := by
  unfold subwordXY; rfl

theorem subwordYZ_toList {n : ℕ} (w : CatalanWord3 n) :
    (subwordYZ w).1.toList =
      w.1.filterMap (fun c ↦ match c with | .x => none | .y => some .U | .z => some .D) := by
  unfold subwordYZ; rfl

/-! ### Splitting on a separator and Dyck step gap counts -/

private def splitOnCore {α : Type*} [DecidableEq α] (sep : α) :
    List α → List α × List (List α)
  | [] => ([], [])
  | a :: rest =>
    let p := splitOnCore sep rest
    if a = sep then ([], p.1 :: p.2) else (a :: p.1, p.2)

private def joinOnCore {α : Type*} (sep : α) (p : List α × List (List α)) : List α :=
  p.1 ++ p.2.foldr (fun q acc ↦ sep :: q ++ acc) []

private lemma length_splitOnCore {α : Type*} [DecidableEq α] (sep : α) (l : List α) :
    (splitOnCore sep l).2.length = l.count sep := by
  induction l with
  | nil => simp [splitOnCore]
  | cons a _ ih => by_cases h : a = sep <;> simp [splitOnCore, h, ih]

private lemma mem_splitOnCore_not_mem {α : Type*} [DecidableEq α] {sep : α} :
    ∀ {l : List α}, sep ∉ (splitOnCore sep l).1 ∧ ∀ b ∈ (splitOnCore sep l).2, sep ∉ b
  | [] => ⟨by simp [splitOnCore], fun _ h ↦ by simp [splitOnCore] at h⟩
  | a :: rest => by
    obtain ⟨h1, h2⟩ := mem_splitOnCore_not_mem (l := rest)
    by_cases ha : a = sep
    · simp only [splitOnCore, ha, ↓reduceIte, List.mem_cons]
      exact ⟨by simp, fun b hb ↦ hb.elim (fun heq ↦ heq ▸ h1) (h2 b)⟩
    · simp only [splitOnCore, ha, ↓reduceIte, List.mem_cons, not_or]; exact ⟨⟨Ne.symm ha, h1⟩, h2⟩

private lemma splitOnCore_of_not_mem {α : Type*} [DecidableEq α] (sep : α) :
    ∀ {b : List α}, sep ∉ b → splitOnCore sep b = (b, [])
  | [], _ => rfl
  | _ :: _, hb => by
    simp only [List.mem_cons, not_or] at hb
    simp [splitOnCore, Ne.symm hb.1, splitOnCore_of_not_mem sep hb.2]

private lemma splitOnCore_append_sep {α : Type*} [DecidableEq α] (sep : α) :
    ∀ {b : List α} (rest : List α), sep ∉ b →
      splitOnCore sep (b ++ sep :: rest) =
        (b, (splitOnCore sep rest).1 :: (splitOnCore sep rest).2)
  | [], _, _ => by simp [splitOnCore]
  | _ :: _, rest, hb => by
    simp only [List.mem_cons, not_or] at hb
    simp [splitOnCore, Ne.symm hb.1, splitOnCore_append_sep sep rest hb.2]

private lemma joinOnCore_splitOnCore {α : Type*} [DecidableEq α] (sep : α) (l : List α) :
    joinOnCore sep (splitOnCore sep l) = l := by
  induction l with
  | nil => simp [splitOnCore, joinOnCore]
  | cons a _ ih =>
    by_cases ha : a = sep
    · subst ha; simpa [splitOnCore, joinOnCore] using ih
    · simpa [splitOnCore, joinOnCore, ha] using ih

private lemma splitOnCore_joinOnCore {α : Type*} [DecidableEq α] (sep : α) :
    ∀ (b : List α) (bs : List (List α)), sep ∉ b → (∀ q ∈ bs, sep ∉ q) →
      splitOnCore sep (joinOnCore sep (b, bs)) = (b, bs)
  | b, [], hb, _ => by simpa [joinOnCore] using splitOnCore_of_not_mem sep hb
  | b, q :: qs, hb, hbs => by
    change splitOnCore sep (b ++ sep :: (q ++ qs.foldr _ [])) = (b, q :: qs)
    rw [splitOnCore_append_sep sep _ hb]
    have ih := splitOnCore_joinOnCore sep q qs (hbs q (by simp)) fun x hx ↦ hbs x (by simp [hx])
    simp only [joinOnCore] at ih; rw [ih]

private lemma filterMap_joinOnCore {α β : Type*} (f : α → Option β) (sep : α) (t : β)
    (hf : f sep = some t) (b : List α) (bs : List (List α)) :
    (joinOnCore sep (b, bs)).filterMap f =
      joinOnCore t (b.filterMap f, bs.map (·.filterMap f)) := by
  simp only [joinOnCore, List.filterMap_append]; congr 1
  induction bs with
  | nil => simp
  | cons _ _ ih =>
    rw [List.foldr_cons, List.cons_append, List.filterMap_cons, hf, List.filterMap_append, ih]
    simp

private lemma filterMap_xy_of_not_y {b : List CatalanLetter} (hb : .y ∉ b) :
    b.filterMap xyStep? = List.replicate (b.count .x) .U := by
  induction b with | nil => simp | cons c _ ih =>
    simp only [List.mem_cons, not_or] at hb
    cases c with
    | y => exact absurd rfl hb.1
    | x => rw [List.filterMap_cons]; simp [xyStep?, ih hb.2, List.replicate_succ]
    | z => rw [List.filterMap_cons]; simp [xyStep?, ih hb.2]

private lemma filterMap_yz_of_not_y {b : List CatalanLetter} (hb : .y ∉ b) :
    b.filterMap yzStep? = List.replicate (b.count .z) .D := by
  induction b with | nil => simp | cons c _ ih =>
    simp only [List.mem_cons, not_or] at hb
    cases c with
    | y => exact absurd rfl hb.1
    | z => rw [List.filterMap_cons]; simp [yzStep?, ih hb.2, List.replicate_succ]
    | x => rw [List.filterMap_cons]; simp [yzStep?, ih hb.2]

private lemma dyck_eq_replicate_of_not_mem {t o : DyckStep} (hne : o ≠ t) {b : List DyckStep}
    (hb : t ∉ b) : b = List.replicate b.length o :=
  List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by cases x <;> cases t <;> cases o <;> simp_all⟩

private lemma countBeforeFirst_append_left (t o : DyckStep) :
    ∀ {p q : List DyckStep}, t ∈ p → countBeforeFirst t o (p ++ q) = countBeforeFirst t o p
  | [], _, hp => by simp at hp
  | s :: rest, q, hp => by
    by_cases hs : s = t
    · simp [countBeforeFirst_cons, hs]
    · have ht : t ∈ rest := (List.mem_cons.mp hp).resolve_left (Ne.symm hs)
      rw [List.cons_append, countBeforeFirst_cons, countBeforeFirst_cons,
        ite_eq_right_iff.mpr (fun hy ↦ absurd hy hs),
        ite_eq_right_iff.mpr (fun hy ↦ absurd hy hs),
        ite_eq_left_iff.mpr (fun hn ↦ absurd (List.mem_append_left q ht) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ht hn), countBeforeFirst_append_left t o ht]

private lemma splitOnCore_fst_length (t o : DyckStep) (hne : o ≠ t) :
    ∀ {l : List DyckStep}, t ∈ l → (splitOnCore t l).1.length = countBeforeFirst t o l
  | [], ht => by simp at ht
  | s :: rest, ht => by
    by_cases hs : s = t
    · simp [splitOnCore, hs, countBeforeFirst_cons]
    · have hso : s = o := by cases s <;> cases t <;> cases o <;> simp_all
      have ht' : t ∈ rest := (List.mem_cons.mp ht).resolve_left (Ne.symm hs)
      rw [splitOnCore, ite_eq_right_iff.mpr (fun hy ↦ absurd hy hs), List.length_cons,
        countBeforeFirst_cons, ite_eq_right_iff.mpr (fun hy ↦ absurd hy hs),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ht' hn), ite_eq_left_iff.mpr (fun hn ↦ absurd hso hn),
        splitOnCore_fst_length t o hne ht', Nat.add_comm]

private lemma splitOnCore_snd_getElem? (t o : DyckStep) (hne : o ≠ t) :
    ∀ {l : List DyckStep} {j : ℕ}, j + 1 < l.count t →
      ((splitOnCore t l).2.map List.length)[j]? = some (countBetweenSteps t o l (j + 1))
  | [], _, hj => by simp at hj
  | s :: rest, j, hj => by
    by_cases hs : s = t
    · simp only [splitOnCore, hs, ↓reduceIte, List.map_cons, countBetweenSteps_cons_succ]
      simp only [hs, List.count_cons_self] at hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, ↓reduceIte]
        exact congrArg some (splitOnCore_fst_length t o hne (List.count_pos_iff.mp (by omega)))
      | succ j =>
        simp only [List.getElem?_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte]
        exact splitOnCore_snd_getElem? t o hne (by omega)
    · simp only [List.count_cons, beq_iff_eq, hs, ↓reduceIte, add_zero] at hj
      simp only [splitOnCore, hs, ↓reduceIte, countBetweenSteps_cons_succ]
      exact splitOnCore_snd_getElem? t o hne hj

private lemma splitOnCore_snd_getLast? (t o : DyckStep) (hne : o ≠ t) :
    ∀ {l : List DyckStep}, t ∈ l →
      ((splitOnCore t l).2.map List.length).getLast? = some (countBeforeFirst t o l.reverse)
  | [], ht => by simp at ht
  | s :: rest, ht => by
    by_cases htr : t ∈ rest
    · have hcbf : countBeforeFirst t o (s :: rest).reverse =
          countBeforeFirst t o rest.reverse := by
        rw [List.reverse_cons]; exact countBeforeFirst_append_left t o (List.mem_reverse.mpr htr)
      have hne2 : (splitOnCore t rest).2 ≠ [] := fun h ↦ by
        have hl := length_splitOnCore t rest; simp only [h, List.length_nil] at hl
        have := List.count_pos_iff.mpr htr; omega
      have ih := splitOnCore_snd_getLast? t o hne htr
      by_cases hs : s = t
      · rw [hcbf]; simp only [splitOnCore, hs, ↓reduceIte, List.map_cons]
        cases h2 : (splitOnCore t rest).2 with
        | nil => exact absurd h2 hne2 | cons _ _ => simpa [h2, List.getLast?_cons_cons] using ih
      · rw [hcbf]; simp only [splitOnCore, hs, ↓reduceIte, ih]
    · have hs : s = t := ((List.mem_cons.mp ht).resolve_right htr).symm
      rw [splitOnCore, ite_eq_left_iff.mpr (fun h ↦ absurd hs h), splitOnCore_of_not_mem t htr,
        List.map_singleton, List.getLast?_singleton, List.reverse_cons]
      have hrev : rest.reverse = List.replicate rest.length o :=
        (dyck_eq_replicate_of_not_mem hne (by simpa using htr)).trans (by simp)
      rw [hrev, countBeforeFirst_replicate_other t o hne _ [s] (by simp [hs]),
        countBeforeFirst_cons, ite_eq_left_iff.mpr (fun h ↦ absurd hs h), add_zero]

private lemma splitOnCore_dyckPath {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    (splitOnCore .D D.1.toList).1.length = countBeforeFirst .D .U D.1.toList ∧
    (∀ j < n - 1, ((splitOnCore .D D.1.toList).2.map List.length)[j]? =
      some (sStep D.1 (j + 1))) ∧
    ((splitOnCore .D D.1.toList).2.map List.length)[n - 1]? = some 0 ∧
    (splitOnCore .U D.1.toList).1.length = 0 ∧
    (∀ j < n - 1, ((splitOnCore .U D.1.toList).2.map List.length)[j]? =
      some (rStep D.1 (j + 1))) ∧
    ((splitOnCore .U D.1.toList).2.map List.length)[n - 1]? =
      some (countBeforeFirst .U .D D.1.toList.reverse) := by
  have hne0 : D.1 ≠ 0 := fun h0 ↦ by have := D.2; rw [h0, DyckWord.semilength_zero] at this; omega
  have hne := DyckWord.toList_ne_nil.mpr hne0
  have hD : D.1.toList.count .D = n := by rw [← D.1.semilength_eq_count_D, D.2]
  have hU : D.1.toList.count .U = n := by rw [D.1.count_U_eq_count_D, hD]
  have hmU : .U ∈ D.1.toList := List.count_pos_iff.mp (by omega)
  have hmD : .D ∈ D.1.toList := List.count_pos_iff.mp (by omega)
  have hcbfD : countBeforeFirst .D .U D.1.toList.reverse = 0 := by
    have hl : D.1.toList.reverse.head? = some .D := by
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, D.1.getLast_eq_D hne]
    cases hr : D.1.toList.reverse with
    | nil => simp [hr] at hl | cons _ _ => simp [hr] at hl; simp [hl, countBeforeFirst_cons]
  have hheadU : countBeforeFirst .U .D D.1.toList = 0 := by
    cases hl : D.1.toList with
    | nil => exact absurd hl hne
    | cons a _ =>
      have ha : a = .U := by have := D.1.head_eq_U hne; simpa [hl] using this
      simp [ha, countBeforeFirst_cons]
  refine ⟨splitOnCore_fst_length .D .U (by decide) hmD, fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_, ?_⟩
  · rw [sStep_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by rw [D.2]; omega⟩ h]
    exact splitOnCore_snd_getElem? .D .U (by decide) (by omega)
  · rw [← hcbfD, ← splitOnCore_snd_getLast? .D .U (by decide) hmD, List.getLast?_eq_getElem?,
      List.length_map, length_splitOnCore, hD]
  · rw [splitOnCore_fst_length .U .D (by decide) hmU, hheadU]
  · rw [rStep_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by rw [D.2]; omega⟩ h]
    exact splitOnCore_snd_getElem? .U .D (by decide) (by omega)
  · rw [← splitOnCore_snd_getLast? .U .D (by decide) hmU, List.getLast?_eq_getElem?,
      List.length_map, length_splitOnCore, hU]

/-! ### Reconstructing `CatalanWord3` and equivalence with binary interleaving vectors -/

private lemma length_eq_counts_catalanLetter (l : List CatalanLetter) :
    l.length = l.count .x + l.count .y + l.count .z := by
  induction l with | nil => simp | cons c _ ih => cases c <;> simp [ih] <;> omega

private lemma isCatalanWord3_of_filterMap {n : ℕ} {D : DyckPathN n} {w : List CatalanLetter}
    (hxy : w.filterMap xyStep? = D.1.toList) (hyz : w.filterMap yzStep? = D.1.toList) :
    IsCatalanWord3 n w := by
  have hU : D.1.toList.count .U = n := by
    rw [D.1.count_U_eq_count_D, ← D.1.semilength_eq_count_D, D.2]
  have hD : D.1.toList.count .D = n := by rw [← D.1.semilength_eq_count_D, D.2]
  have hcxyU : ∀ l : List CatalanLetter, (l.filterMap xyStep?).count .U = l.count .x :=
    count_filterMap_match xyStep? .U .x fun a ↦ by cases a <;> rfl
  have hcxyD : ∀ l : List CatalanLetter, (l.filterMap xyStep?).count .D = l.count .y :=
    count_filterMap_match xyStep? .D .y fun a ↦ by cases a <;> rfl
  have hcyzU : ∀ l : List CatalanLetter, (l.filterMap yzStep?).count .U = l.count .y :=
    count_filterMap_match yzStep? .U .y fun a ↦ by cases a <;> rfl
  have hcyzD : ∀ l : List CatalanLetter, (l.filterMap yzStep?).count .D = l.count .z :=
    count_filterMap_match yzStep? .D .z fun a ↦ by cases a <;> rfl
  have hx : w.count .x = n := by rw [← hcxyU, hxy, hU]
  have hy : w.count .y = n := by rw [← hcxyD, hxy, hD]
  have hz : w.count .z = n := by rw [← hcyzD, hyz, hD]
  refine (isCatalanWord3_iff n w).mpr ⟨?_, hx, hy, hz, fun k _ ↦ ⟨?_, ?_⟩⟩
  · rw [length_eq_counts_catalanLetter, hx, hy, hz]; omega
  · obtain ⟨m, hm⟩ := take_filterMap_is_prefix yzStep? w k
    rw [← hcyzD, ← hcyzU, hm, hyz]; exact D.1.count_D_le_count_U m
  · obtain ⟨m, hm⟩ := take_filterMap_is_prefix xyStep? w k
    rw [← hcxyD, ← hcxyU, hm, hxy]; exact D.1.count_D_le_count_U m

private lemma eq_replicate_of_not_y {b : List CatalanLetter} (hy : .y ∉ b) :
    (b.count .z = 0 → b = List.replicate (b.count .x) .x) ∧
      (b.count .x = 0 → b = List.replicate (b.count .z) .z) := by
  induction b with | nil => simp | cons c _ ih =>
    simp only [List.mem_cons, not_or] at hy; have ih' := ih hy.2
    cases c with
    | y => exact absurd rfl hy.1
    | x => exact ⟨fun h ↦ by
        rw [List.count_cons_self, List.replicate_succ, ← ih'.1 (by simpa using h)],
        fun h ↦ by simp at h⟩
    | z => exact ⟨fun h ↦ by simp at h, fun h ↦ by
        rw [List.count_cons_self, List.replicate_succ, ← ih'.2 (by simpa using h)]⟩

private lemma count_map_cond (v : List Bool) :
    (v.map (fun b ↦ if b then CatalanLetter.z else .x)).count .x = v.count false ∧
      (v.map (fun b ↦ if b then CatalanLetter.z else .x)).count .z = v.count true ∧
      v.length = v.count true + v.count false := by
  induction v with | nil => simp | cons b _ ih => cases b <;> simp [ih] <;> omega

private abbrev BoolSlice (D : DyckWord) (i : ℕ) : Type :=
  { v : List Bool // v.length = rStep D i + sStep D i ∧ v.count true = rStep D i }

private def blocksOfBoolVecs {n : ℕ} (D : DyckPathN n)
    (f : ∀ i : Fin (n - 1), BoolSlice D.1 (i.1 + 1)) :
    List CatalanLetter × List (List CatalanLetter) :=
  (List.replicate (countBeforeFirst .D .U D.1.toList) .x,
    List.ofFn (fun i : Fin (n - 1) ↦ (f i).1.map (fun b ↦ if b then .z else .x)) ++
      [List.replicate (countBeforeFirst .U .D D.1.toList.reverse) .z])

private lemma blocksOfBoolVecs_spec {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (f : ∀ i : Fin (n - 1), BoolSlice D.1 (i.1 + 1)) :
    (blocksOfBoolVecs D f).2.length = n ∧
      .y ∉ (blocksOfBoolVecs D f).1 ∧ (∀ b ∈ (blocksOfBoolVecs D f).2, .y ∉ b) := by
  refine ⟨by simp [blocksOfBoolVecs]; omega, by simp [blocksOfBoolVecs, List.mem_replicate], ?_⟩
  intro b hb; simp only [blocksOfBoolVecs, List.mem_append, List.mem_ofFn, List.mem_singleton] at hb
  rcases hb with ⟨i, rfl⟩ | rfl
  · simp only [List.mem_map]; rintro ⟨x, _, hx⟩; cases x <;> simp at hx
  · simp [List.mem_replicate]

private lemma blocksOfBoolVecs_getElem_mid {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (f : ∀ i : Fin (n - 1), BoolSlice D.1 (i.1 + 1)) (j : ℕ) (hj : j < n - 1) :
    (blocksOfBoolVecs D f).2[j]'(by rw [(blocksOfBoolVecs_spec hn D f).1]; omega) =
      (f ⟨j, hj⟩).1.map (fun b ↦ if b then .z else .x) := by
  simp [blocksOfBoolVecs, List.getElem_append_left, hj]

private lemma blocksOfBoolVecs_getElem_last {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (f : ∀ i : Fin (n - 1), BoolSlice D.1 (i.1 + 1)) :
    (blocksOfBoolVecs D f).2[n - 1]'(by rw [(blocksOfBoolVecs_spec hn D f).1]; omega) =
      List.replicate (countBeforeFirst .U .D D.1.toList.reverse) .z := by
  have hl : (List.ofFn fun i : Fin (n - 1) ↦
      (f i).1.map (fun b ↦ if b then CatalanLetter.z else .x)).length ≤ n - 1 := by simp
  exact (List.getElem_append_right hl).trans (by simp)

private lemma list_eq_of_getElem?_nat {n : ℕ} {l₁ l₂ : List ℕ} (h1 : l₁.length = n)
    (h2 : l₂.length = n) (hm : ∀ j < n - 1, ∃ a, l₁[j]? = some a ∧ l₂[j]? = some a)
    (hl : ∃ a, l₁[n - 1]? = some a ∧ l₂[n - 1]? = some a) : l₁ = l₂ := by
  refine List.ext_getElem (h1.trans h2.symm) fun k hk1 hk2 ↦ Option.some.inj ?_
  rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk2]; rw [h1] at hk1
  rcases lt_or_eq_of_le (Nat.le_pred_of_lt hk1) with hlt | rfl
  · obtain ⟨_, ha1, ha2⟩ := hm k hlt; exact ha1.trans ha2.symm
  · obtain ⟨_, ha1, ha2⟩ := hl; exact ha1.trans ha2.symm

private lemma blocksOfBoolVecs_count_eq {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (f : ∀ i : Fin (n - 1), BoolSlice D.1 (i.1 + 1)) :
    (blocksOfBoolVecs D f).1.count .x = (splitOnCore .D D.1.toList).1.length ∧
      (blocksOfBoolVecs D f).2.map (·.count .x) = (splitOnCore .D D.1.toList).2.map List.length ∧
      (blocksOfBoolVecs D f).1.count .z = (splitOnCore .U D.1.toList).1.length ∧
      (blocksOfBoolVecs D f).2.map (·.count .z) =
        (splitOnCore .U D.1.toList).2.map List.length := by
  have ⟨hd0, hdm, hdn, hu0, hum, hun⟩ := splitOnCore_dyckPath hn D
  have hD : D.1.toList.count .D = n := by rw [← D.1.semilength_eq_count_D, D.2]
  have hU : D.1.toList.count .U = n := by rw [D.1.count_U_eq_count_D, hD]
  have hlen := (blocksOfBoolVecs_spec hn D f).1
  refine ⟨by simp [blocksOfBoolVecs, hd0], ?_,
      by simp [blocksOfBoolVecs, hu0, List.count_replicate], ?_⟩
  · refine list_eq_of_getElem?_nat (by simp [hlen]) (by simp [length_splitOnCore, hD])
      (fun j hj ↦ ⟨sStep D.1 (j + 1), ?_, hdm j hj⟩) ⟨0, ?_, hdn⟩
    · have hj_lt : j < (blocksOfBoolVecs D f).2.length := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt, Option.map_some,
        blocksOfBoolVecs_getElem_mid hn D f j hj, (count_map_cond _).1]
      have hlen_v := (count_map_cond (f ⟨j, hj⟩).1).2.2
      have hvf := (f ⟨j, hj⟩).2; dsimp only at hvf
      rw [show (f ⟨j, hj⟩).1.count false = sStep D.1 (j + 1) by omega]
    · rw [List.getElem?_map,
        List.getElem?_eq_getElem (by omega : n - 1 < (blocksOfBoolVecs D f).2.length),
        Option.map_some, blocksOfBoolVecs_getElem_last hn D f, List.count_replicate]
      simp [show (CatalanLetter.z == CatalanLetter.x) = false from rfl]
  · refine list_eq_of_getElem?_nat (by simp [hlen]) (by simp [length_splitOnCore, hU])
      (fun j hj ↦ ⟨rStep D.1 (j + 1), ?_, hum j hj⟩)
      ⟨countBeforeFirst .U .D D.1.toList.reverse, ?_, hun⟩
    · have hj_lt : j < (blocksOfBoolVecs D f).2.length := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt, Option.map_some,
        blocksOfBoolVecs_getElem_mid hn D f j hj, (count_map_cond _).2.1, (f ⟨j, hj⟩).2.2]
    · rw [List.getElem?_map,
        List.getElem?_eq_getElem (by omega : n - 1 < (blocksOfBoolVecs D f).2.length),
        Option.map_some, blocksOfBoolVecs_getElem_last hn D f, List.count_replicate]; simp

private lemma splitOnCore_dyck_of_filterMap {f : CatalanLetter → Option DyckStep} {t o : DyckStep}
    {a : CatalanLetter} {w : List CatalanLetter} {l : List DyckStep} (hne : o ≠ t)
    (hf : f .y = some t)
    (hblk : ∀ b : List CatalanLetter, .y ∉ b → b.filterMap f = List.replicate (b.count a) o)
    (heq : w.filterMap f = l) :
    (splitOnCore .y w).1.count a = (splitOnCore t l).1.length ∧
      (splitOnCore .y w).2.map (·.count a) = (splitOnCore t l).2.map List.length := by
  have ⟨hy1, hy2⟩ := mem_splitOnCore_not_mem (sep := CatalanLetter.y) (l := w)
  have h' : (joinOnCore .y (splitOnCore .y w)).filterMap f = l := by rwa [joinOnCore_splitOnCore]
  rw [filterMap_joinOnCore f .y t hf, hblk _ hy1,
    List.map_congr_left fun b hb ↦ hblk b (hy2 b hb)] at h'
  have hs := congrArg (splitOnCore t) h'
  rw [splitOnCore_joinOnCore t _ _ (by simp [hne.symm]) fun _ hm ↦ by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm; simp [hne.symm]] at hs
  refine ⟨by simpa using congrArg (List.length ∘ Prod.fst) hs, ?_⟩
  simpa [List.map_map, Function.comp_def] using congrArg (List.map List.length ∘ Prod.snd) hs

private lemma filterMap_joinOnCore_eq_of_counts {f : CatalanLetter → Option DyckStep}
    {t o : DyckStep} {a : CatalanLetter} (hne : o ≠ t) (hf : f .y = some t)
    (hblk : ∀ b : List CatalanLetter, .y ∉ b → b.filterMap f = List.replicate (b.count a) o)
    {p : List CatalanLetter × List (List CatalanLetter)} {l : List DyckStep}
    (hp1 : .y ∉ p.1) (hp2 : ∀ b ∈ p.2, .y ∉ b)
    (hc1 : p.1.count a = (splitOnCore t l).1.length)
    (hc2 : p.2.map (·.count a) = (splitOnCore t l).2.map List.length) :
    (joinOnCore .y p).filterMap f = l := by
  rw [filterMap_joinOnCore f .y t hf, hblk _ hp1,
    List.map_congr_left fun b hb ↦ hblk b (hp2 b hb)]
  have ⟨hl1, hl2⟩ := mem_splitOnCore_not_mem (sep := t) (l := l)
  have hr1 : List.replicate (p.1.count a) o = (splitOnCore t l).1 := by
    rw [hc1, ← dyck_eq_replicate_of_not_mem hne hl1]
  have hr2 : p.2.map (fun b ↦ List.replicate (b.count a) o) = (splitOnCore t l).2 := by
    have hm : p.2.map (fun b ↦ List.replicate (b.count a) o) =
        (p.2.map (·.count a)).map (List.replicate · o) := by simp [List.map_map, Function.comp_def]
    rw [hm, hc2, List.map_map]
    exact (List.map_congr_left fun b hb ↦
      (dyck_eq_replicate_of_not_mem hne (hl2 b hb)).symm).trans (List.map_id _)
  rw [hr1, hr2, joinOnCore_splitOnCore]

private lemma splitAtY_counts_of_subwords {n : ℕ} {D : DyckPathN n}
    {C : CatalanWord3 n} (hxy : subwordXY C = D) (hyz : subwordYZ C = D) :
    (splitOnCore .y C.1).1.count .x = (splitOnCore .D D.1.toList).1.length ∧
      (splitOnCore .y C.1).2.map (·.count .x) =
        (splitOnCore .D D.1.toList).2.map List.length ∧
      (splitOnCore .y C.1).1.count .z = (splitOnCore .U D.1.toList).1.length ∧
      (splitOnCore .y C.1).2.map (·.count .z) =
        (splitOnCore .U D.1.toList).2.map List.length := by
  have h1 := splitOnCore_dyck_of_filterMap (by decide : DyckStep.U ≠ .D) rfl
    (fun _ hb ↦ filterMap_xy_of_not_y hb)
    (show C.1.filterMap xyStep? = D.1.toList from
      (subwordXY_toList C).symm.trans (congrArg (fun P : DyckPathN n ↦ P.1.toList) hxy))
  have h2 := splitOnCore_dyck_of_filterMap (by decide : DyckStep.D ≠ .U) rfl
    (fun _ hb ↦ filterMap_yz_of_not_y hb)
    (show C.1.filterMap yzStep? = D.1.toList from
      (subwordYZ_toList C).symm.trans (congrArg (fun P : DyckPathN n ↦ P.1.toList) hyz))
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private def splitBlocksToVec {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (C : { C : CatalanWord3 n // subwordXY C = D ∧ subwordYZ C = D })
    (i : Fin (n - 1)) : BoolSlice D.1 (i.1 + 1) :=
  let bs := (splitOnCore .y C.1.1).2
  have hlen_bs : bs.length = n := by
    simp [bs, length_splitOnCore, (CatalanWord3.endpoint C.1).2.1]
  have hi_lt : i.1 < bs.length := by rw [hlen_bs]; omega
  let b := bs[i.1]'hi_lt
  have ⟨_, hmx, _, hmz⟩ := splitAtY_counts_of_subwords C.2.1 C.2.2
  have ⟨_, hdm, _, _, hum, _⟩ := splitOnCore_dyckPath hn D
  have hbx : b.count .x = sStep D.1 (i.1 + 1) := Option.some.inj <| by
    have h1 : (bs.map (·.count .x))[i.1]? = some (b.count .x) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hi_lt]; rfl
    rw [hmx] at h1; exact h1.symm.trans (hdm i.1 i.isLt)
  have hbz : b.count .z = rStep D.1 (i.1 + 1) := Option.some.inj <| by
    have h1 : (bs.map (·.count .z))[i.1]? = some (b.count .z) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hi_lt]; rfl
    rw [hmz] at h1; exact h1.symm.trans (hum i.1 i.isLt)
  ⟨b.map (· == .z), by
    have hlen := length_eq_counts_catalanLetter b
    have hy0 : b.count .y = 0 :=
      List.count_eq_zero.mpr (mem_splitOnCore_not_mem.2 b (List.getElem_mem hi_lt))
    rw [List.length_map]; omega, by
    rw [List.count_eq_countP, List.countP_map]
    have hp : (fun x ↦ x == true) ∘ (fun a ↦ a == CatalanLetter.z) = (· == .z) := by
      funext a; simp
    rw [hp, ← List.count_eq_countP, hbz]⟩

/-- Explicit bijection between 3-dimensional Catalan words `C` with `D_{xy}(C) = D_{yz}(C) = D`
and families of binary interleaving words of length `r_i(D) + s_i(D)` with `r_i(D)` `true`s for
`1 ≤ i ≤ n - 1`. -/
def catalanWord3SubwordEquiv (n : ℕ) (D : DyckPathN n) :
    { C : CatalanWord3 n // subwordXY C = D ∧ subwordYZ C = D } ≃
      ∀ i : Fin (n - 1),
        { v : List Bool //
          v.length = rStep D.1 (i.1 + 1) + sStep D.1 (i.1 + 1) ∧
          v.count true = rStep D.1 (i.1 + 1) } :=
  if hn : 1 ≤ n then
    { toFun := splitBlocksToVec hn D
      invFun := fun f ↦
        let w := joinOnCore .y (blocksOfBoolVecs D f)
        have ⟨_, hy1, hy2⟩ := blocksOfBoolVecs_spec hn D f
        have ⟨hx1, hx2, hz1, hz2⟩ := blocksOfBoolVecs_count_eq hn D f
        have hxy_list := filterMap_joinOnCore_eq_of_counts (by decide : DyckStep.U ≠ .D) rfl
          (fun _ hb ↦ filterMap_xy_of_not_y hb) hy1 hy2 hx1 hx2
        have hyz_list := filterMap_joinOnCore_eq_of_counts (by decide : DyckStep.D ≠ .U) rfl
          (fun _ hb ↦ filterMap_yz_of_not_y hb) hy1 hy2 hz1 hz2
        ⟨⟨w, isCatalanWord3_of_filterMap hxy_list hyz_list⟩,
          DyckPathN.ext (by rw [subwordXY_toList]; exact hxy_list),
          DyckPathN.ext (by rw [subwordYZ_toList]; exact hyz_list)⟩
      left_inv := fun C ↦ Subtype.ext <| CatalanWord3.ext <| by
        set p := splitOnCore .y C.1.1
        have hlen_p : p.2.length = n := by
          simp [p, length_splitOnCore, (CatalanWord3.endpoint C.1).2.1]
        have ⟨hy1, hy2⟩ := mem_splitOnCore_not_mem (sep := CatalanLetter.y) (l := C.1.1)
        have ⟨hmx1, hmx2, hmz1, hmz2⟩ := splitAtY_counts_of_subwords C.2.1 C.2.2
        have ⟨hd0, _, hdn, hu0, _, hun⟩ := splitOnCore_dyckPath hn D
        have hcnt : ∀ (k : ℕ) (hk : k < p.2.length) (c : CatalanLetter) (m : ℕ),
            (p.2.map (·.count c))[k]? = some m → p.2[k].count c = m := fun k hk c m hm ↦ by
          rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
            Option.some.injEq] at hm
          exact hm
        have hf1 : (blocksOfBoolVecs D (splitBlocksToVec hn D C)).1 = p.1 := by
          change List.replicate (countBeforeFirst .D .U D.1.toList) .x = p.1
          rw [← hd0, ← hmx1]
          exact ((eq_replicate_of_not_y hy1).1 (by rw [hmz1, hu0])).symm
        have hf2 : (blocksOfBoolVecs D (splitBlocksToVec hn D C)).2 = p.2 :=
          List.ext_getElem (by rw [(blocksOfBoolVecs_spec hn D _).1, hlen_p]) fun k hk1 hk2 ↦ by
            rw [(blocksOfBoolVecs_spec hn D _).1] at hk1
            rcases lt_or_eq_of_le (show k ≤ n - 1 by omega) with hk_lt | rfl
            · rw [blocksOfBoolVecs_getElem_mid hn D _ k hk_lt]
              dsimp only [splitBlocksToVec]; rw [List.map_map]
              have hb_not := hy2 _ (List.getElem_mem hk2)
              exact (List.map_congr_left fun c hc ↦ by
                cases c <;> [rfl; exact absurd hc hb_not; rfl]).trans (List.map_id _)
            · rw [blocksOfBoolVecs_getElem_last hn D _,
                ← hcnt (n - 1) hk2 .z (countBeforeFirst .U .D D.1.toList.reverse)
                  (by rw [hmz2]; exact hun)]
              exact ((eq_replicate_of_not_y (hy2 _ (List.getElem_mem hk2))).2
                (hcnt (n - 1) hk2 .x 0 (by rw [hmx2]; exact hdn))).symm
        change joinOnCore .y (blocksOfBoolVecs D (splitBlocksToVec hn D C)) = C.1.1
        rw [show blocksOfBoolVecs D (splitBlocksToVec hn D C) = p from Prod.ext hf1 hf2]
        exact joinOnCore_splitOnCore .y C.1.1
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext <| by
        have ⟨_, hy1, hy2⟩ := blocksOfBoolVecs_spec hn D f
        have hsplit := splitOnCore_joinOnCore .y (blocksOfBoolVecs D f).1 (blocksOfBoolVecs D f).2
          hy1 hy2
        have hget : (splitOnCore .y (joinOnCore .y (blocksOfBoolVecs D f))).2[i.1]'(by
              rw [congrArg Prod.snd hsplit, (blocksOfBoolVecs_spec hn D f).1]; omega) =
            (f i).1.map (fun b ↦ if b then .z else .x) :=
          (List.getElem_of_eq (congrArg Prod.snd hsplit) _).trans
            (blocksOfBoolVecs_getElem_mid hn D f i.1 i.isLt)
        dsimp only [splitBlocksToVec]; rw [hget, List.map_map]
        have hid : ((fun c ↦ c == CatalanLetter.z) ∘ (fun b ↦ if b then .z else .x)) = id := by
          funext b; cases b <;> rfl
        rw [hid, List.map_id] }
  else
    have hn0 : n = 0 := by omega
    { toFun := fun _ i ↦ Fin.elim0 ⟨i.1, by omega⟩
      invFun := fun _ ↦
        have h0 : IsCatalanWord3 n [] := hn0 ▸ (by decide : IsCatalanWord3 0 [])
        have hnil : D.1.toList = [] := List.length_eq_zero_iff.mp (by
          have := D.1.two_mul_semilength_eq_length; have := D.2.trans hn0; omega)
        ⟨⟨[], h0⟩, DyckPathN.ext (by rw [subwordXY_toList]; simpa using hnil.symm),
          DyckPathN.ext (by rw [subwordYZ_toList]; simpa using hnil.symm)⟩
      left_inv := fun C ↦ Subtype.ext <| CatalanWord3.ext <| by
        have hl := (isCatalanWord3_iff n C.1.1).mp C.1.2
        exact (List.length_eq_zero_iff.mp (hl.1.trans (by simp [hn0]))).symm
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 ⟨i.1, by omega⟩ }

private lemma card_filter_univ_eq_count_true :
    ∀ (m : ℕ) (l : List Bool) (hl : l.length = m),
      (Finset.univ.filter (fun j : Fin m ↦ l[j.1]'(hl ▸ j.isLt) = true)).card = l.count true
  | 0, [], _ => by simp
  | 0, _ :: _, hl | _ + 1, [], hl => by simp at hl
  | m + 1, b :: bs, hl => by
    have hm : bs.length = m := by simpa using hl
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.count_cons, beq_iff_eq]
    rw [← Finset.card_filter, card_filter_univ_eq_count_true m bs hm]
    cases b <;> simp [Nat.add_comm]

private def boolListCountEquivPowersetCard (m r : ℕ) :
    { v : List Bool // v.length = m ∧ v.count true = r } ≃
      ↥((Finset.univ : Finset (Fin m)).powersetCard r) where
  toFun v :=
    ⟨Finset.univ.filter (fun j : Fin m ↦ v.1[j.1]'(by rw [v.2.1]; exact j.isLt) = true),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [card_filter_univ_eq_count_true m v.1 v.2.1, v.2.2]⟩⟩
  invFun s :=
    let v := List.ofFn (fun j : Fin m ↦ decide (j ∈ s.1))
    ⟨v, List.length_ofFn, by
      rw [← card_filter_univ_eq_count_true m v List.length_ofFn]
      refine Eq.trans ?_ (Finset.mem_powersetCard.mp s.2).2; congr 1; ext j; simp [v]⟩
  left_inv v := Subtype.ext <| List.ext_getElem (by simp [v.2.1]) fun _ _ _ ↦ by
    simp [Finset.mem_filter]
  right_inv s := Subtype.ext <| Finset.ext fun _ ↦ by simp

/-- For every `D : DyckPathN n`, the number of 3-dimensional Catalan words `C` with
`D_{xy}(C) = D_{yz}(C) = D` equals `L(D)`. -/
theorem card_catalanWord3_subword_eq_lStat (n : ℕ) (D : DyckPathN n) :
    Fintype.card { C : CatalanWord3 n // subwordXY C = D ∧ subwordYZ C = D } = lStat D.1 := by
  let e := (catalanWord3SubwordEquiv n D).trans (Equiv.piCongrRight fun i : Fin (n - 1) ↦
    boolListCountEquivPowersetCard (rStep D.1 (i.1 + 1) + sStep D.1 (i.1 + 1))
      (rStep D.1 (i.1 + 1)))
  rw [Fintype.card_congr e, Fintype.card_pi, lStat_def, D.2]
  have hfac : ∀ i : Fin (n - 1),
      Fintype.card ↥((Finset.univ : Finset (Fin (rStep D.1 (i.1 + 1) +
          sStep D.1 (i.1 + 1)))).powersetCard (rStep D.1 (i.1 + 1))) =
        (rStep D.1 (i.1 + 1) + sStep D.1 (i.1 + 1)).choose (rStep D.1 (i.1 + 1)) := fun i ↦ by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  simp_rw [hfac]
  refine Finset.prod_bij (fun i _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_Icc] at hk; exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- Total number of 3-dimensional Catalan words `C` of semilength `n` with `D_{xy}(C) = D_{yz}(C)`
equals `∑ D : DyckPathN n, L(D)`. -/
theorem card_catalanWord3_subwordXY_eq_subwordYZ (n : ℕ) :
    Fintype.card { C : CatalanWord3 n // subwordXY C = subwordYZ C } =
      ∑ D : DyckPathN n, lStat D.1 := by
  let e : { C : CatalanWord3 n // subwordXY C = subwordYZ C } ≃
      Σ D : DyckPathN n, { C : CatalanWord3 n // subwordXY C = D ∧ subwordYZ C = D } :=
    { toFun := fun C ↦ ⟨subwordXY C.1, C.1, rfl, C.2.symm⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.1.trans p.2.2.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨D, C, h1, h2⟩ ↦ by subst h1; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun D _ ↦ card_catalanWord3_subword_eq_lStat n D

/-! ### Concrete examples and figures from Sections 1–2 -/

private def mkDyckPathN (n : ℕ) (l : List DyckStep) (hlen : l.length = 2 * n)
    (heq : l.count .U = l.count .D)
    (hpre : ∀ i : Fin (l.length + 1), (l.take i.1).count .D ≤ (l.take i.1).count .U) :
    DyckPathN n :=
  let D : DyckWord := ⟨l, heq, fun i ↦ by
    by_cases hi : i ≤ l.length
    · exact hpre ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [List.take_of_length_le (Nat.le_of_not_ge hi), heq]⟩
  ⟨D, by
    have h2 := D.two_mul_semilength_eq_length; change 2 * D.semilength = l.length at h2; omega⟩

private lemma eval_rStep_eq {n : ℕ} (D : DyckPathN n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n) :
    rStep D.1 k = countBetweenSteps .U .D D.1.toList k := by
  rw [rStep_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk1, by rw [D.2]; exact hk2⟩ h]

private lemma eval_sStep_eq {n : ℕ} (D : DyckPathN n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n) :
    sStep D.1 k = countBetweenSteps .D .U D.1.toList k := by
  rw [sStep_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk1, by rw [D.2]; exact hk2⟩ h]

/-- Verification of the `n = 4` projection example `C = xxyxyzzxyyzz`. -/
theorem subword_example_n4 :
    ∃ C : CatalanWord3 4,
      C.1 = [.x, .x, .y, .x, .y, .z, .z, .x, .y, .y, .z, .z] ∧
      (subwordXY C).1.toList = [.U, .U, .D, .U, .D, .U, .D, .D] ∧
      (subwordYZ C).1.toList = [.U, .U, .D, .D, .U, .U, .D, .D] :=
  ⟨⟨[.x, .x, .y, .x, .y, .z, .z, .x, .y, .y, .z, .z], by decide⟩,
    rfl, by rw [subwordXY_toList]; rfl, by rw [subwordYZ_toList]; rfl⟩

/-- Complete enumeration of `CatalanWord3 2` and the 3 words with `D_{xy}(C) = D_{yz}(C)`. -/
theorem card_catalanWord3_two :
    Fintype.card (CatalanWord3 2) = 5 ∧
      Fintype.card { C : CatalanWord3 2 // subwordXY C = subwordYZ C } = 3 := by
  constructor
  · let w1 : CatalanWord3 2 := ⟨[.x, .x, .y, .y, .z, .z], by decide⟩
    let w2 : CatalanWord3 2 := ⟨[.x, .x, .y, .z, .y, .z], by decide⟩
    let w3 : CatalanWord3 2 := ⟨[.x, .y, .x, .y, .z, .z], by decide⟩
    let w4 : CatalanWord3 2 := ⟨[.x, .y, .x, .z, .y, .z], by decide⟩
    let w5 : CatalanWord3 2 := ⟨[.x, .y, .z, .x, .y, .z], by decide⟩
    have huniv : ({w1, w2, w3, w4, w5} : Finset (CatalanWord3 2)) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun ⟨l, hw⟩ ↦ ?_
      have hl := ((isCatalanWord3_iff 2 l).mp hw).1
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hl
      have h1 := hw.prefix_le 1; have h2 := hw.prefix_le 2; have h3 := hw.prefix_le 3
      have h4 := hw.prefix_le 4; have h5 := hw.prefix_le 5; have he := hw.endpoint
      simp only [List.take_succ_cons, List.take_zero, List.count_cons,
        List.count_nil] at h1 h2 h3 h4 h5 he
      cases a <;> simp at h1
      cases b <;> simp at h2
      all_goals cases c <;> simp at h3 he
      all_goals cases d <;> simp at h4 he
      all_goals cases e <;> simp at h5 he
      all_goals cases f <;> simp at he
      all_goals simp [w1, w2, w3, w4, w5]
    rw [← Finset.card_univ, ← huniv]; decide
  · rw [card_catalanWord3_subwordXY_eq_subwordYZ]
    let d1 : DyckPathN 2 := mkDyckPathN 2 [.U, .U, .D, .D] rfl rfl (by decide)
    let d2 : DyckPathN 2 := mkDyckPathN 2 [.U, .D, .U, .D] rfl rfl (by decide)
    have hne : d1 ≠ d2 := by decide
    have huniv : (Finset.univ : Finset (DyckPathN 2)) = {d1, d2} :=
      (Finset.eq_univ_of_card {d1, d2}
        ((Finset.card_pair hne).trans catalan_two.symm |>.trans (card_dyckPathN 2).symm)).symm
    have hev : ∀ (d : DyckPathN 2) (l : List DyckStep) (_ : d.1.toList = l),
        lStat d.1 = (countBetweenSteps .U .D l 1 + countBetweenSteps .D .U l 1).choose
          (countBetweenSteps .U .D l 1) := fun d l hl ↦ by
      rw [lStat_def, d.2, show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.prod_singleton,
        eval_rStep_eq d 1 (by decide) (by decide), eval_sStep_eq d 1 (by decide) (by decide), hl]
    rw [huniv, Finset.sum_pair hne, hev d1 [.U, .U, .D, .D] rfl, hev d2 [.U, .D, .U, .D] rfl]
    simp [countBetweenSteps_cons_succ, countBeforeFirst_cons]

/-- Verification of the 5 Catalan words of semilength `n = 2` and which 3 satisfy
`subwordXY = subwordYZ`. -/
theorem catalanWord3_two_examples :
    let w1 : CatalanWord3 2 := ⟨[.x, .x, .y, .y, .z, .z], by decide⟩
    let w2 : CatalanWord3 2 := ⟨[.x, .x, .y, .z, .y, .z], by decide⟩
    let w3 : CatalanWord3 2 := ⟨[.x, .y, .x, .y, .z, .z], by decide⟩
    let w4 : CatalanWord3 2 := ⟨[.x, .y, .x, .z, .y, .z], by decide⟩
    let w5 : CatalanWord3 2 := ⟨[.x, .y, .z, .x, .y, .z], by decide⟩
    subwordXY w1 = subwordYZ w1 ∧ subwordXY w2 ≠ subwordYZ w2 ∧
      subwordXY w3 ≠ subwordYZ w3 ∧ subwordXY w4 = subwordYZ w4 ∧
      subwordXY w5 = subwordYZ w5 := by
  refine ⟨DyckPathN.ext ?_, fun h ↦ ?_, fun h ↦ ?_, DyckPathN.ext ?_, DyckPathN.ext ?_⟩
  · simp [subwordXY_toList, subwordYZ_toList]
  · have h' := congrArg (fun P : DyckPathN 2 ↦ P.1.toList) h
    rw [subwordXY_toList, subwordYZ_toList] at h'; simp at h'
  · have h' := congrArg (fun P : DyckPathN 2 ↦ P.1.toList) h
    rw [subwordXY_toList, subwordYZ_toList] at h'; simp at h'
  · simp [subwordXY_toList, subwordYZ_toList]
  · simp [subwordXY_toList, subwordYZ_toList]

/-- All 5 Dyck paths in `DyckPathN 3` have `L(D) = 1, 1, 3, 3, 4`, summing to `12`. -/
theorem figure_catWord_lStat_and_total :
    (∀ d : DyckPathN 3, d.1.toList = [.U, .U, .U, .D, .D, .D] → lStat d.1 = 1) ∧
    (∀ d : DyckPathN 3, d.1.toList = [.U, .U, .D, .U, .D, .D] → lStat d.1 = 1) ∧
    (∀ d : DyckPathN 3, d.1.toList = [.U, .U, .D, .D, .U, .D] → lStat d.1 = 3) ∧
    (∀ d : DyckPathN 3, d.1.toList = [.U, .D, .U, .U, .D, .D] → lStat d.1 = 3) ∧
    (∀ d : DyckPathN 3, d.1.toList = [.U, .D, .U, .D, .U, .D] → lStat d.1 = 4) ∧
    Fintype.card { C : CatalanWord3 3 // subwordXY C = subwordYZ C } = 12 := by
  have hev : ∀ (d : DyckPathN 3) (l : List DyckStep) (_ : d.1.toList = l),
      lStat d.1 = (countBetweenSteps .U .D l 1 + countBetweenSteps .D .U l 1).choose
        (countBetweenSteps .U .D l 1) *
        (countBetweenSteps .U .D l 2 + countBetweenSteps .D .U l 2).choose
          (countBetweenSteps .U .D l 2) := fun d l hl ↦ by
    rw [lStat_def, d.2, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      eval_rStep_eq d 1 (by decide) (by decide), eval_sStep_eq d 1 (by decide) (by decide),
      eval_rStep_eq d 2 (by decide) (by decide), eval_sStep_eq d 2 (by decide) (by decide), hl]
  refine ⟨fun d h ↦ ?_, fun d h ↦ ?_, fun d h ↦ ?_, fun d h ↦ ?_, fun d h ↦ ?_, ?_⟩
  · rw [hev d _ h]; simp [countBetweenSteps_cons_succ, countBeforeFirst_cons]
  · rw [hev d _ h]; simp [countBetweenSteps_cons_succ, countBeforeFirst_cons]
  · rw [hev d _ h]; simp [countBetweenSteps_cons_succ, countBeforeFirst_cons]
  · rw [hev d _ h]; simp [countBetweenSteps_cons_succ, countBeforeFirst_cons]
  · rw [hev d _ h]; simp [countBetweenSteps_cons_succ, countBeforeFirst_cons]
  · let d1 : DyckPathN 3 := mkDyckPathN 3 [.U, .U, .U, .D, .D, .D] rfl rfl (by decide)
    let d2 : DyckPathN 3 := mkDyckPathN 3 [.U, .U, .D, .U, .D, .D] rfl rfl (by decide)
    let d3 : DyckPathN 3 := mkDyckPathN 3 [.U, .U, .D, .D, .U, .D] rfl rfl (by decide)
    let d4 : DyckPathN 3 := mkDyckPathN 3 [.U, .D, .U, .U, .D, .D] rfl rfl (by decide)
    let d5 : DyckPathN 3 := mkDyckPathN 3 [.U, .D, .U, .D, .U, .D] rfl rfl (by decide)
    have hS : ({d1, d2, d3, d4, d5} : Finset (DyckPathN 3)).card = 5 := by decide
    have huniv : (Finset.univ : Finset (DyckPathN 3)) = {d1, d2, d3, d4, d5} :=
      (Finset.eq_univ_of_card {d1, d2, d3, d4, d5}
        (hS.trans catalan_three.symm |>.trans (card_dyckPathN 3).symm)).symm
    have hd : d1 ∉ ({d2, d3, d4, d5} : Finset _) ∧ d2 ∉ ({d3, d4, d5} : Finset _) ∧
        d3 ∉ ({d4, d5} : Finset _) ∧ d4 ≠ d5 := by decide
    rw [card_catalanWord3_subwordXY_eq_subwordYZ, huniv, Finset.sum_insert hd.1,
      Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2.1, Finset.sum_pair hd.2.2.2,
      hev d1 [.U, .U, .U, .D, .D, .D] rfl, hev d2 [.U, .U, .D, .U, .D, .D] rfl,
      hev d3 [.U, .U, .D, .D, .U, .D] rfl, hev d4 [.U, .D, .U, .U, .D, .D] rfl,
      hev d5 [.U, .D, .U, .D, .U, .D] rfl]
    simp [countBetweenSteps_cons_succ, countBeforeFirst_cons]

/-- Explicit 3-dimensional Catalan words of semilength `3` satisfying `subwordXY = subwordYZ`. -/
theorem figure_catWord_words :
    let check (l : List CatalanLetter) (d : List DyckStep) :=
      ∃ C : CatalanWord3 3, C.1 = l ∧ (subwordXY C).1.toList = d ∧ (subwordYZ C).1.toList = d
    check [.x, .x, .x, .y, .y, .y, .z, .z, .z] [.U, .U, .U, .D, .D, .D] ∧
    check [.x, .x, .y, .x, .y, .z, .y, .z, .z] [.U, .U, .D, .U, .D, .D] ∧
    check [.x, .x, .y, .y, .z, .z, .x, .y, .z] [.U, .U, .D, .D, .U, .D] ∧
    check [.x, .x, .y, .y, .z, .x, .z, .y, .z] [.U, .U, .D, .D, .U, .D] ∧
    check [.x, .x, .y, .y, .x, .z, .z, .y, .z] [.U, .U, .D, .D, .U, .D] ∧
    check [.x, .y, .z, .x, .x, .y, .y, .z, .z] [.U, .D, .U, .U, .D, .D] ∧
    check [.x, .y, .x, .z, .x, .y, .y, .z, .z] [.U, .D, .U, .U, .D, .D] ∧
    check [.x, .y, .x, .x, .z, .y, .y, .z, .z] [.U, .D, .U, .U, .D, .D] ∧
    check [.x, .y, .z, .x, .y, .z, .x, .y, .z] [.U, .D, .U, .D, .U, .D] ∧
    check [.x, .y, .z, .x, .y, .x, .z, .y, .z] [.U, .D, .U, .D, .U, .D] ∧
    check [.x, .y, .x, .z, .y, .z, .x, .y, .z] [.U, .D, .U, .D, .U, .D] ∧
    check [.x, .y, .x, .z, .y, .x, .z, .y, .z] [.U, .D, .U, .D, .U, .D] := by
  repeat' apply And.intro
  all_goals exact ⟨⟨_, by decide⟩, rfl,
    by rw [subwordXY_toList]; rfl, by rw [subwordYZ_toList]; rfl⟩

/-- For `D = uudduuduuudduuududdudduuuddddd` (`n = 15`), verifies `ascentSeq D`, `descentSeq D`,
`rStep`/`sStep` arrays, `lStat D = 24`, and `M^*_D = h*uduuduh*ddhh`. -/
theorem example_RSEx :
    let l : List DyckStep :=
      [.U, .U, .D, .D, .U, .U, .D, .U, .U, .U, .D, .D, .U, .U, .U,
       .D, .U, .D, .D, .U, .D, .D, .U, .U, .U, .D, .D, .D, .D, .D]
    ∃ D : DyckPathN 15, D.1.toList = l ∧
      ascentSeq D.1 = [2, 4, 7, 10, 11, 12, 15] ∧
      descentSeq D.1 = [2, 3, 5, 6, 8, 10, 15] ∧
      (List.range 14).map (fun i ↦ rStep D.1 (i + 1)) =
        [0, 2, 0, 1, 0, 0, 2, 0, 0, 1, 2, 2, 0, 0] ∧
      (List.range 14).map (fun i ↦ sStep D.1 (i + 1)) =
        [0, 2, 3, 0, 3, 1, 0, 1, 0, 3, 0, 0, 0, 0] ∧
      lStat D.1 = 24 ∧
      (starMotzkinOfDyck (by decide : 1 ≤ 15) D).1 =
        ([.level, .star, .up, .down, .up, .up, .down, .up,
         .level, .star, .down, .down, .level, .level] : List StarMotzkinStep) := by
  intro l
  let D : DyckPathN 15 := mkDyckPathN 15 l rfl rfl (by decide)
  let bs : List (ℕ × ℕ) := [(2, 2), (2, 1), (3, 2), (3, 1), (1, 2), (1, 2), (3, 5)]
  have hbs_eq : ofBlocks bs = D.1.toList := by
    simp [bs, ofBlocks_cons, ofBlocks_nil, D, mkDyckPathN, l]
  have hblocks : dyckBlocks D.1.toList = bs := by
    rw [← hbs_eq]; exact dyckBlocks_ofBlocks bs (by decide)
  have hasc : ascentSeq D.1 = [2, 4, 7, 10, 11, 12, 15] := by
    rw [ascentSeq_eq_prefixSums, hblocks]; simp [bs, prefixSums_cons, prefixSums_nil]
  have hdes : descentSeq D.1 = [2, 3, 5, 6, 8, 10, 15] := by
    rw [descentSeq_eq_prefixSums, hblocks]; simp [bs, prefixSums_cons, prefixSums_nil]
  have hr0 : ∀ (a b : List ℕ), a = ascentSeq D.1 → b = descentSeq D.1 →
      ∀ (ha : 1 < a.length) (_ : 0 < b.length),
        rStep D.1 (a[0]'(by omega)) = b[0]'(by omega) := by
    rintro _ _ rfl rfl ha _; exact rStep_eq_sub_of_mem_ascentSeq ha
  have hrS : ∀ (a b : List ℕ), a = ascentSeq D.1 → b = descentSeq D.1 →
      ∀ j (ha : j + 2 < a.length) (hb : j + 1 < b.length),
        rStep D.1 (a[j + 1]'(by omega)) = b[j + 1]'(by omega) - b[j]'(by omega) := by
    rintro _ _ rfl rfl j ha _; exact rStep_eq_sub_of_mem_ascentSeq ha
  have hsc : ∀ (a b : List ℕ), a = ascentSeq D.1 → b = descentSeq D.1 →
      ∀ i (hb : i + 1 < b.length) (ha : i + 1 < a.length),
        sStep D.1 (b[i]'(by omega)) = a[i + 1]'(by omega) - a[i]'(by omega) := by
    rintro _ _ rfl rfl i hb _; exact sStep_eq_sub_of_mem_descentSeq hb
  let rArr : List ℕ := [0, 2, 0, 1, 0, 0, 2, 0, 0, 1, 2, 2, 0, 0]
  let sArr : List ℕ := [0, 2, 3, 0, 3, 1, 0, 1, 0, 3, 0, 0, 0, 0]
  let mArr : List StarMotzkinStep :=
    [.level, .star, .up, .down, .up, .up, .down, .up, .level, .star, .down, .down, .level, .level]
  have hr : ∀ i : Fin 14, rStep D.1 (i.1 + 1) = rArr[i.1] := fun i ↦ by
    fin_cases i; all_goals first
      | (rw [rStep_eq_zero_of_not_mem_ascentSeq (by rw [hasc]; decide)]; rfl)
      | exact hr0 _ _ hasc.symm hdes.symm (by decide) (by decide)
      | exact hrS _ _ hasc.symm hdes.symm 0 (by decide) (by decide)
      | exact hrS _ _ hasc.symm hdes.symm 1 (by decide) (by decide)
      | exact hrS _ _ hasc.symm hdes.symm 2 (by decide) (by decide)
      | exact hrS _ _ hasc.symm hdes.symm 3 (by decide) (by decide)
      | exact hrS _ _ hasc.symm hdes.symm 4 (by decide) (by decide)
  have hs : ∀ i : Fin 14, sStep D.1 (i.1 + 1) = sArr[i.1] := fun i ↦ by
    fin_cases i; all_goals first
      | (rw [sStep_eq_zero_of_not_mem_descentSeq (by rw [hdes]; decide)]; rfl)
      | exact hsc _ _ hasc.symm hdes.symm 0 (by decide) (by decide)
      | exact hsc _ _ hasc.symm hdes.symm 1 (by decide) (by decide)
      | exact hsc _ _ hasc.symm hdes.symm 2 (by decide) (by decide)
      | exact hsc _ _ hasc.symm hdes.symm 3 (by decide) (by decide)
      | exact hsc _ _ hasc.symm hdes.symm 4 (by decide) (by decide)
      | exact hsc _ _ hasc.symm hdes.symm 5 (by decide) (by decide)
  refine ⟨D, rfl, hasc, hdes, ?_, ?_, ?_, ?_⟩
  · exact List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.length_map, List.length_range] at hi; simpa using hr ⟨i, hi⟩
  · exact List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.length_map, List.length_range] at hi; simpa using hs ⟨i, hi⟩
  · rw [lStat_def, D.2]
    have hprod : (∏ k ∈ Finset.Icc 1 (15 - 1), (rStep D.1 k + sStep D.1 k).choose (rStep D.1 k)) =
        ∏ i : Fin 14, (rArr[i.1] + sArr[i.1]).choose rArr[i.1] :=
      (Finset.prod_bij (fun i _ ↦ i.1 + 1) (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨k - 1, by simp at hk; omega⟩, Finset.mem_univ _, by simp at hk ⊢; omega⟩)
        (fun i _ ↦ by rw [hr i, hs i])).symm
    rw [hprod]; decide
  · refine List.ext_getElem (by simp [(starMotzkinOfDyck (by decide : 1 ≤ 15) D).2.1])
      fun j hj _ ↦ ?_
    rw [starMotzkinOfDyck_getElem (by decide : 1 ≤ 15) D j hj]
    have hj14 : j < 14 := by rwa [(starMotzkinOfDyck (by decide : 1 ≤ 15) D).2.1] at hj
    rw [hr ⟨j, hj14⟩, hs ⟨j, hj14⟩]
    have hm : ∀ k : Fin 14, (if 0 < rArr[k.1] then
        (if 0 < sArr[k.1] then StarMotzkinStep.star else .down)
        else (if 0 < sArr[k.1] then .up else .level)) = mArr[k.1] := by decide
    exact hm ⟨j, hj14⟩

end Papers.arxiv_2205_09686
