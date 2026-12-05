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
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.StarBijection

/-!
# Word Operations, Maximal Motzkin Prefixes, and Return Characterizations

Position-by-occurrence word operations (`nthIndex`, `insertAt`, `insertBeforeNth`,
`insertAfterNth`, `deleteAtNth`), Motzkin-list preservation under block insertion/deletion and
`(u, d)` insertion/deletion, maximal Motzkin prefixes (`maxMotzkinPrefixLen`), and
characterizations of Dyck path returns via `starMotzkinOfDyck`.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:439–508, 710–873`: occurrence-indexed insertions/deletions and maximal Motzkin
  subpaths (`maxMotzkinPrefixLen`).
- `main.tex:453, 467, 499–503`: characterization of Dyck path returns via $M^*_D$.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Position-by-occurrence operations on lists -/

/-- 0-indexed position of the `m`-th element (0-indexed) satisfying `p` in `w`, or `none`. -/
def nthIndex {α : Type*} (p : α → Bool) : List α → ℕ → Option ℕ
  | [], _ => none
  | a :: as, m =>
    if p a then if m = 0 then some 0 else (nthIndex p as (m - 1)).map (· + 1)
    else (nthIndex p as m).map (· + 1)

@[simp] theorem nthIndex_nil {α : Type*} (p : α → Bool) (m : ℕ) :
    nthIndex p [] m = none := by unfold nthIndex; rfl

theorem nthIndex_cons {α : Type*} (p : α → Bool) (a : α) (as : List α) (m : ℕ) :
    nthIndex p (a :: as) m =
      if p a then if m = 0 then some 0 else (nthIndex p as (m - 1)).map (· + 1)
      else (nthIndex p as m).map (· + 1) := by conv_lhs => unfold nthIndex

theorem nthIndex_eq_some_iff {α : Type*} (p : α → Bool) :
    ∀ (w : List α) (m idx : ℕ),
      nthIndex p w m = some idx ↔
        ∃ h : idx < w.length, p (w[idx]'h) = true ∧ (w.take idx).countP p = m
  | [], _, _ => by simp
  | a :: as, m, 0 => by
    rw [nthIndex_cons]; by_cases hpa : p a = true
    · cases m <;> simp [hpa]
    · simp [Bool.eq_false_iff.mpr hpa]
  | a :: as, m, j + 1 => by
    rw [nthIndex_cons]; by_cases hpa : p a = true
    · cases m with
      | zero => simp [hpa, List.take_succ_cons]
      | succ m => simpa [hpa, List.take_succ_cons] using nthIndex_eq_some_iff p as m j
    · simpa [Bool.eq_false_iff.mpr hpa, List.take_succ_cons] using nthIndex_eq_some_iff p as m j

theorem nthIndex_eq_none_iff {α : Type*} (p : α → Bool) :
    ∀ (w : List α) (m : ℕ), nthIndex p w m = none ↔ w.countP p ≤ m
  | [], _ => by simp
  | a :: as, m => by
    rw [nthIndex_cons, List.countP_cons]; by_cases hpa : p a = true
    · cases m <;> simp [hpa, nthIndex_eq_none_iff]
    · simp [Bool.eq_false_iff.mpr hpa, nthIndex_eq_none_iff]

theorem nthIndex_lt_length {α : Type*} {p : α → Bool} {w : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) : idx < w.length := ((nthIndex_eq_some_iff p w m idx).mp h).1

theorem getElem_of_nthIndex {α : Type*} {p : α → Bool} {w : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) : p (w[idx]'(nthIndex_lt_length h)) = true :=
  ((nthIndex_eq_some_iff p w m idx).mp h).2.1

theorem countP_take_of_nthIndex {α : Type*} {p : α → Bool} {w : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) : (w.take idx).countP p = m :=
  ((nthIndex_eq_some_iff p w m idx).mp h).2.2

theorem eq_take_getElem_drop_of_nthIndex {α : Type*} {p : α → Bool} {w : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) :
    w = w.take idx ++ [w[idx]'(nthIndex_lt_length h)] ++ w.drop (idx + 1) := by
  have hlt := nthIndex_lt_length h
  calc w = w.take idx ++ w.drop idx := (List.take_append_drop idx w).symm
    _ = w.take idx ++ (w[idx]'hlt :: w.drop (idx + 1)) := by rw [List.drop_eq_getElem_cons hlt]
    _ = w.take idx ++ [w[idx]'hlt] ++ w.drop (idx + 1) := by simp

theorem nthIndex_lt_of_lt {α : Type*} {p : α → Bool} {w : List α} {m₁ m₂ i₁ i₂ : ℕ}
    (h₁ : nthIndex p w m₁ = some i₁) (h₂ : nthIndex p w m₂ = some i₂) (hm : m₁ < m₂) :
    i₁ < i₂ := by
  by_contra hle; have hi : i₂ ≤ i₁ := Nat.le_of_not_lt hle
  have hcnt1 := countP_take_of_nthIndex h₁; have hcnt2 := countP_take_of_nthIndex h₂
  have hsp := congrArg (List.countP p) (by
    nth_rw 1 [show w.take i₂ = (w.take i₁).take i₂ by rw [List.take_take, min_eq_left hi]]
    exact List.take_append_drop i₂ (w.take i₁) : w.take i₂ ++ (w.take i₁).drop i₂ = w.take i₁)
  rw [List.countP_append] at hsp; omega

private lemma pairwise_lt_eq_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).mpr (by simp)
  | x :: _, [], _, _, h => by simpa using (h x).mp (by simp)
  | x :: xs, y :: ys, h1, h2, h => by
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp h1
    obtain ⟨hy_lt, hys⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with rfl | hmem
      · rfl
      · rcases List.mem_cons.mp ((h y).mpr (by simp)) with rfl | hmem'
        · rfl
        · have := hy_lt x hmem; have := hx_lt y hmem'; omega
    subst hxy; congr 1; refine pairwise_lt_eq_of_mem_iff hxs hys fun z ↦ ?_
    have hz := h z; simp only [List.mem_cons] at hz
    exact ⟨fun hzx ↦ (hz.mp (Or.inr hzx)).resolve_left (ne_of_gt (hx_lt z hzx)),
      fun hzy ↦ (hz.mpr (Or.inr hzy)).resolve_left (ne_of_gt (hy_lt z hzy))⟩

private lemma length_filter_lt_getElem {L : List ℕ} (hpw : L.Pairwise (· < ·))
    {m : ℕ} (hm : m < L.length) : (L.filter (· < L[m])).length = m := by
  induction L generalizing m with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp hpw
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, Nat.lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_eq_nil_iff.mpr] <;>
        [simp; exact fun y hy ↦ by simp only [decide_eq_true_eq, not_lt]; exact (hx_lt y hy).le]
    | succ m =>
      have hm' : m < xs.length := by simpa using hm
      simp [hx_lt _ (List.getElem_mem hm'), ih hxs hm']

theorem nthIndex_eq_positionsWhere (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (m : ℕ) : nthIndex p w m = (positionsWhere p w 0)[m]? := by
  have hlen : (positionsWhere p w 0).length = w.countP p := length_positionsWhere p w 0
  by_cases hm : m < w.countP p
  · have hm' : m < (positionsWhere p w 0).length := hlen ▸ hm
    set idx := (positionsWhere p w 0)[m]'hm'
    rw [List.getElem?_eq_getElem hm', nthIndex_eq_some_iff]
    have hmem := (mem_positionsWhere_iff p w 0 idx).mp (List.getElem_mem hm')
    rw [Nat.sub_zero] at hmem
    cases hopt : w[idx]? with
    | none => simp [hopt] at hmem
    | some a =>
      have hlt : idx < w.length := (List.getElem?_eq_some_iff.mp hopt).1
      have hpa : p (w[idx]'hlt) = true := by
        have ha : w[idx]'hlt = a := Option.some.inj ((List.getElem?_eq_some_iff.mp hopt).2 ▸ rfl)
        simpa [hopt, ha] using hmem.2
      have hcnt : (w.take idx).countP p = m := by
        rw [← length_positionsWhere p (w.take idx) 0, positionsWhere_take_eq_filter, zero_add]
        exact length_filter_lt_getElem (pairwise_lt_positionsWhere p w 0).1 hm'
      exact ⟨hlt, hpa, hcnt⟩
  · have hle : w.countP p ≤ m := Nat.le_of_not_lt hm
    rw [(nthIndex_eq_none_iff p w m).mpr hle, List.getElem?_eq_none (hlen ▸ hle)]

theorem starIndices_eq_positionsWhere (w : List StarMotzkinStep) :
    starIndices w = positionsWhere (· == .star) w 0 := by
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices w)
    (pairwise_lt_positionsWhere (· == .star) w 0).1 fun k ↦ ?_
  rw [mem_starIndices_iff, mem_positionsWhere_iff]; cases w[k]? <;> simp

theorem nthIndex_star_eq_starIndices (w : List StarMotzkinStep) (m : ℕ) :
    nthIndex (· == .star) w m = (starIndices w)[m]? := by
  rw [starIndices_eq_positionsWhere, nthIndex_eq_positionsWhere]

/-- Insert `ins` into `w` at 0-indexed position `idx`. -/
def insertAt {α : Type*} (w : List α) (idx : ℕ) (ins : List α) : List α :=
  w.take idx ++ ins ++ w.drop idx

theorem insertAt_def {α : Type*} (w : List α) (idx : ℕ) (ins : List α) :
    insertAt w idx ins = w.take idx ++ ins ++ w.drop idx := by unfold insertAt; rfl

@[simp] theorem length_insertAt {α : Type*} (w : List α) (idx : ℕ) (ins : List α) :
    (insertAt w idx ins).length = w.length + ins.length := by
  rw [insertAt_def, List.length_append, List.length_append]
  have h := congrArg List.length (List.take_append_drop idx w); rw [List.length_append] at h; omega

theorem countP_insertAt {α : Type*} (p : α → Bool) (w : List α) (idx : ℕ) (ins : List α) :
    (insertAt w idx ins).countP p = w.countP p + ins.countP p := by
  rw [insertAt_def, List.countP_append, List.countP_append]
  have h := congrArg (List.countP p) (List.take_append_drop idx w)
  rw [List.countP_append] at h; omega

theorem count_insertAt {α : Type*} [BEq α]
    (a : α) (w : List α) (idx : ℕ) (ins : List α) :
    (insertAt w idx ins).count a = w.count a + ins.count a := by
  simp only [List.count_eq_countP, countP_insertAt]

@[simp] theorem insertAt_zero {α : Type*} (w ins : List α) :
    insertAt w 0 ins = ins ++ w := by simp [insertAt_def]

theorem insertAt_of_length_le {α : Type*} {w ins : List α} {idx : ℕ} (h : w.length ≤ idx) :
    insertAt w idx ins = w ++ ins := by
  simp [insertAt_def, List.take_of_length_le h, List.drop_of_length_le h]

/-- Insert `ins` immediately before the `m`-th (0-indexed) occurrence of `p`, or at the end. -/
def insertBeforeNth {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) (ins : List α) : List α :=
  match nthIndex p w m with | some idx => insertAt w idx ins | none => w ++ ins

theorem insertBeforeNth_def {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) (ins : List α) :
    insertBeforeNth p w m ins =
      match nthIndex p w m with | some idx => insertAt w idx ins | none => w ++ ins := by
  unfold insertBeforeNth; rfl

theorem insertBeforeNth_of_nthIndex {α : Type*} {p : α → Bool} {w ins : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) : insertBeforeNth p w m ins = insertAt w idx ins := by
  rw [insertBeforeNth_def, h]

theorem insertBeforeNth_of_none {α : Type*} {p : α → Bool} {w ins : List α} {m : ℕ}
    (h : nthIndex p w m = none) : insertBeforeNth p w m ins = w ++ ins := by
  rw [insertBeforeNth_def, h]

@[simp] theorem length_insertBeforeNth {α : Type*} (p : α → Bool) (w : List α) (m : ℕ)
    (ins : List α) : (insertBeforeNth p w m ins).length = w.length + ins.length := by
  rw [insertBeforeNth_def]; cases nthIndex p w m <;> simp

theorem countP_insertBeforeNth {α : Type*} (p q : α → Bool) (w : List α) (m : ℕ)
    (ins : List α) : (insertBeforeNth p w m ins).countP q = w.countP q + ins.countP q := by
  rw [insertBeforeNth_def]; cases nthIndex p w m <;> simp [countP_insertAt, List.countP_append]

theorem count_insertBeforeNth {α : Type*} [BEq α]
    (p : α → Bool) (a : α) (w : List α) (m : ℕ) (ins : List α) :
    (insertBeforeNth p w m ins).count a = w.count a + ins.count a := by
  simp only [List.count_eq_countP, countP_insertBeforeNth]

/-- Insert `ins` at start if `m = 0`, else after the `(m - 1)`-th (0-indexed) `p` (or at end). -/
def insertAfterNth {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) (ins : List α) : List α :=
  match m with
  | 0 => ins ++ w
  | k + 1 => match nthIndex p w k with | some idx => insertAt w (idx + 1) ins | none => w ++ ins

theorem insertAfterNth_def {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) (ins : List α) :
    insertAfterNth p w m ins =
      match m with
      | 0 => ins ++ w
      | k + 1 =>
        match nthIndex p w k with | some idx => insertAt w (idx + 1) ins | none => w ++ ins := by
  unfold insertAfterNth; rfl

@[simp] theorem insertAfterNth_zero {α : Type*} (p : α → Bool) (w ins : List α) :
    insertAfterNth p w 0 ins = ins ++ w := by rw [insertAfterNth_def]

theorem insertAfterNth_succ_of_nthIndex {α : Type*} {p : α → Bool} {w ins : List α}
    {k idx : ℕ} (h : nthIndex p w k = some idx) :
    insertAfterNth p w (k + 1) ins = insertAt w (idx + 1) ins := by
  rw [insertAfterNth_def]; dsimp only; rw [h]

theorem insertAfterNth_succ_of_none {α : Type*} {p : α → Bool} {w ins : List α} {k : ℕ}
    (h : nthIndex p w k = none) : insertAfterNth p w (k + 1) ins = w ++ ins := by
  rw [insertAfterNth_def]; dsimp only; rw [h]

@[simp] theorem length_insertAfterNth {α : Type*} (p : α → Bool) (w : List α) (m : ℕ)
    (ins : List α) : (insertAfterNth p w m ins).length = w.length + ins.length := by
  cases m with
  | zero => simp [Nat.add_comm]
  | succ k => cases h : nthIndex p w k with
    | some _ => rw [insertAfterNth_succ_of_nthIndex h, length_insertAt]
    | none => rw [insertAfterNth_succ_of_none h, List.length_append]

theorem countP_insertAfterNth {α : Type*} (p q : α → Bool) (w : List α) (m : ℕ) (ins : List α) :
    (insertAfterNth p w m ins).countP q = w.countP q + ins.countP q := by
  cases m with
  | zero => simp [List.countP_append, Nat.add_comm]
  | succ k => cases h : nthIndex p w k with
    | some _ => rw [insertAfterNth_succ_of_nthIndex h, countP_insertAt]
    | none => rw [insertAfterNth_succ_of_none h, List.countP_append]

theorem count_insertAfterNth {α : Type*} [BEq α]
    (p : α → Bool) (a : α) (w : List α) (m : ℕ) (ins : List α) :
    (insertAfterNth p w m ins).count a = w.count a + ins.count a := by
  simp only [List.count_eq_countP, countP_insertAfterNth]

/-- Delete the `m`-th (0-indexed) element satisfying `p` from `w` if present. -/
def deleteAtNth {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) : List α :=
  match nthIndex p w m with | some idx => w.take idx ++ w.drop (idx + 1) | none => w

theorem deleteAtNth_def {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) :
    deleteAtNth p w m =
      match nthIndex p w m with | some idx => w.take idx ++ w.drop (idx + 1) | none => w := by
  unfold deleteAtNth; rfl

theorem deleteAtNth_of_nthIndex {α : Type*} {p : α → Bool} {w : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) : deleteAtNth p w m = w.take idx ++ w.drop (idx + 1) := by
  rw [deleteAtNth_def, h]

theorem deleteAtNth_of_none {α : Type*} {p : α → Bool} {w : List α} {m : ℕ}
    (h : nthIndex p w m = none) : deleteAtNth p w m = w := by rw [deleteAtNth_def, h]

theorem length_deleteAtNth_of_nthIndex {α : Type*} {p : α → Bool} {w : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) : (deleteAtNth p w m).length + 1 = w.length := by
  rw [deleteAtNth_of_nthIndex h]
  have hsp := congrArg List.length (eq_take_getElem_drop_of_nthIndex h)
  simp only [List.length_append, List.length_singleton] at hsp ⊢; omega

theorem countP_deleteAtNth_of_nthIndex {α : Type*} (q : α → Bool) {p : α → Bool} {w : List α}
    {m idx : ℕ} (h : nthIndex p w m = some idx) :
    (deleteAtNth p w m).countP q + (if q (w[idx]'(nthIndex_lt_length h)) then 1 else 0) =
      w.countP q := by
  rw [deleteAtNth_of_nthIndex h]
  have hsp := congrArg (List.countP q) (eq_take_getElem_drop_of_nthIndex h)
  simp only [List.countP_append, List.countP_singleton] at hsp ⊢; omega

theorem count_deleteAtNth_of_nthIndex {α : Type*} [BEq α]
    (a : α) {p : α → Bool} {w : List α} {m idx : ℕ} (h : nthIndex p w m = some idx) :
    (deleteAtNth p w m).count a + (if w[idx]'(nthIndex_lt_length h) == a then 1 else 0) =
      w.count a := by
  simpa only [List.count_eq_countP] using countP_deleteAtNth_of_nthIndex (· == a) h

theorem insertAt_deleteAtNth {α : Type*} {p : α → Bool} {w : List α} {m idx : ℕ}
    (h : nthIndex p w m = some idx) :
    insertAt (deleteAtNth p w m) idx [w[idx]'(nthIndex_lt_length h)] = w := by
  have ht : (w.take idx).length = idx := List.length_take_of_le (nthIndex_lt_length h).le
  rw [deleteAtNth_of_nthIndex h, insertAt_def, List.take_append_of_le_length ht.symm.le,
    List.take_take, min_self, List.drop_append_of_le_length ht.symm.le,
    List.drop_of_length_le ht.le, List.nil_append]
  exact (eq_take_getElem_drop_of_nthIndex h).symm

theorem nthIndex_insertAt_singleton {α : Type*} {p : α → Bool} {w : List α} {idx m : ℕ}
    {a : α} (hp : p a = true) (hidx : idx ≤ w.length) (hcnt : (w.take idx).countP p = m) :
    nthIndex p (insertAt w idx [a]) m = some idx := by
  rw [nthIndex_eq_some_iff]
  have hlt : idx < (insertAt w idx [a]).length := by rw [length_insertAt]; simp; omega
  have hlen : (w.take idx).length = idx := List.length_take_of_le hidx
  have hget : (insertAt w idx [a])[idx]'hlt = a := by
    simp only [insertAt_def, List.append_assoc]; rw [List.getElem_append_right (by omega)]
    simp [hlen]
  exact ⟨hlt, by rw [hget, hp], by
    rw [insertAt_def, List.append_assoc, List.take_left' hlen, hcnt]⟩

theorem deleteAtNth_insertAt {α : Type*} {p : α → Bool} {w : List α} {idx m : ℕ} {a : α}
    (hp : p a = true) (hidx : idx ≤ w.length) (hcnt : (w.take idx).countP p = m) :
    deleteAtNth p (insertAt w idx [a]) m = w := by
  have hlen : (w.take idx).length = idx := List.length_take_of_le hidx
  rw [deleteAtNth_of_nthIndex (nthIndex_insertAt_singleton hp hidx hcnt), insertAt_def,
    List.append_assoc, List.take_left' hlen, List.drop_append,
    List.drop_of_length_le (by omega), List.nil_append]
  simp [hlen]

theorem nthIndex_insertBeforeNth_singleton {α : Type*} {p : α → Bool} {w : List α} {m : ℕ}
    {a : α} (hp : p a = true) (hm : m ≤ w.countP p) :
    nthIndex p (insertBeforeNth p w m [a]) m =
      some (match nthIndex p w m with | some idx => idx | none => w.length) := by
  cases h : nthIndex p w m with
  | some idx =>
    rw [insertBeforeNth_of_nthIndex h]
    exact nthIndex_insertAt_singleton hp (nthIndex_lt_length h).le (countP_take_of_nthIndex h)
  | none =>
    rw [insertBeforeNth_of_none h, ← insertAt_of_length_le le_rfl]
    have hle := (nthIndex_eq_none_iff p w m).mp h
    exact nthIndex_insertAt_singleton hp le_rfl (by rw [List.take_length]; omega)

theorem deleteAtNth_insertBeforeNth_singleton {α : Type*} {p : α → Bool} {w : List α} {m : ℕ}
    {a : α} (hp : p a = true) (hm : m ≤ w.countP p) :
    deleteAtNth p (insertBeforeNth p w m [a]) m = w := by
  cases h : nthIndex p w m with
  | some idx =>
    rw [insertBeforeNth_of_nthIndex h]
    exact deleteAtNth_insertAt hp (nthIndex_lt_length h).le (countP_take_of_nthIndex h)
  | none =>
    rw [insertBeforeNth_of_none h, ← insertAt_of_length_le le_rfl]
    have hle := (nthIndex_eq_none_iff p w m).mp h
    exact deleteAtNth_insertAt hp le_rfl (by rw [List.take_length]; omega)

private lemma countP_take_succ_of_nthIndex {α : Type*} {p : α → Bool} {w : List α}
    {k idx : ℕ} (h : nthIndex p w k = some idx) : (w.take (idx + 1)).countP p = k + 1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length h), Option.toList_some,
    List.countP_append, List.countP_singleton, countP_take_of_nthIndex h, getElem_of_nthIndex h]
  simp

theorem nthIndex_insertAfterNth_singleton {α : Type*} {p : α → Bool} {w : List α} {m : ℕ}
    {a : α} (hp : p a = true) (hm : m ≤ w.countP p) :
    nthIndex p (insertAfterNth p w m [a]) m =
      some (match m with
        | 0 => 0
        | k + 1 => match nthIndex p w k with | some idx => idx + 1 | none => w.length) := by
  cases m with
  | zero => exact nthIndex_insertAt_singleton hp (Nat.zero_le _) (by simp)
  | succ k => cases h : nthIndex p w k with
    | some idx =>
      rw [insertAfterNth_succ_of_nthIndex h, nthIndex_insertAt_singleton hp
        (nthIndex_lt_length h) (countP_take_succ_of_nthIndex h)]; simp [h]
    | none => exact absurd ((nthIndex_eq_none_iff p w k).mp h) (by omega)

theorem deleteAtNth_insertAfterNth_singleton {α : Type*} {p : α → Bool} {w : List α} {m : ℕ}
    {a : α} (hp : p a = true) (hm : m ≤ w.countP p) :
    deleteAtNth p (insertAfterNth p w m [a]) m = w := by
  cases m with
  | zero => exact deleteAtNth_insertAt hp (Nat.zero_le _) (by simp)
  | succ k => cases h : nthIndex p w k with
    | some idx =>
      rw [insertAfterNth_succ_of_nthIndex h]
      exact deleteAtNth_insertAt hp (nthIndex_lt_length h) (countP_take_succ_of_nthIndex h)
    | none => exact absurd ((nthIndex_eq_none_iff p w k).mp h) (by omega)

@[simp] theorem eraseStars_cons_star (w : List StarMotzkinStep) :
    eraseStars (.star :: w) = eraseStars w := by simp [eraseStars_def]

@[simp] theorem eraseStars_cons_motzkin (s : Combinatorics.MotzkinStep)
    (w : List StarMotzkinStep) :
    eraseStars (motzkinStepToStar s :: w) = s :: eraseStars w := by simp [eraseStars_def]

@[simp] theorem eraseStars_map_motzkinStepToStar (w : List Combinatorics.MotzkinStep) :
    eraseStars (w.map motzkinStepToStar) = w := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

@[simp] theorem eraseStars_insertAt_star (w : List StarMotzkinStep) (idx : ℕ) :
    eraseStars (insertAt w idx [.star]) = eraseStars w := by
  have h1 : eraseStars [.star] = [] := by simp [eraseStars_def]
  rw [insertAt_def, eraseStars_append, eraseStars_append, h1, List.append_nil,
    ← eraseStars_append, List.take_append_drop]

@[simp] theorem eraseStars_deleteAtNth_star (w : List StarMotzkinStep) (m : ℕ) :
    eraseStars (deleteAtNth (· == .star) w m) = eraseStars w := by
  cases h : nthIndex (· == .star) w m with
  | none => rw [deleteAtNth_of_none h]
  | some idx =>
    have hsp := congrArg eraseStars (eq_take_getElem_drop_of_nthIndex h)
    have hst : w[idx]'(nthIndex_lt_length h) = .star := by simpa using getElem_of_nthIndex h
    have h1 : eraseStars [.star] = [] := by simp [eraseStars_def]
    rw [hst, eraseStars_append, eraseStars_append, h1, List.append_nil,
      ← eraseStars_append] at hsp
    rw [deleteAtNth_of_nthIndex h, ← hsp]

@[simp] theorem eraseStars_insertBeforeNth_star (w : List StarMotzkinStep) (m : ℕ) :
    eraseStars (insertBeforeNth (· == .star) w m [.star]) = eraseStars w := by
  cases h : nthIndex (· == .star) w m with
  | some _ => rw [insertBeforeNth_of_nthIndex h, eraseStars_insertAt_star]
  | none =>
    have h1 : eraseStars [.star] = [] := by simp [eraseStars_def]
    rw [insertBeforeNth_of_none h, eraseStars_append, h1, List.append_nil]

@[simp] theorem eraseStars_insertAfterNth_star (w : List StarMotzkinStep) (m : ℕ) :
    eraseStars (insertAfterNth (· == .star) w m [.star]) = eraseStars w := by
  cases m with
  | zero => exact eraseStars_cons_star w
  | succ k => cases h : nthIndex (· == .star) w k with
    | some _ => rw [insertAfterNth_succ_of_nthIndex h, eraseStars_insertAt_star]
    | none =>
      have h1 : eraseStars [.star] = [] := by simp [eraseStars_def]
      rw [insertAfterNth_succ_of_none h, eraseStars_append, h1, List.append_nil]

private lemma eraseStars_take_drop (w : List StarMotzkinStep) (idx : ℕ) :
    eraseStars (w.take idx) = (eraseStars w).take (eraseStars (w.take idx)).length ∧
      eraseStars (w.drop idx) = (eraseStars w).drop (eraseStars (w.take idx)).length := by
  have h := congrArg eraseStars (List.take_append_drop idx w); rw [eraseStars_append] at h
  exact ⟨by conv_rhs => rw [← h, List.take_left], by conv_rhs => rw [← h, List.drop_left]⟩

theorem eraseStars_insertAt_motzkin (w : List StarMotzkinStep) (idx : ℕ)
    (ins : List Combinatorics.MotzkinStep) :
    eraseStars (insertAt w idx (ins.map motzkinStepToStar)) =
      insertAt (eraseStars w) (eraseStars (w.take idx)).length ins := by
  obtain ⟨htake, hdrop⟩ := eraseStars_take_drop w idx
  rw [insertAt_def, eraseStars_append, eraseStars_append, eraseStars_map_motzkinStepToStar]
  conv_lhs => rw [htake, hdrop]
  rw [insertAt_def]

private lemma countP_eraseStars_of_star_false (p : StarMotzkinStep → Bool) (hp : p .star = false) :
    ∀ w : List StarMotzkinStep,
      (eraseStars w).countP (fun c ↦ p (motzkinStepToStar c)) = w.countP p
  | [] => by simp
  | a :: as => by
    have h1 : (eraseStars [a]).countP (fun c ↦ p (motzkinStepToStar c)) = [a].countP p := by
      cases a <;> simp [eraseStars_def, hp]
    rw [← List.singleton_append, eraseStars_append, List.countP_append, List.countP_append, h1,
      countP_eraseStars_of_star_false p hp as]

private lemma starToMotzkinStep?_ne_star {a : StarMotzkinStep} (hne : a ≠ .star) :
    ∃ s : Combinatorics.MotzkinStep, starToMotzkinStep? a = some s ∧
      motzkinStepToStar s = a ∧ eraseStars [a] = [s] := by
  cases a with
  | star => exact absurd rfl hne
  | up => exact ⟨.up, by simp, by simp, by simp [eraseStars_def]⟩
  | level => exact ⟨.level, by simp, by simp, by simp [eraseStars_def]⟩
  | down => exact ⟨.down, by simp, by simp, by simp [eraseStars_def]⟩

private lemma eraseStars_split_of_nthIndex {p : StarMotzkinStep → Bool} (hp : p .star = false)
    {w : List StarMotzkinStep} {m idx : ℕ} (h : nthIndex p w m = some idx) :
    ∃ s : Combinatorics.MotzkinStep, motzkinStepToStar s = w[idx]'(nthIndex_lt_length h) ∧
      eraseStars [w[idx]'(nthIndex_lt_length h)] = [s] ∧
      eraseStars w = eraseStars (w.take idx) ++ [s] ++ eraseStars (w.drop (idx + 1)) := by
  have hst : w[idx]'(nthIndex_lt_length h) ≠ .star := fun heq ↦ by
    have hpa := getElem_of_nthIndex h; rw [heq, hp] at hpa; contradiction
  obtain ⟨s, _, hms, h1⟩ := starToMotzkinStep?_ne_star hst
  have hsp := congrArg eraseStars (eq_take_getElem_drop_of_nthIndex h)
  rw [eraseStars_append, eraseStars_append, h1] at hsp
  exact ⟨s, hms, h1, hsp⟩

private lemma nthIndex_eraseStars_of_star_false {p : StarMotzkinStep → Bool} (hp : p .star = false)
    {w : List StarMotzkinStep} {m idx : ℕ} (h : nthIndex p w m = some idx) :
    nthIndex (fun c ↦ p (motzkinStepToStar c)) (eraseStars w) m =
      some (eraseStars (w.take idx)).length := by
  obtain ⟨s, hms, _, hsp⟩ := eraseStars_split_of_nthIndex hp h
  have hlen : (eraseStars (w.take idx)).length < (eraseStars w).length := by
    rw [hsp]; simp [List.length_append]
  rw [nthIndex_eq_some_iff]
  refine ⟨hlen, ?_, ?_⟩
  · have hget : (eraseStars w)[(eraseStars (w.take idx)).length]'hlen = s := by
      simp only [hsp, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
        List.cons_append, List.getElem_cons_zero]
    rw [hget, hms]; exact getElem_of_nthIndex h
  · have htake : (eraseStars w).take (eraseStars (w.take idx)).length =
        eraseStars (w.take idx) := by conv_lhs => rw [hsp, List.append_assoc, List.take_left]
    rw [htake, countP_eraseStars_of_star_false p hp, countP_take_of_nthIndex h]

theorem eraseStars_deleteAtNth_of_star_false {p : StarMotzkinStep → Bool} (hp : p .star = false)
    (w : List StarMotzkinStep) (m : ℕ) :
    eraseStars (deleteAtNth p w m) =
      deleteAtNth (fun c ↦ p (motzkinStepToStar c)) (eraseStars w) m := by
  cases h : nthIndex p w m with
  | none =>
    have hle : (eraseStars w).countP (fun c ↦ p (motzkinStepToStar c)) ≤ m := by
      rw [countP_eraseStars_of_star_false p hp]; exact (nthIndex_eq_none_iff p w m).mp h
    rw [deleteAtNth_of_none h, deleteAtNth_of_none ((nthIndex_eq_none_iff _ _ _).mpr hle)]
  | some idx =>
    obtain ⟨_, _, _, hsp⟩ := eraseStars_split_of_nthIndex hp h
    rw [deleteAtNth_of_nthIndex h, deleteAtNth_of_nthIndex (nthIndex_eraseStars_of_star_false hp h),
      eraseStars_append]
    have htake : eraseStars (w.take idx) =
        (eraseStars w).take (eraseStars (w.take idx)).length := by
      conv_rhs => rw [hsp, List.append_assoc, List.take_left]
    have hdrop : eraseStars (w.drop (idx + 1)) =
        (eraseStars w).drop ((eraseStars (w.take idx)).length + 1) := by
      conv_rhs => rw [hsp, List.drop_left' (by simp)]
    conv_lhs => rw [htake, hdrop]

theorem eraseStars_insertBeforeNth_motzkin {p : StarMotzkinStep → Bool} (hp : p .star = false)
    (w : List StarMotzkinStep) (m : ℕ) (ins : List Combinatorics.MotzkinStep) :
    eraseStars (insertBeforeNth p w m (ins.map motzkinStepToStar)) =
      insertBeforeNth (fun c ↦ p (motzkinStepToStar c)) (eraseStars w) m ins := by
  cases h : nthIndex p w m with
  | none =>
    have hle : (eraseStars w).countP (fun c ↦ p (motzkinStepToStar c)) ≤ m := by
      rw [countP_eraseStars_of_star_false p hp]; exact (nthIndex_eq_none_iff p w m).mp h
    rw [insertBeforeNth_of_none h, insertBeforeNth_of_none ((nthIndex_eq_none_iff _ _ _).mpr hle),
      eraseStars_append, eraseStars_map_motzkinStepToStar]
  | some idx =>
    rw [insertBeforeNth_of_nthIndex h,
      insertBeforeNth_of_nthIndex (nthIndex_eraseStars_of_star_false hp h),
      eraseStars_insertAt_motzkin]

theorem eraseStars_insertAfterNth_motzkin {p : StarMotzkinStep → Bool} (hp : p .star = false)
    (w : List StarMotzkinStep) (m : ℕ) (ins : List Combinatorics.MotzkinStep) :
    eraseStars (insertAfterNth p w m (ins.map motzkinStepToStar)) =
      insertAfterNth (fun c ↦ p (motzkinStepToStar c)) (eraseStars w) m ins := by
  cases m with
  | zero => simp [eraseStars_map_motzkinStepToStar]
  | succ k =>
    cases h : nthIndex p w k with
    | none =>
      have hle : (eraseStars w).countP (fun c ↦ p (motzkinStepToStar c)) ≤ k := by
        rw [countP_eraseStars_of_star_false p hp]; exact (nthIndex_eq_none_iff p w k).mp h
      rw [insertAfterNth_succ_of_none h,
        insertAfterNth_succ_of_none ((nthIndex_eq_none_iff _ _ _).mpr hle),
        eraseStars_append, eraseStars_map_motzkinStepToStar]
    | some idx =>
      obtain ⟨s, _, h1, _⟩ := eraseStars_split_of_nthIndex hp h
      rw [insertAfterNth_succ_of_nthIndex h,
        insertAfterNth_succ_of_nthIndex (nthIndex_eraseStars_of_star_false hp h),
        eraseStars_insertAt_motzkin]
      have htake : eraseStars (w.take (idx + 1)) = eraseStars (w.take idx) ++ [s] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length h), Option.toList_some,
          eraseStars_append, h1]
      rw [htake, List.length_append, List.length_singleton]

/-! ### Motzkin-list preservation under insertion and deletion -/

@[simp] theorem isMotzkinStepList_nil : IsMotzkinStepList [] := by
  rw [isMotzkinStepList_iff]; simp

private lemma count_take_app2 (a b : List Combinatorics.MotzkinStep)
    (s : Combinatorics.MotzkinStep) (k : ℕ) :
    ((a ++ b).take k).count s = (a.take k).count s + (b.take (k - a.length)).count s := by
  rw [List.take_append, List.count_append]

private lemma count_take_app3 (a p b : List Combinatorics.MotzkinStep)
    (s : Combinatorics.MotzkinStep) (k : ℕ) :
    ((a ++ p ++ b).take k).count s =
      (a.take k).count s + (p.take (k - a.length)).count s +
        (b.take (k - a.length - p.length)).count s := by
  simp only [List.take_append, List.count_append, List.length_append, Nat.sub_add_eq]

theorem isMotzkinStepList_append_insert (a p b : List Combinatorics.MotzkinStep)
    (hp : IsMotzkinStepList p) :
    IsMotzkinStepList (a ++ p ++ b) ↔ IsMotzkinStepList (a ++ b) := by
  rw [isMotzkinStepList_iff] at hp; rw [isMotzkinStepList_iff, isMotzkinStepList_iff]
  have hbal : (a ++ p ++ b).count .up = (a ++ p ++ b).count .down ↔
      (a ++ b).count .up = (a ++ b).count .down := by
    simp only [List.count_append, hp.2]; omega
  refine and_congr ?_ hbal
  constructor
  · intro h k hk
    by_cases hka : k ≤ a.length
    · have h1 := h k (by simp only [List.length_append] at hk ⊢; omega)
      simp only [count_take_app3, show k - a.length = 0 by omega, Nat.zero_sub, List.take_zero,
        List.count_nil] at h1
      simpa only [count_take_app2, show k - a.length = 0 by omega, List.take_zero,
        List.count_nil, add_zero] using h1
    · have h1 := h (k + p.length) (by simp only [List.length_append] at hk ⊢; omega)
      simp only [count_take_app3, List.take_of_length_le (show a.length ≤ k + p.length by omega),
        List.take_of_length_le (show p.length ≤ k + p.length - a.length by omega),
        show k + p.length - a.length - p.length = k - a.length by omega] at h1
      simp only [count_take_app2, List.take_of_length_le (show a.length ≤ k by omega)]; omega
  · intro h k hk
    rw [count_take_app3, count_take_app3]
    by_cases hka : k ≤ a.length
    · have h1 := h k (by simp only [List.length_append] at hk ⊢; omega)
      simp only [count_take_app2, show k - a.length = 0 by omega, List.take_zero, List.count_nil,
        add_zero] at h1
      simp [show k - a.length = 0 by omega, h1]
    · by_cases hkp : k ≤ a.length + p.length
      · have ha := h a.length (by simp [List.length_append]); rw [List.take_left] at ha
        have hp1 := hp.1 (k - a.length) (by omega)
        simp [List.take_of_length_le (show a.length ≤ k by omega),
          show k - a.length - p.length = 0 by omega]; omega
      · have h1 := h (k - p.length) (by simp only [List.length_append] at hk ⊢; omega)
        simp only [count_take_app2, List.take_of_length_le (show a.length ≤ k - p.length by omega),
          show k - p.length - a.length = k - a.length - p.length by omega] at h1
        simp only [List.take_of_length_le (show a.length ≤ k by omega),
          List.take_of_length_le (show p.length ≤ k - a.length by omega)]
        omega

theorem isMotzkinStepList_append {w₁ w₂ : List Combinatorics.MotzkinStep}
    (h₁ : IsMotzkinStepList w₁) (h₂ : IsMotzkinStepList w₂) : IsMotzkinStepList (w₁ ++ w₂) := by
  simpa using (isMotzkinStepList_append_insert w₁ w₂ [] h₂).mpr (by simpa using h₁)

theorem isMotzkinStepList_insertAt_of_isMotzkinStepList {w ins : List Combinatorics.MotzkinStep}
    (hw : IsMotzkinStepList w) (hins : IsMotzkinStepList ins) (idx : ℕ) :
    IsMotzkinStepList (insertAt w idx ins) := by
  rw [insertAt_def]
  exact (isMotzkinStepList_append_insert (w.take idx) ins (w.drop idx) hins).mpr
    (by rwa [List.take_append_drop])

theorem isMotzkinStepList_remove_sublist {a p b : List Combinatorics.MotzkinStep}
    (h : IsMotzkinStepList (a ++ p ++ b)) (hp : IsMotzkinStepList p) :
    IsMotzkinStepList (a ++ b) := (isMotzkinStepList_append_insert a p b hp).mp h

private lemma count_take_app5 (a b c : List Combinatorics.MotzkinStep)
    (s : Combinatorics.MotzkinStep) (k : ℕ) :
    ((a ++ [Combinatorics.MotzkinStep.up] ++ b ++
        [Combinatorics.MotzkinStep.down] ++ c).take k).count s =
      (a.take k).count s +
        ([Combinatorics.MotzkinStep.up].take (k - a.length)).count s +
        (b.take (k - a.length - 1)).count s +
        ([Combinatorics.MotzkinStep.down].take (k - a.length - 1 - b.length)).count s +
        (c.take (k - a.length - 1 - b.length - 1)).count s := by
  simp only [List.take_append, List.count_append, List.length_append, List.length_singleton,
    Nat.sub_add_eq]

private lemma count_up_down_single :
    ([Combinatorics.MotzkinStep.up].count .up = 1 ∧
      [Combinatorics.MotzkinStep.up].count .down = 0 ∧
      [Combinatorics.MotzkinStep.down].count .up = 0 ∧
      [Combinatorics.MotzkinStep.down].count .down = 1) := by decide

theorem isMotzkinStepList_insert_up_down {a b c : List Combinatorics.MotzkinStep}
    (h : IsMotzkinStepList (a ++ b ++ c)) :
    IsMotzkinStepList (a ++ [.up] ++ b ++ [.down] ++ c) := by
  rw [isMotzkinStepList_iff] at h ⊢
  obtain ⟨hu1, hu2, hd1, hd2⟩ := count_up_down_single
  refine ⟨fun k hk ↦ ?_, by simp only [List.count_append] at h ⊢; omega⟩
  rw [count_take_app5, count_take_app5]
  by_cases hka : k ≤ a.length
  · have h1 := h.1 k (by simp only [List.length_append, List.length_singleton] at hk ⊢; omega)
    rw [count_take_app3, count_take_app3] at h1
    simp only [show k - a.length = 0 by omega, Nat.zero_sub, List.take_zero, List.count_nil,
      add_zero] at h1 ⊢
    exact h1
  · by_cases hkb : k ≤ a.length + 1 + b.length
    · have h1 := h.1 (k - 1) (by
        simp only [List.length_append, List.length_singleton] at hk ⊢; omega)
      rw [count_take_app3, count_take_app3] at h1
      simp only [List.take_of_length_le (show a.length ≤ k by omega),
        List.take_of_length_le (show a.length ≤ k - 1 by omega),
        List.take_of_length_le (show ([Combinatorics.MotzkinStep.up]).length ≤ k - a.length by
          simp; omega),
        Nat.zero_sub, show k - 1 - a.length - b.length = 0 by omega,
        show k - a.length - 1 = k - 1 - a.length by omega, List.take_zero, List.count_nil,
        hu1, hu2] at h1 ⊢
      omega
    · have h1 := h.1 (k - 2) (by
        simp only [List.length_append, List.length_singleton] at hk ⊢; omega)
      rw [count_take_app3, count_take_app3] at h1
      simp only [List.take_of_length_le (show a.length ≤ k by omega),
        List.take_of_length_le (show a.length ≤ k - 2 by omega),
        List.take_of_length_le (show ([Combinatorics.MotzkinStep.up]).length ≤ k - a.length by
          simp; omega),
        List.take_of_length_le (show b.length ≤ k - a.length - 1 by omega),
        List.take_of_length_le (show b.length ≤ k - 2 - a.length by omega),
        List.take_of_length_le (show ([Combinatorics.MotzkinStep.down]).length ≤
          k - a.length - 1 - b.length by simp; omega),
        show k - a.length - 1 - b.length - 1 = k - 2 - a.length - b.length by omega,
        hu1, hu2, hd1, hd2] at h1 ⊢
      omega

theorem isMotzkinStepList_remove_up_down {a b c : List Combinatorics.MotzkinStep}
    (h : IsMotzkinStepList (a ++ [.up] ++ b ++ [.down] ++ c))
    (hb : ∀ k ≤ b.length,
      a.count .down + (b.take k).count .down ≤ a.count .up + (b.take k).count .up) :
    IsMotzkinStepList (a ++ b ++ c) := by
  rw [isMotzkinStepList_iff] at h ⊢
  obtain ⟨hu1, hu2, hd1, hd2⟩ := count_up_down_single
  refine ⟨fun k hk ↦ ?_, by simp only [List.count_append] at h ⊢; omega⟩
  rw [count_take_app3, count_take_app3]
  by_cases hka : k ≤ a.length
  · have h1 := h.1 k (by simp only [List.length_append, List.length_singleton] at hk ⊢; omega)
    rw [count_take_app5, count_take_app5] at h1
    simp only [show k - a.length = 0 by omega, Nat.zero_sub, List.take_zero, List.count_nil,
      add_zero] at h1 ⊢
    exact h1
  · by_cases hkb : k ≤ a.length + b.length
    · simp only [List.take_of_length_le (show a.length ≤ k by omega),
        show k - a.length - b.length = 0 by omega, List.take_zero, List.count_nil, add_zero]
      exact hb (k - a.length) (by omega)
    · have h1 := h.1 (k + 2) (by
        simp only [List.length_append, List.length_singleton] at hk ⊢; omega)
      rw [count_take_app5, count_take_app5] at h1
      simp only [List.take_of_length_le (show a.length ≤ k by omega),
        List.take_of_length_le (show a.length ≤ k + 2 by omega),
        List.take_of_length_le (show ([Combinatorics.MotzkinStep.up]).length ≤ k + 2 - a.length by
          simp; omega),
        List.take_of_length_le (show b.length ≤ k - a.length by omega),
        List.take_of_length_le (show b.length ≤ k + 2 - a.length - 1 by omega),
        List.take_of_length_le (show ([Combinatorics.MotzkinStep.down]).length ≤
          k + 2 - a.length - 1 - b.length by simp; omega),
        show k + 2 - a.length - 1 - b.length - 1 = k - a.length - b.length by omega,
        hu1, hu2, hd1, hd2] at h1 ⊢
      omega

@[simp] theorem isStarMotzkinList_nil : IsStarMotzkinList [] := by rw [isStarMotzkinList_iff]; simp

@[simp] theorem isStarMotzkinList_singleton_star : IsStarMotzkinList [.star] := by
  rw [isStarMotzkinList_iff]; have : eraseStars [.star] = [] := by simp [eraseStars_def]
  rw [this]; exact isMotzkinStepList_nil

@[simp] theorem isStarMotzkinList_map_motzkinStepToStar (w : List Combinatorics.MotzkinStep) :
    IsStarMotzkinList (w.map motzkinStepToStar) ↔ IsMotzkinStepList w := by
  rw [isStarMotzkinList_iff, eraseStars_map_motzkinStepToStar]

theorem isStarMotzkinList_append {w₁ w₂ : List StarMotzkinStep}
    (h₁ : IsStarMotzkinList w₁) (h₂ : IsStarMotzkinList w₂) : IsStarMotzkinList (w₁ ++ w₂) := by
  rw [isStarMotzkinList_iff] at *; rw [eraseStars_append]; exact isMotzkinStepList_append h₁ h₂

theorem isStarMotzkinList_insertAt_star {w : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (idx : ℕ) : IsStarMotzkinList (insertAt w idx [.star]) := by
  rw [isStarMotzkinList_iff] at *; rwa [eraseStars_insertAt_star]

theorem isStarMotzkinList_deleteAtNth_star {w : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (m : ℕ) : IsStarMotzkinList (deleteAtNth (· == .star) w m) := by
  rw [isStarMotzkinList_iff] at *; rwa [eraseStars_deleteAtNth_star]

theorem isStarMotzkinList_insertBeforeNth_star {w : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (m : ℕ) :
    IsStarMotzkinList (insertBeforeNth (· == .star) w m [.star]) := by
  rw [isStarMotzkinList_iff] at *; rwa [eraseStars_insertBeforeNth_star]

theorem isStarMotzkinList_insertAfterNth_star {w : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (m : ℕ) :
    IsStarMotzkinList (insertAfterNth (· == .star) w m [.star]) := by
  rw [isStarMotzkinList_iff] at *; rwa [eraseStars_insertAfterNth_star]

theorem isStarMotzkinList_insertAt_of_isStarMotzkinList {w ins : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (hins : IsStarMotzkinList ins) (idx : ℕ) :
    IsStarMotzkinList (insertAt w idx ins) := by
  rw [isStarMotzkinList_iff] at *; rw [insertAt_def, eraseStars_append, eraseStars_append]
  exact (isMotzkinStepList_append_insert _ _ _ hins).mpr
    (by rw [← eraseStars_append, List.take_append_drop]; exact hw)

theorem isStarMotzkinList_remove_sublist {a p b : List StarMotzkinStep}
    (h : IsStarMotzkinList (a ++ p ++ b)) (hp : IsStarMotzkinList p) :
    IsStarMotzkinList (a ++ b) := by
  rw [isStarMotzkinList_iff] at *; rw [eraseStars_append, eraseStars_append] at h
  rw [eraseStars_append]; exact isMotzkinStepList_remove_sublist h hp

theorem isStarMotzkinList_insert_up_down {a b c : List StarMotzkinStep}
    (h : IsStarMotzkinList (a ++ b ++ c)) :
    IsStarMotzkinList (a ++ [.up] ++ b ++ [.down] ++ c) := by
  rw [isStarMotzkinList_iff] at *; simp only [eraseStars_append] at h ⊢
  have hu : eraseStars [.up] = [.up] := by simp [eraseStars_def]
  have hd : eraseStars [.down] = [.down] := by simp [eraseStars_def]
  rw [hu, hd]; exact isMotzkinStepList_insert_up_down h

private lemma take_eraseStars_exists (w : List StarMotzkinStep) (k : ℕ) :
    ∃ k' ≤ w.length, (eraseStars w).take k = eraseStars (w.take k') := by
  induction w generalizing k with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a _ ih =>
    by_cases hst : a = .star
    · subst hst; obtain ⟨k', hk', heq⟩ := ih k
      exact ⟨k' + 1, Nat.succ_le_succ hk', by simp [List.take_succ_cons, heq]⟩
    · obtain ⟨s, _, hms, _⟩ := starToMotzkinStep?_ne_star hst
      cases k with
      | zero => exact ⟨0, Nat.zero_le _, by simp⟩
      | succ k =>
        obtain ⟨k', hk', heq⟩ := ih k
        exact ⟨k' + 1, Nat.succ_le_succ hk', by
          rw [← hms, eraseStars_cons_motzkin, List.take_succ_cons, List.take_succ_cons,
            eraseStars_cons_motzkin, heq]⟩

theorem isStarMotzkinList_remove_up_down {a b c : List StarMotzkinStep}
    (h : IsStarMotzkinList (a ++ [.up] ++ b ++ [.down] ++ c))
    (hb : ∀ k ≤ b.length,
      a.count .down + (b.take k).count .down ≤ a.count .up + (b.take k).count .up) :
    IsStarMotzkinList (a ++ b ++ c) := by
  rw [isStarMotzkinList_iff] at *; simp only [eraseStars_append] at h ⊢
  have hu : eraseStars [.up] = [.up] := by simp [eraseStars_def]
  have hd : eraseStars [.down] = [.down] := by simp [eraseStars_def]
  rw [hu, hd] at h
  refine isMotzkinStepList_remove_up_down h fun k _ ↦ ?_
  obtain ⟨k', hk', heq⟩ := take_eraseStars_exists b k
  rw [heq, count_eraseStars_down, count_eraseStars_down, count_eraseStars_up, count_eraseStars_up]
  exact hb k' hk'

/-! ### Maximal Motzkin prefix `maxMotzkinPrefixLen` -/

/-- Length of the longest prefix of `w` that satisfies `IsMotzkinStepList`. -/
def maxMotzkinPrefixLen (w : List Combinatorics.MotzkinStep) : ℕ :=
  ((Finset.range (w.length + 1)).filter (fun k ↦ IsMotzkinStepList (w.take k))).sup id

theorem maxMotzkinPrefixLen_def (w : List Combinatorics.MotzkinStep) :
    maxMotzkinPrefixLen w =
      ((Finset.range (w.length + 1)).filter (fun k ↦ IsMotzkinStepList (w.take k))).sup id := by
  unfold maxMotzkinPrefixLen; rfl

theorem maxMotzkinPrefixLen_le (w : List Combinatorics.MotzkinStep) :
    maxMotzkinPrefixLen w ≤ w.length := by
  rw [maxMotzkinPrefixLen_def]
  exact Finset.sup_le fun k hk ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

theorem isMotzkinStepList_take_maxMotzkinPrefixLen (w : List Combinatorics.MotzkinStep) :
    IsMotzkinStepList (w.take (maxMotzkinPrefixLen w)) := by
  rw [maxMotzkinPrefixLen_def]
  have hne : ((Finset.range (w.length + 1)).filter
      (fun k ↦ IsMotzkinStepList (w.take k))).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩
  obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [heq]; exact (Finset.mem_filter.mp hk).2

theorem le_maxMotzkinPrefixLen_of_isMotzkinStepList {w : List Combinatorics.MotzkinStep} {k : ℕ}
    (hk : k ≤ w.length) (hm : IsMotzkinStepList (w.take k)) : k ≤ maxMotzkinPrefixLen w := by
  rw [maxMotzkinPrefixLen_def]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hm⟩)

theorem maxMotzkinPrefixLen_of_isMotzkinStepList {w : List Combinatorics.MotzkinStep}
    (hw : IsMotzkinStepList w) : maxMotzkinPrefixLen w = w.length :=
  le_antisymm (maxMotzkinPrefixLen_le w)
    (le_maxMotzkinPrefixLen_of_isMotzkinStepList le_rfl (by simpa using hw))

theorem maxMotzkinPrefixLen_append_of_head_down_or_nil
    {P B : List Combinatorics.MotzkinStep} (hP : IsMotzkinStepList P)
    (hB : B = [] ∨ B.head? = some .down) : maxMotzkinPrefixLen (P ++ B) = P.length := by
  refine le_antisymm ?_ (le_maxMotzkinPrefixLen_of_isMotzkinStepList
    (by simp [List.length_append]) (by simpa using hP))
  by_contra hgt; have hlt : P.length < maxMotzkinPrefixLen (P ++ B) := Nat.lt_of_not_ge hgt
  rcases hB with rfl | hhead
  · rw [List.append_nil, maxMotzkinPrefixLen_of_isMotzkinStepList hP] at hlt; omega
  · cases B with
    | nil => simp at hhead
    | cons b bs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      have hm := (isMotzkinStepList_iff _).mp
        (isMotzkinStepList_take_maxMotzkinPrefixLen (P ++ .down :: bs))
      have h1 := hm.1 (P.length + 1) (by
        rw [List.length_take]; exact le_min (Nat.succ_le_of_lt hlt) (by simp))
      rw [List.take_take, min_eq_left (Nat.succ_le_of_lt hlt), List.take_append,
        List.take_of_length_le (Nat.le_succ _), show P.length + 1 - P.length = 1 by omega,
        List.take_succ_cons, List.take_zero, List.count_append, List.count_append] at h1
      obtain ⟨_, _, hd1, hd2⟩ := count_up_down_single
      have hbal := ((isMotzkinStepList_iff P).mp hP).2; rw [hd1, hd2] at h1; omega

theorem split_at_maxMotzkinPrefixLen_of_exists_neg {w : List Combinatorics.MotzkinStep}
    (hex : ∃ k ≤ w.length, (w.take k).count .up < (w.take k).count .down) :
    ∃ rest, w = w.take (maxMotzkinPrefixLen w) ++ [.down] ++ rest := by
  classical
  let S := (Finset.range (w.length + 1)).filter
    (fun k ↦ (w.take k).count .up < (w.take k).count .down)
  obtain ⟨k, hk, hlt⟩ := hex
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩⟩
  set m := S.min' hS; have hm_mem := Finset.min'_mem S hS
  have hm_le : m ≤ w.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_lt : (w.take m).count .up < (w.take m).count .down := (Finset.mem_filter.mp hm_mem).2
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    rw [hm0] at hm_lt; simp at hm_lt
  have hm_min : ∀ j < m, (w.take j).count .down ≤ (w.take j).count .up := fun j hj ↦ by
    by_contra hnot
    exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩)) (by omega)
  have hm1_lt : m - 1 < w.length := by omega
  have hprev := hm_min (m - 1) (by omega)
  have htake_m : w.take m = w.take (m - 1) ++ [w[m - 1]'hm1_lt] := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem hm1_lt, Option.toList_some]
  have hstep : w[m - 1]'hm1_lt = .down := by
    rw [htake_m, List.count_append, List.count_append] at hm_lt
    rcases hs : w[m - 1]'hm1_lt with _ | _ | _ <;>
      simp only [hs, List.count_cons, List.count_nil, beq_self_eq_true, beq_iff_eq,
        reduceCtorEq, ↓reduceIte] at hm_lt ⊢ <;> omega
  have hP : IsMotzkinStepList (w.take (m - 1)) := by
    rw [isMotzkinStepList_iff]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [List.take_take, min_eq_left (by rw [List.length_take] at hj; omega)]
      exact hm_min j (by rw [List.length_take] at hj; omega)
    · rw [htake_m, hstep, List.count_append, List.count_append] at hm_lt
      obtain ⟨_, _, hd1, hd2⟩ := count_up_down_single; omega
  have hsplit : w = w.take (m - 1) ++ [.down] ++ w.drop m := by
    calc w = w.take (m - 1) ++ w.drop (m - 1) := (List.take_append_drop (m - 1) w).symm
      _ = w.take (m - 1) ++ (w[m - 1]'hm1_lt :: w.drop m) := by
        rw [List.drop_eq_getElem_cons hm1_lt, show m - 1 + 1 = m by omega]
      _ = w.take (m - 1) ++ [.down] ++ w.drop m := by simp [hstep]
  have hmax : maxMotzkinPrefixLen w = m - 1 := by
    conv_lhs => rw [hsplit]
    rw [List.append_assoc, maxMotzkinPrefixLen_append_of_head_down_or_nil hP (Or.inr rfl),
      List.length_take_of_le hm1_lt.le]
  exact ⟨w.drop m, by rw [hmax]; exact hsplit⟩

theorem split_at_maxMotzkinPrefixLen_of_suffix_pos {pref w : List Combinatorics.MotzkinStep}
    (h : IsMotzkinStepList (pref ++ w)) (hpos : pref.count .down < pref.count .up) :
    ∃ rest, w = w.take (maxMotzkinPrefixLen w) ++ [.down] ++ rest := by
  have hbal := ((isMotzkinStepList_iff _).mp h).2; simp only [List.count_append] at hbal
  exact split_at_maxMotzkinPrefixLen_of_exists_neg ⟨w.length, le_rfl, by simpa using by omega⟩

/-! ### Return characterization via `starMotzkinOfDyck` -/

private lemma dyckStep_count_U_add_count_D :
    ∀ l : List DyckStep, l.count .U + l.count .D = l.length
  | [] => by simp
  | .U :: l => by have ih := dyckStep_count_U_add_count_D l; simp; omega
  | .D :: l => by have ih := dyckStep_count_U_add_count_D l; simp; omega

private lemma dyckPathN_toList_spec {n : ℕ} (D : DyckPathN n) :
    D.1.toList.length = 2 * n ∧ D.1.toList.count .U = n ∧ D.1.toList.count .D = n := by
  have h1 := dyckStep_count_U_add_count_D D.1.toList
  exact ⟨by have hU : D.1.toList.count .U = n := D.2
            have hD : D.1.toList.count .D = n := D.1.semilength_eq_count_D.symm.trans D.2
            omega,
    D.2, D.1.semilength_eq_count_D.symm.trans D.2⟩

private lemma ofBlocks_take_eq_count_iff (k : ℕ) :
    ∀ (bs : List (ℕ × ℕ)) (u0 d0 : ℕ),
      (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      (∀ m, d0 + ((ofBlocks bs).take m).count .D ≤ u0 + ((ofBlocks bs).take m).count .U) →
      d0 ≤ u0 → u0 + d0 < 2 * k →
      (2 * k - (u0 + d0) ≤ (ofBlocks bs).length ∧
          u0 + ((ofBlocks bs).take (2 * k - (u0 + d0))).count .U = k ∧
          d0 + ((ofBlocks bs).take (2 * k - (u0 + d0))).count .D = k ↔
        ∃ i, ∃ hi : i < bs.length,
          (prefixSums u0 (bs.map Prod.fst))[i]'(by
              rw [length_prefixSums, List.length_map]; exact hi) = k ∧
            (prefixSums d0 (bs.map Prod.snd))[i]'(by
              rw [length_prefixSums, List.length_map]; exact hi) = k)
  | [], _, _, _, _, _, hlt =>
    ⟨fun ⟨h, _⟩ ↦ by simp at h; omega, fun ⟨i, hi, _⟩ ↦ by simp at hi⟩
  | (du, dd) :: rest, u0, d0, hbs, hdyck, hdu, hlt => by
    have hp := hbs (du, dd) (by simp)
    have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ hbs q (by simp [hq])
    have hdu' : d0 + dd ≤ u0 + du := by
      have h := hdyck (du + dd)
      rw [ofBlocks_cons, List.take_left' (by simp [List.length_append])] at h
      simp [List.count_append, List.count_replicate] at h; omega
    have hdyck' : ∀ m, (d0 + dd) + ((ofBlocks rest).take m).count .D ≤
        (u0 + du) + ((ofBlocks rest).take m).count .U := fun m ↦ by
      have h := hdyck (du + dd + m)
      rw [ofBlocks_cons, List.take_append,
        List.take_of_length_le (by simp [List.length_append])] at h
      simp [List.length_append, List.count_append, List.count_replicate] at h; omega
    have hne1 : DyckStep.U ≠ DyckStep.D := by decide
    have hne2 : DyckStep.D ≠ DyckStep.U := by decide
    constructor
    · rintro ⟨htlen, hu, hd⟩
      set t := 2 * k - (u0 + d0)
      by_cases ht1 : t ≤ du
      · have htk : (ofBlocks ((du, dd) :: rest)).take t = List.replicate t .U := by
          rw [ofBlocks_cons, List.append_assoc,
            List.take_append_of_le_length (by simp only [List.length_replicate]; exact ht1),
            List.take_replicate, min_eq_left ht1]
        rw [htk] at hd; simp [List.count_replicate, hne1] at hd; omega
      · by_cases ht2 : t ≤ du + dd
        · have htk : (ofBlocks ((du, dd) :: rest)).take t =
              List.replicate du .U ++ List.replicate (t - du) .D := by
            rw [ofBlocks_cons, List.take_append_of_le_length (by simp [List.length_append]; omega),
              List.take_append, List.take_of_length_le (by simp; omega), List.take_replicate,
              List.length_replicate, min_eq_left (by omega)]
          rw [htk] at hu hd
          simp only [List.count_append, List.count_replicate, hne1, hne2, beq_self_eq_true,
            beq_iff_eq, ↓reduceIte, add_zero, zero_add] at hu hd
          exact ⟨0, by simp, by simp [hu], by simp; omega⟩
        · have hlt' : (u0 + du) + (d0 + dd) < 2 * k := by omega
          have ht_eq : 2 * k - (u0 + du + (d0 + dd)) = t - (du + dd) := by omega
          have htk : (ofBlocks ((du, dd) :: rest)).take t =
              List.replicate du .U ++ List.replicate dd .D ++
                (ofBlocks rest).take (t - (du + dd)) := by
            rw [ofBlocks_cons, List.take_append,
              List.take_of_length_le (by simp [List.length_append]; omega)]
            simp [List.length_append]
          rw [htk] at hu hd
          simp [List.count_append, List.count_replicate, hne1, hne2] at hu hd
          rw [ofBlocks_cons, List.length_append, List.length_append, List.length_replicate,
            List.length_replicate] at htlen
          obtain ⟨i, hi, h1, h2⟩ := (ofBlocks_take_eq_count_iff k rest (u0 + du) (d0 + dd)
            hrest hdyck' hdu' hlt').mp
            ⟨by omega, by rw [ht_eq]; omega, by rw [ht_eq]; omega⟩
          exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa [prefixSums_cons] using h1,
            by simpa [prefixSums_cons] using h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      cases i with
      | zero =>
        simp only [List.map_cons, prefixSums_cons, List.getElem_cons_zero] at h1 h2
        rw [show 2 * k - (u0 + d0) = du + dd by omega, ofBlocks_cons,
          List.take_left' (by simp [List.length_append])]
        refine ⟨by simp [List.length_append], ?_, ?_⟩ <;>
          simp [List.count_append, List.count_replicate, hne1, hne2, h1, h2]
      | succ j =>
        simp only [List.map_cons, prefixSums_cons, List.getElem_cons_succ] at h1 h2
        have hltU : u0 + du < k := by
          rw [← h1]; exact (pairwise_lt_prefixSums fun _ hm ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (hrest q hq).1).2 _
              (List.getElem_mem _)
        have hltD : d0 + dd < k := by
          rw [← h2]; exact (pairwise_lt_prefixSums fun _ hm ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (hrest q hq).2).2 _
              (List.getElem_mem _)
        obtain ⟨htlen, hu, hd⟩ := (ofBlocks_take_eq_count_iff k rest (u0 + du) (d0 + dd)
          hrest hdyck' hdu' (by omega)).mpr ⟨j, Nat.lt_of_succ_lt_succ hi, h1, h2⟩
        have htk : (ofBlocks ((du, dd) :: rest)).take (2 * k - (u0 + d0)) =
            List.replicate du .U ++ List.replicate dd .D ++
              (ofBlocks rest).take (2 * k - (u0 + du + (d0 + dd))) := by
          rw [ofBlocks_cons, List.take_append,
            List.take_of_length_le (by simp [List.length_append]; omega)]
          simp [List.length_append]; congr 1; omega
        rw [htk, ofBlocks_cons, List.length_append, List.length_append, List.length_replicate,
          List.length_replicate]
        refine ⟨by omega, ?_, ?_⟩ <;>
          (simp [List.count_append, List.count_replicate, hne1, hne2]; omega)

theorem starMotzkinOfDyck_take_count {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    ∀ m ≤ n - 1,
      ((starMotzkinOfDyck hn D).1.take m).count .down +
          ((starMotzkinOfDyck hn D).1.take m).count .star =
        ((Finset.Icc 1 m).filter (· ∈ ascentSeq D.1)).card ∧
      ((starMotzkinOfDyck hn D).1.take m).count .up +
          ((starMotzkinOfDyck hn D).1.take m).count .star =
        ((Finset.Icc 1 m).filter (· ∈ descentSeq D.1)).card
  | 0, _ => by simp
  | m + 1, hm => by
    have ⟨ih1, ih2⟩ := starMotzkinOfDyck_take_count hn D m (by omega)
    have hm_lt : m < (starMotzkinOfDyck hn D).1.length := by
      rw [(starMotzkinOfDyck hn D).2.1]; omega
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htake : (starMotzkinOfDyck hn D).1.take (m + 1) =
        (starMotzkinOfDyck hn D).1.take m ++ [(starMotzkinOfDyck hn D).1[m]'hm_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some]
    have hcard_ins : ∀ (L : List ℕ), ((Finset.Icc 1 (m + 1)).filter (· ∈ L)).card =
        ((Finset.Icc 1 m).filter (· ∈ L)).card + (if m + 1 ∈ L then 1 else 0) := fun L ↦ by
      rw [hIcc, Finset.filter_insert]; split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_Icc])]
      · simp
    have hr : 0 < rStep D.1 (m + 1) ↔ m + 1 ∈ ascentSeq D.1 := by
      rw [rStep_pos_iff_mem_ascentSeq, D.2]; exact ⟨(·.1), fun h ↦ ⟨h, by omega⟩⟩
    have hs : 0 < sStep D.1 (m + 1) ↔ m + 1 ∈ descentSeq D.1 := by
      rw [sStep_pos_iff_mem_descentSeq, D.2]; exact ⟨(·.1), fun h ↦ ⟨h, by omega⟩⟩
    rw [htake, List.count_append, List.count_append, List.count_append,
      starMotzkinOfDyck_getElem hn D m hm_lt, hcard_ins, hcard_ins]
    by_cases hrb : 0 < rStep D.1 (m + 1) <;> by_cases hsb : 0 < sStep D.1 (m + 1) <;>
      simp [hrb, hsb, hr.symm, hs.symm] <;> omega

private lemma card_filter_Icc_lt_getElem {L : List ℕ} (hpw : L.Pairwise (· < ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) {i : ℕ} (hi : i < L.length) :
    ((Finset.Icc 1 (L[i]'hi - 1)).filter (· ∈ L)).card = i := by
  have h1 : 1 ≤ L[i]'hi := hpos _ (List.getElem_mem hi)
  have hset : (L.filter (· < L[i]'hi)).toFinset = (Finset.Icc 1 (L[i]'hi - 1)).filter (· ∈ L) := by
    ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_Icc]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨⟨hpos x hx, by omega⟩, hx⟩, fun ⟨⟨_, hle⟩, hx⟩ ↦ ⟨hx, by omega⟩⟩
  rw [← hset, List.toFinset_card_of_nodup (hpw.nodup.filter _), length_filter_lt_getElem hpw hi]

/-- Return after `2 * k` steps (`1 ≤ k < n`) iff `M^*_D[k - 1] = .star` with balanced prefix. -/
theorem return_iff_starMotzkinOfDyck {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (D.1.toList.take (2 * k)).count .U = (D.1.toList.take (2 * k)).count .D ↔
      (starMotzkinOfDyck hn D).1[k - 1]? = some .star ∧
        ((starMotzkinOfDyck hn D).1.take (k - 1)).count .up =
          ((starMotzkinOfDyck hn D).1.take (k - 1)).count .down := by
  have hspec := dyckBlocks_dyckWord_spec D.1
  have ⟨hlen, _, _⟩ := dyckPathN_toList_spec D
  have htlen : 2 * k ≤ (ofBlocks (dyckBlocks D.1.toList)).length := by rw [hspec.1, hlen]; omega
  have hsum : (D.1.toList.take (2 * k)).count .U + (D.1.toList.take (2 * k)).count .D = 2 * k := by
    rw [dyckStep_count_U_add_count_D, List.length_take_of_le (by rw [hlen]; omega)]
  have hblocks : (D.1.toList.take (2 * k)).count .U = (D.1.toList.take (2 * k)).count .D ↔
      ∃ i, ∃ hi : i < (dyckBlocks D.1.toList).length,
        (ascentSeq D.1)[i]'(by
            rw [ascentSeq_eq_prefixSums, length_prefixSums, List.length_map]; exact hi) = k ∧
        (descentSeq D.1)[i]'(by
            rw [descentSeq_eq_prefixSums, length_prefixSums, List.length_map]; exact hi) = k := by
    have hiff := ofBlocks_take_eq_count_iff k (dyckBlocks D.1.toList) 0 0 hspec.2.1
      (fun m ↦ by rw [zero_add, zero_add, hspec.1]; exact D.1.count_D_le_count_U m)
      le_rfl (by omega)
    simp only [Nat.add_zero, Nat.sub_zero, hspec.1, ← ascentSeq_eq_prefixSums,
      ← descentSeq_eq_prefixSums] at hiff
    rw [← hiff, and_iff_right (by rw [← hspec.1]; exact htlen)]
    exact ⟨fun heq ↦ ⟨by omega, by omega⟩, fun ⟨hu, hd⟩ ↦ by omega⟩
  rw [hblocks]
  have hcnt := starMotzkinOfDyck_take_count hn D (k - 1) (by omega)
  have hget := starMotzkinOfDyck_getElem? hn D (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hget
  constructor
  · rintro ⟨i, hi, ha, hd⟩
    have hr := rStep_pos_iff_mem_ascentSeq.mpr ⟨ha ▸ List.getElem_mem _, by rw [D.2]; exact hkn⟩
    have hs := sStep_pos_iff_mem_descentSeq.mpr ⟨hd ▸ List.getElem_mem _, by rw [D.2]; exact hkn⟩
    have hcA := card_filter_Icc_lt_getElem (pairwise_lt_ascentSeq D.1)
      (fun _ h ↦ (mem_ascentSeq_pos_le h).1)
      (by rw [ascentSeq_eq_prefixSums, length_prefixSums, List.length_map]; exact hi)
    have hcD := card_filter_Icc_lt_getElem (pairwise_lt_descentSeq D.1)
      (fun _ h ↦ (mem_descentSeq_pos_le h).1)
      (by rw [descentSeq_eq_prefixSums, length_prefixSums, List.length_map]; exact hi)
    rw [ha] at hcA; rw [hd] at hcD
    refine ⟨by rw [hget]; simp [hr, hs], ?_⟩; rw [hcA] at hcnt; rw [hcD] at hcnt; omega
  · rintro ⟨hst, hbal⟩
    rw [hget, Option.some.injEq] at hst
    have hrs : 0 < rStep D.1 k ∧ 0 < sStep D.1 k := by
      by_cases hr : 0 < rStep D.1 k <;> by_cases hs : 0 < sStep D.1 k <;> simp [hr, hs] at hst ⊢
    set i := (ascentSeq D.1).idxOf k; set j := (descentSeq D.1).idxOf k
    have hiA : i < (ascentSeq D.1).length :=
      List.idxOf_lt_length_iff.mpr (rStep_pos_iff_mem_ascentSeq.mp hrs.1).1
    have hjD : j < (descentSeq D.1).length :=
      List.idxOf_lt_length_iff.mpr (sStep_pos_iff_mem_descentSeq.mp hrs.2).1
    have hcA := card_filter_Icc_lt_getElem (pairwise_lt_ascentSeq D.1)
      (fun _ h ↦ (mem_ascentSeq_pos_le h).1) hiA
    have hcD := card_filter_Icc_lt_getElem (pairwise_lt_descentSeq D.1)
      (fun _ h ↦ (mem_descentSeq_pos_le h).1) hjD
    rw [List.getElem_idxOf hiA] at hcA; rw [List.getElem_idxOf hjD] at hcD
    have hij : i = j := by rw [hcA, hcD] at hcnt; omega
    have hi_bs : i < (dyckBlocks D.1.toList).length := by
      rwa [← List.length_map Prod.fst, ← length_prefixSums 0, ← ascentSeq_eq_prefixSums]
    exact ⟨i, hi_bs, List.getElem_idxOf hiA, by simp only [hij]; exact List.getElem_idxOf hjD⟩

/-- Every nonempty Dyck path returns at least once (at its right endpoint). -/
theorem returnsCount_ge_one {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : 1 ≤ returnsCount D := by
  rw [returnsCount_def]
  refine Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩⟩
  have ⟨hlen, hU, hD⟩ := dyckPathN_toList_spec D
  rw [List.take_of_length_le (by omega), hU, hD]

/-- `returnsCount D` equals `1` plus the number of balanced star positions in `M^*_D`. -/
theorem returnsCount_eq_one_add_card_star_eq {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    returnsCount D = 1 +
      ((starIndices (starMotzkinOfDyck hn D).1).filter fun k ↦
        ((starMotzkinOfDyck hn D).1.take k).count .up =
          ((starMotzkinOfDyck hn D).1.take k).count .down).length := by
  classical
  let P : ℕ → Prop := fun k ↦
    (D.1.toList.take (2 * k)).count .U = (D.1.toList.take (2 * k)).count .D
  have hn_mem : n ∈ (Finset.Icc 1 n).filter P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩
    have ⟨hlen, hU, hD⟩ := dyckPathN_toList_spec D
    change (D.1.toList.take (2 * n)).count .U = (D.1.toList.take (2 * n)).count .D
    rw [List.take_of_length_le (by omega), hU, hD]
  have hsplit : (Finset.Icc 1 n).filter P = insert n ((Finset.Icc 1 (n - 1)).filter P) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hP⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, by omega⟩, hP⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hP⟩)
      · exact by simpa [Finset.mem_Icc] using Finset.mem_filter.mp hn_mem
      · exact ⟨⟨h1, by omega⟩, hP⟩
  have hnot : n ∉ (Finset.Icc 1 (n - 1)).filter P := by simp [Finset.mem_Icc]; omega
  rw [returnsCount_def, hsplit, Finset.card_insert_of_notMem hnot, Nat.add_comm 1]
  congr 1
  let L := (starIndices (starMotzkinOfDyck hn D).1).filter fun k ↦
    ((starMotzkinOfDyck hn D).1.take k).count .up =
      ((starMotzkinOfDyck hn D).1.take k).count .down
  rw [← List.toFinset_card_of_nodup ((pairwise_lt_starIndices _).nodup.filter _)]
  refine Finset.card_bij (fun k _ ↦ k - 1) ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    simpa [L, mem_starIndices_iff] using
      (return_iff_starMotzkinOfDyck hn D hk.1.1 (by omega)).mp hk.2
  · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
  · intro j hj
    simp only [List.mem_toFinset, List.mem_filter, mem_starIndices_iff, decide_eq_true_eq] at hj
    have hjlt : j < n - 1 := by
      rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hj.1).1
    refine ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by simp⟩
    exact (return_iff_starMotzkinOfDyck hn D (by omega) (by omega)).mpr (by simpa using hj)

/-- Any prefix of a star-Motzkin list has at most as many `.down`s as `.up`s. -/
theorem starMotzkin_take_down_le_up {w : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (k : ℕ) : (w.take k).count .down ≤ (w.take k).count .up := by
  obtain ⟨htake, _⟩ := eraseStars_take_drop w k
  have hlen : (eraseStars (w.take k)).length ≤ (eraseStars w).length := by
    have h := congrArg (List.length ∘ eraseStars) (List.take_append_drop k w)
    simp only [Function.comp_apply, eraseStars_append, List.length_append] at h; omega
  have hm := ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp hw)).1
    (eraseStars (w.take k)).length hlen
  rwa [← htake, count_eraseStars_down, count_eraseStars_up] at hm

/-- For any `M : StarMotzkinWord m` and star index `idx`, `countBeforeStar .down ≤ .up`. -/
theorem countBeforeStar_down_le_up {m : ℕ} (M : StarMotzkinWord m) (idx : ℕ) :
    countBeforeStar .down idx M.1 ≤ countBeforeStar .up idx M.1 := by
  rw [countBeforeStar_def, countBeforeStar_def]
  cases (starIndices M.1)[idx]? with
  | some k => exact starMotzkin_take_down_le_up M.2.2 k
  | none =>
    rw [← count_eraseStars_down, ← count_eraseStars_up,
      ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp M.2.2)).2]

theorem yStat_le_xStat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : yStat hn D ≤ xStat hn D := by
  rw [yStat_def, xStat_def]; exact countBeforeStar_down_le_up _ 0

theorem y2Stat_le_x2Stat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : y2Stat hn D ≤ x2Stat hn D := by
  rw [y2Stat_def, x2Stat_def]; exact countBeforeStar_down_le_up _ 1

/-- A single-star path has `returnsCount D = 1` or `returnsCount D = 2`. -/
theorem returnsCount_eq_one_or_two_of_starCount_one {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (hstar : (starMotzkinOfDyck hn D).1.count .star = 1) :
    returnsCount D = 1 ∨ returnsCount D = 2 := by
  have h1 := returnsCount_eq_one_add_card_star_eq hn D
  have hle : ((starIndices (starMotzkinOfDyck hn D).1).filter fun k ↦
      ((starMotzkinOfDyck hn D).1.take k).count .up =
        ((starMotzkinOfDyck hn D).1.take k).count .down).length ≤
      (starIndices (starMotzkinOfDyck hn D).1).length := List.length_filter_le _ _
  rw [starIndices_length, hstar] at hle; omega

/-- For single-star paths, `returnsCount D = 2 ↔ xStat hn D = yStat hn D`. -/
theorem returnsCount_eq_two_iff_xStat_eq_yStat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (hstar : (starMotzkinOfDyck hn D).1.count .star = 1) :
    returnsCount D = 2 ↔ xStat hn D = yStat hn D := by
  have hlen : (starIndices (starMotzkinOfDyck hn D).1).length = 1 := by
    rw [starIndices_length, hstar]
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp hlen
  have h0 : (starIndices (starMotzkinOfDyck hn D).1)[0]? = some k := by simp [hk]
  rw [xStat_def, yStat_def, countBeforeStar_of_getElem? h0, countBeforeStar_of_getElem? h0,
    returnsCount_eq_one_add_card_star_eq hn D, hk]
  by_cases hbal : ((starMotzkinOfDyck hn D).1.take k).count .up =
      ((starMotzkinOfDyck hn D).1.take k).count .down <;> simp [hbal]

/-- For single-star paths, `returnsCount D = 1 ↔ yStat hn D < xStat hn D`. -/
theorem returnsCount_eq_one_iff_yStat_lt_xStat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (hstar : (starMotzkinOfDyck hn D).1.count .star = 1) :
    returnsCount D = 1 ↔ yStat hn D < xStat hn D := by
  have h12 := returnsCount_eq_one_or_two_of_starCount_one hn D hstar
  have h2 := returnsCount_eq_two_iff_xStat_eq_yStat hn D hstar
  have hle := yStat_le_xStat hn D; omega

/-- A balanced prefix of a star-Motzkin list is star-Motzkin. -/
theorem isStarMotzkinList_take_of_balanced {w : List StarMotzkinStep} {k : ℕ}
    (hw : IsStarMotzkinList w) (hbal : (w.take k).count .up = (w.take k).count .down) :
    IsStarMotzkinList (w.take k) := by
  rw [isStarMotzkinList_iff, isMotzkinStepList_iff]
  refine ⟨fun j hj ↦ ?_, by rw [count_eraseStars_up, count_eraseStars_down, hbal]⟩
  obtain ⟨htake, _⟩ := eraseStars_take_drop w k
  have hm := ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp hw)).1 j (by
    have h := congrArg (List.length ∘ eraseStars) (List.take_append_drop k w)
    simp only [Function.comp_apply, eraseStars_append, List.length_append] at h; omega)
  rw [htake, List.take_take, min_eq_left hj]; exact hm

/-- A suffix after a balanced prefix of a star-Motzkin list is star-Motzkin. -/
theorem isStarMotzkinList_drop_of_balanced {w : List StarMotzkinStep} {k : ℕ}
    (hw : IsStarMotzkinList w) (hbal : (w.take k).count .up = (w.take k).count .down) :
    IsStarMotzkinList (w.drop k) := by
  have ht := isStarMotzkinList_take_of_balanced hw hbal
  rw [isStarMotzkinList_iff] at hw ht ⊢
  have hsp := congrArg eraseStars (List.take_append_drop k w); rw [eraseStars_append] at hsp
  exact isMotzkinStepList_remove_sublist (a := []) (by simpa [hsp] using hw) ht

/-- Suffix strictly after a balanced `.star` in a star-Motzkin list is star-Motzkin. -/
theorem isStarMotzkinList_drop_succ_of_star_balanced {w : List StarMotzkinStep} {k : ℕ}
    (hw : IsStarMotzkinList w) (hstar : w[k]? = some .star)
    (hbal : (w.take k).count .up = (w.take k).count .down) :
    IsStarMotzkinList (w.drop (k + 1)) := by
  have hd := isStarMotzkinList_drop_of_balanced hw hbal
  have hlt : k < w.length := (List.getElem?_eq_some_iff.mp hstar).1
  have hget : w[k]'hlt = .star := (List.getElem?_eq_some_iff.mp hstar).2
  rw [List.drop_eq_getElem_cons hlt, hget, isStarMotzkinList_iff, eraseStars_cons_star] at hd
  rwa [isStarMotzkinList_iff]

theorem map_motzkinStepToStar_eraseStars_of_count_star_zero :
    ∀ {w : List StarMotzkinStep}, w.count .star = 0 →
      (eraseStars w).map motzkinStepToStar = w ∧ (eraseStars w).length = w.length
  | [], _ => by simp
  | .star :: _, hw => by simp at hw
  | .up :: as, hw => by
    have ih := map_motzkinStepToStar_eraseStars_of_count_star_zero (w := as) (by simpa using hw)
    rw [← motzkinStepToStar_up, eraseStars_cons_motzkin]; simp [ih.1, ih.2]
  | .level :: as, hw => by
    have ih := map_motzkinStepToStar_eraseStars_of_count_star_zero (w := as) (by simpa using hw)
    rw [← motzkinStepToStar_level, eraseStars_cons_motzkin]; simp [ih.1, ih.2]
  | .down :: as, hw => by
    have ih := map_motzkinStepToStar_eraseStars_of_count_star_zero (w := as) (by simpa using hw)
    rw [← motzkinStepToStar_down, eraseStars_cons_motzkin]; simp [ih.1, ih.2]

/-- Single-star path with `returnsCount D = 2` splits around `*` into two `MotzkinListWord`s. -/
theorem singleStar_split_of_returnsCount_eq_two {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (hstar : (starMotzkinOfDyck hn D).1.count .star = 1) (hret : returnsCount D = 2) :
    ∃ (k : ℕ) (_ : k < n - 1) (M₁ : MotzkinListWord k) (M₂ : MotzkinListWord (n - 2 - k)),
      starIndices (starMotzkinOfDyck hn D).1 = [k] ∧
        (starMotzkinOfDyck hn D).1 =
          M₁.1.map motzkinStepToStar ++ [.star] ++ M₂.1.map motzkinStepToStar := by
  set w := (starMotzkinOfDyck hn D).1
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp (by rw [starIndices_length, hstar])
  have hmem : w[k]? = some .star := (mem_starIndices_iff w k).mp (by simp [hk])
  have hlt : k < n - 1 := by
    rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hmem).1
  have hget : w[k]'(by rw [(starMotzkinOfDyck hn D).2.1]; exact hlt) = .star :=
    (List.getElem?_eq_some_iff.mp hmem).2
  have hbal : (w.take k).count .up = (w.take k).count .down := by
    have hxy := (returnsCount_eq_two_iff_xStat_eq_yStat hn D hstar).mp hret
    have h0 : (starIndices w)[0]? = some k := by simp [hk]
    rwa [xStat_def, yStat_def, countBeforeStar_of_getElem? h0, countBeforeStar_of_getElem? h0]
      at hxy
  have hsp : w = w.take k ++ [.star] ++ w.drop (k + 1) := by
    have hlt' : k < w.length := by rw [(starMotzkinOfDyck hn D).2.1]; exact hlt
    calc w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
      _ = w.take k ++ (w[k]'hlt' :: w.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hlt']
      _ = w.take k ++ [.star] ++ w.drop (k + 1) := by simp [hget]
  have hcs : (w.take k).count .star = 0 ∧ (w.drop (k + 1)).count .star = 0 := by
    have h := congrArg (List.count .star) hsp
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at h; omega
  obtain ⟨hm1, hl1⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs.1
  obtain ⟨hm2, hl2⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs.2
  have hM1 := (isStarMotzkinList_iff _).mp
    (isStarMotzkinList_take_of_balanced (starMotzkinOfDyck hn D).2.2 hbal)
  have hM2 := (isStarMotzkinList_iff _).mp
    (isStarMotzkinList_drop_succ_of_star_balanced (starMotzkinOfDyck hn D).2.2 hmem hbal)
  have hlen1 : (eraseStars (w.take k)).length = k := by
    rw [hl1, List.length_take_of_le (by rw [(starMotzkinOfDyck hn D).2.1]; omega)]
  have hlen2 : (eraseStars (w.drop (k + 1))).length = n - 2 - k := by
    rw [hl2, List.length_drop, (starMotzkinOfDyck hn D).2.1]; omega
  refine ⟨k, hlt, ⟨eraseStars (w.take k), hlen1, hM1⟩,
    ⟨eraseStars (w.drop (k + 1)), hlen2, hM2⟩, hk, ?_⟩
  conv_lhs => rw [hsp, ← hm1, ← hm2]

end Papers.arxiv_2205_09686
