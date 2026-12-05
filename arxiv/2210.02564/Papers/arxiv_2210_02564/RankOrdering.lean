module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamaludin Dingle, "Optima and Simplicity in
   Nature", arXiv:2210.02564, https://arxiv.org/abs/2210.02564. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort

/-!
# Tie-Broken Descending Rank Ordering and Extremal Elements

Formalizes the finite-set enumeration ranking procedure (steps (i)-(iv) of Section 3) and the
optimization problem  of Kamaludin Dingle's preprint *"Optima and Simplicity in
Nature"* (`arXiv:2210.02564`).

## Main declarations

- `optLe`: tie-broken descending comparator on `(x, index)` pairs.
- `rankedList`: elements of a list sorted in descending order of an objective `f`, breaking ties
  by earlier appearance in the enumeration.
- `rankElem`, `optimalElem`, `worstElem`: guarded 1-indexed rank-`r` element $x^*_r$, optimal
  element $x^* = x^*_1$, and least-optimal element $x^*_{|\mathcal{X}|}$.
- `topRankList`, `topRankFinset`: top-`r` prefix list and finite subset $\mathcal{X}^r_f$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02564

section RankOrdering

/-- Tie-broken descending comparator on `(x, index)` pairs. -/
def optLe {α β : Type*} [LinearOrder β] (f : α → β) (a b : α × ℕ) : Bool :=
  decide (f b.1 < f a.1 ∨ (f b.1 = f a.1 ∧ a.2 ≤ b.2))

/-- Definitional characterization of `optLe`. -/
lemma optLe_def {α β : Type*} [LinearOrder β] (f : α → β) (a b : α × ℕ) :
    optLe f a b = decide (f b.1 < f a.1 ∨ (f b.1 = f a.1 ∧ a.2 ≤ b.2)) := by rfl

/-- Characterization of `optLe f a b = true`. -/
@[simp, grind =] lemma optLe_eq_true_iff {α β : Type*} [LinearOrder β] {f : α → β} {a b : α × ℕ} :
    optLe f a b = true ↔ f b.1 < f a.1 ∨ (f b.1 = f a.1 ∧ a.2 ≤ b.2) := by simp [optLe_def]

private lemma optLe_total {α β : Type*} [LinearOrder β] (f : α → β) (a b : α × ℕ) :
    optLe f a b = true ∨ optLe f b a = true := by
  rw [optLe_eq_true_iff, optLe_eq_true_iff]
  rcases lt_trichotomy (f a.1) (f b.1) with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases le_total a.2 b.2 with hab | hba
    · exact Or.inl (Or.inr ⟨h.symm, hab⟩)
    · exact Or.inr (Or.inr ⟨h, hba⟩)
  · exact Or.inl (Or.inl h)

private lemma optLe_trans {α β : Type*} [LinearOrder β] (f : α → β) {a b c : α × ℕ}
    (hab : optLe f a b = true) (hbc : optLe f b c = true) : optLe f a c = true := by
  rw [optLe_eq_true_iff] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h2.trans h1, h1'.trans h2'⟩

private lemma pairwise_zipIdx_mergeSort {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) :
    ((L.zipIdx).mergeSort (optLe f)).Pairwise (fun a b ↦ optLe f a b = true) :=
  List.pairwise_mergeSort (le := optLe f) (fun _ _ _ h1 h2 ↦ optLe_trans f h1 h2)
    (fun a b ↦ Bool.or_eq_true _ _ |>.mpr (optLe_total f a b)) L.zipIdx

private lemma pairwise_snd_ne_zipIdx {α : Type*} (L : List α) (k : ℕ) :
    (L.zipIdx k).Pairwise (fun a b ↦ a.2 ≠ b.2) := by
  induction L generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]; refine ⟨fun b hb ↦ ?_, ih (k + 1)⟩
    have hge : ∀ (ys : List α) (m : ℕ) (p : α × ℕ), p ∈ ys.zipIdx m → m ≤ p.2 := by
      intro ys; induction ys with
      | nil => intro m p hp; simp at hp
      | cons y ys' ihy =>
        intro m p hp; rw [List.zipIdx_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact le_rfl
        · exact Nat.le_of_succ_le (ihy (m + 1) p hp)
    have hlt := hge xs (k + 1) b hb; omega

private lemma eq_of_pairwise_zipIdx {α : Type*} {r : α × ℕ → α × ℕ → Prop}
    (hanti : ∀ a b : α × ℕ, a.2 ≠ b.2 → r a b → r b a → False)
    {l₁ l₂ : List (α × ℕ)} (hp : l₁.Perm l₂)
    (hp₁ : l₁.Pairwise (fun a b ↦ a.2 ≠ b.2)) (hp₂ : l₂.Pairwise (fun a b ↦ a.2 ≠ b.2))
    (hs₁ : l₁.Pairwise r) (hs₂ : l₂.Pairwise r) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a l₁' ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (hp.mem_iff.mp List.mem_cons_self)
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at hp hp₂ hs₂ ⊢
      exact ih hp.cons_inv hp₁.of_cons hp₂.of_cons hs₁.of_cons hs₂.of_cons
    | cons b s' =>
      exfalso; have hb_ne_snd : b.2 ≠ a.2 := List.rel_of_pairwise_cons hp₂ (by simp)
      rcases List.mem_cons.mp (hp.symm.mem_iff.mp List.mem_cons_self) with rfl | hb_l₁'
      · exact hb_ne_snd rfl
      · exact hanti a b (Ne.symm hb_ne_snd)
          (List.rel_of_pairwise_cons hs₁ hb_l₁') (List.rel_of_pairwise_cons hs₂ (by simp))

/-- Elements of `L` sorted in descending order of `f`, breaking ties by earlier position. -/
def rankedList {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) : List α :=
  ((L.zipIdx).mergeSort (optLe f)).map Prod.fst

/-- Definitional characterization of `rankedList`. -/
lemma rankedList_def {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) :
    rankedList f L = ((L.zipIdx).mergeSort (optLe f)).map Prod.fst := by rfl

/-- `rankedList f []` is `[]`. -/
@[simp, grind =] lemma rankedList_nil {α β : Type*} [LinearOrder β] (f : α → β) :
    rankedList f ([] : List α) = [] := by simp [rankedList_def]

/-- `rankedList f L` coincides with insertion-sorting `L.zipIdx` by `optLe f` and taking `Prod.fst`.
-/
theorem rankedList_eq_map_insertionSort {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) :
    rankedList f L =
      ((L.zipIdx).insertionSort (fun a b ↦ optLe f a b = true)).map Prod.fst := by
  have htot : Std.Total (fun a b : α × ℕ ↦ optLe f a b = true) := ⟨optLe_total f⟩
  have htr : IsTrans (α × ℕ) (fun a b ↦ optLe f a b = true) := ⟨fun _ _ _ ↦ optLe_trans f⟩
  have hpair_zip := pairwise_snd_ne_zipIdx L 0
  have hp₁ := List.mergeSort_perm L.zipIdx (optLe f)
  have hp₂ := List.perm_insertionSort (fun a b ↦ optLe f a b = true) L.zipIdx
  have heq : (L.zipIdx).mergeSort (optLe f) =
      (L.zipIdx).insertionSort (fun a b ↦ optLe f a b = true) := by
    refine eq_of_pairwise_zipIdx (fun a b hne hab hba ↦ ?_) (hp₁.trans hp₂.symm)
      ((hp₁.pairwise_iff (fun {_ _} h ↦ h.symm)).mpr hpair_zip)
      ((hp₂.pairwise_iff (fun {_ _} h ↦ h.symm)).mpr hpair_zip)
      (pairwise_zipIdx_mergeSort f L) (List.pairwise_insertionSort _ L.zipIdx)
    rw [optLe_eq_true_iff] at hab hba
    rcases hab with h1 | ⟨h1_eq, h1_le⟩ <;> rcases hba with h2 | ⟨h2_eq, h2_le⟩
    · exact lt_asymm h1 h2
    · exact lt_irrefl _ (h2_eq.symm ▸ h1)
    · exact lt_irrefl _ (h1_eq.symm ▸ h2)
    · exact hne (le_antisymm h1_le h2_le)
  rw [rankedList_def, heq]

/-- `rankedList f L` is a permutation of `L`. -/
theorem rankedList_perm {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) :
    (rankedList f L).Perm L := by
  rw [rankedList_def]; simpa using (List.mergeSort_perm L.zipIdx (optLe f)).map Prod.fst

/-- `rankedList f L` has the same length as `L`. -/
@[simp, grind =] lemma rankedList_length {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) :
    (rankedList f L).length = L.length := (rankedList_perm f L).length_eq

/-- If `L` has no duplicates, then `rankedList f L` has no duplicates. -/
theorem rankedList_nodup {α β : Type*} [LinearOrder β] (f : α → β) {L : List α}
    (hL : L.Nodup) : (rankedList f L).Nodup := (rankedList_perm f L).nodup_iff.mpr hL

/-- `rankedList f L` is antitone with respect to `f`. -/
theorem rankedList_antitone {α β : Type*} [LinearOrder β] (f : α → β) (L : List α)
    {i j : ℕ} (hij : i ≤ j) (hj : j < (rankedList f L).length) :
    f (rankedList f L)[j] ≤ f (rankedList f L)[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hj' : j < ((L.zipIdx).mergeSort (optLe f)).length := by simpa [rankedList_def] using hj
    have hopt := (List.pairwise_iff_getElem.mp (pairwise_zipIdx_mergeSort f L))
      i j (hlt.trans hj') hj' hlt
    rw [optLe_eq_true_iff] at hopt; simp only [rankedList_def, List.getElem_map]
    rcases hopt with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h

/-- Tie-breaking for `rankedList`: equal-value elements preserve earlier list indices. -/
theorem rankedList_tie_break {α β : Type*} [LinearOrder β] (f : α → β) (L : List α)
    {i j : ℕ} (hij : i < j) (hj : j < L.length) (hf : f L[i] = f L[j]) :
    ∃ (p q : ℕ) (hp : p < ((L.zipIdx).mergeSort (optLe f)).length)
      (hq : q < ((L.zipIdx).mergeSort (optLe f)).length),
      p < q ∧ ((L.zipIdx).mergeSort (optLe f))[p] = (L[i], i) ∧
      ((L.zipIdx).mergeSort (optLe f))[q] = (L[j], j) := by
  have hperm := List.mergeSort_perm L.zipIdx (optLe f)
  have hzip : ∀ (k : ℕ) (hk : k < L.length),
      ∃ p, ∃ hp : p < ((L.zipIdx).mergeSort (optLe f)).length,
        ((L.zipIdx).mergeSort (optLe f))[p] = (L[k], k) := fun k hk ↦
    List.mem_iff_getElem.mp (hperm.mem_iff.mpr
      ((by simp : L.zipIdx[k]'(by simpa using hk) = (L[k]'hk, k)) ▸
        List.getElem_mem (by simpa using hk)))
  obtain ⟨p, hp, hxp⟩ := hzip i (hij.trans hj); obtain ⟨q, hq, hxq⟩ := hzip j hj
  refine ⟨p, q, hp, hq, ?_, hxp, hxq⟩
  by_contra hnpq; rcases eq_or_lt_of_le (not_lt.mp hnpq) with rfl | hqp
  · have hsnd := congr_arg Prod.snd (hxp.symm.trans hxq); dsimp only at hsnd; omega
  · have hopt := (List.pairwise_iff_getElem.mp (pairwise_zipIdx_mergeSort f L)) q p hq hp hqp
    rw [hxp, hxq, optLe_eq_true_iff] at hopt
    rcases hopt with hlt | ⟨_, _⟩
    · rw [hf] at hlt; exact lt_irrefl _ hlt
    · omega

/-- Guarded 1-indexed rank-`r` element $x^*_r$ of `L` with respect to `f`. -/
def rankElem {α β : Type*} [LinearOrder β] (f : α → β) (L : List α)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length) : α :=
  (rankedList f L)[r - 1]'(by rw [rankedList_length]; omega)

/-- Definitional characterization of `rankElem`. -/
lemma rankElem_def {α β : Type*} [LinearOrder β] (f : α → β) (L : List α)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length) :
    rankElem f L r hr1 hr2 = (rankedList f L)[r - 1]'(by rw [rankedList_length]; omega) := by rfl

/-- Every rank-`r` element `rankElem f L r hr1 hr2` belongs to `L`. -/
theorem rankElem_mem {α β : Type*} [LinearOrder β] (f : α → β) (L : List α)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ L.length) : rankElem f L r hr1 hr2 ∈ L :=
  (rankedList_perm f L).mem_iff.mp (List.getElem_mem _)

/-- Optimal element $x^* = x^*_1$ maximizing `f` over a nonempty list `L`. -/
def optimalElem {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ []) : α :=
  rankElem f L 1 (by omega) (List.length_pos_of_ne_nil hL)

/-- Definitional characterization of `optimalElem`. -/
lemma optimalElem_def {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ []) :
    optimalElem f L hL = rankElem f L 1 (by omega) (List.length_pos_of_ne_nil hL) := by rfl

/-- `optimalElem f L hL` belongs to `L`. -/
theorem optimalElem_mem {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ []) :
    optimalElem f L hL ∈ L := rankElem_mem f L 1 (by omega) (List.length_pos_of_ne_nil hL)

/-- Optimality: for every `x ∈ L`, `f x ≤ f (optimalElem f L hL)`. -/
theorem le_optimalElem {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ [])
    {x : α} (hx : x ∈ L) : f x ≤ f (optimalElem f L hL) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((rankedList_perm f L).mem_iff.mpr hx)
  simpa [optimalElem_def, rankElem_def] using rankedList_antitone f L (Nat.zero_le j) hj

/-- If `x ∈ L` strictly beats every other element of `L`, then `optimalElem f L hL = x`. -/
theorem optimalElem_eq_of_strict_max {α β : Type*} [LinearOrder β] (f : α → β) (L : List α)
    (hL : L ≠ []) {x : α} (hx : x ∈ L) (hmax : ∀ y ∈ L, y ≠ x → f y < f x) :
    optimalElem f L hL = x := by
  by_contra hne
  have hle := le_optimalElem f L hL hx
  have hlt := hmax (optimalElem f L hL) (optimalElem_mem f L hL) hne
  exact not_lt_of_ge hle hlt

/-- Least-optimal element $x^*_{|\mathcal{X}|}$ minimizing `f` over a nonempty list `L`. -/
def worstElem {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ []) : α :=
  rankElem f L L.length (List.length_pos_of_ne_nil hL) le_rfl

/-- Definitional characterization of `worstElem`. -/
lemma worstElem_def {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ []) :
    worstElem f L hL = rankElem f L L.length (List.length_pos_of_ne_nil hL) le_rfl := by rfl

/-- `worstElem f L hL` belongs to `L`. -/
theorem worstElem_mem {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ []) :
    worstElem f L hL ∈ L := rankElem_mem f L L.length (List.length_pos_of_ne_nil hL) le_rfl

/-- Least-optimality: for every `x ∈ L`, `f (worstElem f L hL) ≤ f x`. -/
theorem worstElem_le {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (hL : L ≠ [])
    {x : α} (hx : x ∈ L) : f (worstElem f L hL) ≤ f x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((rankedList_perm f L).mem_iff.mpr hx)
  have hpos := List.length_pos_of_ne_nil hL
  have hlast : L.length - 1 < (rankedList f L).length := by rw [rankedList_length]; omega
  rw [rankedList_length] at hi
  simpa [worstElem_def, rankElem_def] using rankedList_antitone f L (by omega) hlast

/-- If `x ∈ L` is strictly worse than every other element of `L`, then `worstElem f L hL = x`. -/
theorem worstElem_eq_of_strict_min {α β : Type*} [LinearOrder β] (f : α → β) (L : List α)
    (hL : L ≠ []) {x : α} (hx : x ∈ L) (hmin : ∀ y ∈ L, y ≠ x → f x < f y) :
    worstElem f L hL = x := by
  by_contra hne
  have hle := worstElem_le f L hL hx
  have hlt := hmin (worstElem f L hL) (worstElem_mem f L hL) hne
  exact not_lt_of_ge hle hlt

/-- Prefix of the top `r` rank-ordered elements of `L` under `f`. -/
def topRankList {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (r : ℕ) : List α :=
  (rankedList f L).take r

/-- Definitional characterization of `topRankList`. -/
lemma topRankList_def {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) (r : ℕ) :
    topRankList f L r = (rankedList f L).take r := by rfl

/-- `topRankList f L 0` is `[]`. -/
@[simp, grind =] lemma topRankList_zero {α β : Type*} [LinearOrder β] (f : α → β) (L : List α) :
    topRankList f L 0 = [] := by simp [topRankList_def]

/-- Characterization of membership in `topRankList f L r`. -/
theorem mem_topRankList_iff_exists_rank {α β : Type*} [LinearOrder β]
    (f : α → β) (L : List α) (r : ℕ) {x : α} :
    x ∈ topRankList f L r ↔ ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ min r L.length),
      x = rankElem f L k hk1 (hk2.trans (min_le_right r L.length)) := by
  rw [topRankList_def, List.mem_iff_getElem]
  have hlen : ((rankedList f L).take r).length = min r L.length := by
    rw [List.length_take, rankedList_length]
  refine ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨i + 1, by omega, hlen ▸ hi, ?_⟩,
    fun ⟨k, hk1, hk2, hxk⟩ ↦ ⟨k - 1, by omega, ?_⟩⟩
  · rw [← hxi, rankElem_def, List.getElem_take]; rfl
  · rw [hxk, rankElem_def, List.getElem_take]

/-- Finite set $\mathcal{X}^r_f$ of the top `r` rank-ordered elements of `L` under `f`. -/
def topRankFinset {α β : Type*} [DecidableEq α] [LinearOrder β]
    (f : α → β) (L : List α) (r : ℕ) : Finset α := (topRankList f L r).toFinset

/-- Definitional characterization of `topRankFinset`. -/
lemma topRankFinset_def {α β : Type*} [DecidableEq α] [LinearOrder β]
    (f : α → β) (L : List α) (r : ℕ) :
    topRankFinset f L r = (topRankList f L r).toFinset := by rfl

/-- `topRankFinset f L 0` is `∅`. -/
@[simp, grind =] lemma topRankFinset_zero {α β : Type*} [DecidableEq α] [LinearOrder β]
    (f : α → β) (L : List α) : topRankFinset f L 0 = ∅ := by simp [topRankFinset_def]

/-- Membership in `topRankFinset f L r` coincides with membership in `topRankList f L r`. -/
@[simp, grind =] theorem mem_topRankFinset {α β : Type*} [DecidableEq α] [LinearOrder β]
    {f : α → β} {L : List α} {r : ℕ} {x : α} :
    x ∈ topRankFinset f L r ↔ x ∈ topRankList f L r := by
  simp [topRankFinset_def]

/-- `topRankFinset f L r` is a subset of `L.toFinset`. -/
theorem topRankFinset_subset {α β : Type*} [DecidableEq α] [LinearOrder β]
    (f : α → β) (L : List α) (r : ℕ) : topRankFinset f L r ⊆ L.toFinset := fun _ hx ↦
  List.mem_toFinset.mpr ((rankedList_perm f L).mem_iff.mp
    (List.mem_of_mem_take (List.mem_toFinset.mp hx)))

/-- For a duplicate-free list `L` and `r ≤ L.length`, `topRankFinset f L r` has cardinality `r`. -/
theorem card_topRankFinset_of_nodup {α β : Type*} [DecidableEq α] [LinearOrder β]
    (f : α → β) {L : List α} (hL : L.Nodup) {r : ℕ} (hr : r ≤ L.length) :
    (topRankFinset f L r).card = r := by
  rw [topRankFinset_def, topRankList_def,
    List.toFinset_card_of_nodup (rankedList_nodup f hL).take,
    List.length_take, rankedList_length, min_eq_left hr]

/-- For a nonempty list `L`, `topRankFinset f L 1` is `{optimalElem f L hL}`. -/
@[simp, grind =] theorem topRankFinset_one {α β : Type*} [DecidableEq α] [LinearOrder β]
    (f : α → β) (L : List α) (hL : L ≠ []) :
    topRankFinset f L 1 = {optimalElem f L hL} := by
  have hpos : 0 < (rankedList f L).length := by
    rw [rankedList_length]; exact List.length_pos_of_ne_nil hL
  rcases hcons : rankedList f L with _ | ⟨a, tl⟩
  · simp [hcons] at hpos
  · have ha : a = optimalElem f L hL := by
      simp [optimalElem_def, rankElem_def, hcons]
    rw [topRankFinset_def, topRankList_def, hcons, List.take_succ_cons, List.take_zero, ha]
    simp

end RankOrdering

end Papers.arxiv_2210_02564

end
