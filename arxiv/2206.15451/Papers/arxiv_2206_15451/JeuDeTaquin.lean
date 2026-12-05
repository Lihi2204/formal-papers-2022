module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nohra Hage, "A super
   Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson
   rule", arXiv:2206.15451, https://arxiv.org/abs/2206.15451v3, DOI:
   https://doi.org/10.1007/s10801-026-01524-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15451.PlacticMonoid

/-!
# The Super Jeu de Taquin, Rectification, and Reverse Sliding

Formalization of Section 2.1 (inner/outer corners) and Section 2.4 (`SS:SuperJeuDeTaquin`,
`SSS:ReverseSlidings`, `SSS:InsertionsSuperJeuDeTaquin`) of Nohra Hage, "A super
Robinson-Schensted-Knuth correspondence with symmetry and the super Littlewood-Richardson rule"
(`arXiv:2206.15451`), under standard Lean axioms:

1. **Corners**: `IsInnerCorner`, `exists_isInnerCorner_of_ne_bot`, `eraseInnerCorner`,
   `IsOuterCorner`, `IsEmptyOuterCorner`.
2. **Forward and reverse sliding**: `PuncturedSkewTableau`, `forwardSlideStep`, `forwardSlide`,
   `colReading_forwardSlide_rel`, `reverseSlideStep`, `reverseSlide`, `reverseSlide_forwardSlide`,
   `forwardSlide_reverseSlide`.
3. **Rectification and skew insertion product**: `rectify`, `colReading_rectify_rel`,
   `ForwardSlideSeq`, `rectify_eq_of_slide_seq`, `superJeuDeTaquinPlactic`
   (`P:SuperJeuDeTaquinPlactic`), `rectify_exSkewTableau` (`Ex:SuperJeuDeTaquin`),
   `skewTableauMul`, `skewTableauMul_eq_rectify_concat`.

## Main declarations

- `Papers.arxiv_2206_15451.IsInnerCorner`, `Papers.arxiv_2206_15451.eraseInnerCorner`,
  `Papers.arxiv_2206_15451.IsOuterCorner`, `Papers.arxiv_2206_15451.IsEmptyOuterCorner`
- `Papers.arxiv_2206_15451.PuncturedSkewTableau`,
  `Papers.arxiv_2206_15451.forwardSlideStep`, `Papers.arxiv_2206_15451.forwardSlide`,
  `Papers.arxiv_2206_15451.reverseSlideStep`, `Papers.arxiv_2206_15451.reverseSlide`,
  `Papers.arxiv_2206_15451.reverseSlide_forwardSlide`,
  `Papers.arxiv_2206_15451.forwardSlide_reverseSlide`
- `Papers.arxiv_2206_15451.rectify`, `Papers.arxiv_2206_15451.ForwardSlideSeq`,
  `Papers.arxiv_2206_15451.rectify_eq_of_slide_seq`,
  `Papers.arxiv_2206_15451.superJeuDeTaquinPlactic`,
  `Papers.arxiv_2206_15451.rectify_exSkewTableau`,
  `Papers.arxiv_2206_15451.skewTableauMul`,
  `Papers.arxiv_2206_15451.skewTableauMul_eq_rectify_concat`

## Source correspondence

- `SuperRSK.tex`: Section 2.1 lines 324--326 (inner and outer
  corners), Section 2.4 `SS:SuperJeuDeTaquin` (`P:SuperJeuDeTaquinPlactic`,
  `Ex:SuperJeuDeTaquin`, `SSS:ReverseSlidings`, `SSS:InsertionsSuperJeuDeTaquin`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

section SliceHelpers

variable {α : Type*}

private def colSlice (f : ℕ → ℕ → Option α) (j start len : ℕ) : List α :=
  (List.range' start len).reverse.filterMap fun i ↦ f i j
private def entrySlice (f : ℕ → ℕ → Option α) (j lo hi : ℕ) : List α :=
  (List.range' lo (hi - lo)).filterMap fun i ↦ f i j
private theorem colSlice_one (f : ℕ → ℕ → Option α) (j start : ℕ) :
    colSlice f j start 1 = (f start j).toList := by
  simp only [colSlice, List.range'_one, List.reverse_singleton, List.filterMap_cons,
    List.filterMap_nil]
  cases f start j <;> rfl
private theorem colSlice_add (f : ℕ → ℕ → Option α) (j start a b : ℕ) :
    colSlice f j start (a + b) = colSlice f j (start + a) b ++ colSlice f j start a := by
  have hr := (List.range'_append (s := start) (m := a) (n := b) (step := 1)).symm
  rw [Nat.one_mul] at hr
  rw [colSlice, colSlice, colSlice, hr, List.reverse_append, List.filterMap_append]
private theorem colSlice_split_zero (f : ℕ → ℕ → Option α) (j a b : ℕ) (h : a ≤ b) :
    colSlice f j 0 b = colSlice f j a (b - a) ++ colSlice f j 0 a := by
  conv_lhs => rw [show b = a + (b - a) by omega]
  rw [colSlice_add, Nat.zero_add]
private theorem colSlice_eq_nil {f : ℕ → ℕ → Option α} {j start len : ℕ}
    (h : ∀ i, start ≤ i → i < start + len → f i j = none) : colSlice f j start len = [] :=
  List.filterMap_eq_nil_iff.mpr fun i hi ↦
    let hm := List.mem_range'_1.mp (List.mem_reverse.mp hi); h i hm.1 hm.2
private theorem colSlice_congr {f g : ℕ → ℕ → Option α} {j start len : ℕ}
    (h : ∀ i, start ≤ i → i < start + len → f i j = g i j) :
    colSlice f j start len = colSlice g j start len :=
  List.filterMap_congr fun i hi ↦
    let hm := List.mem_range'_1.mp (List.mem_reverse.mp hi); h i hm.1 hm.2
private theorem colSlice_eq_reverse_entrySlice (f : ℕ → ℕ → Option α) (j lo hi : ℕ) :
    colSlice f j lo (hi - lo) = (entrySlice f j lo hi).reverse := by
  rw [colSlice, entrySlice, List.filterMap_reverse]
private theorem mem_entrySlice {f : ℕ → ℕ → Option α} {j lo hi : ℕ} {x : α} (hle : lo ≤ hi) :
    x ∈ entrySlice f j lo hi ↔ ∃ i, lo ≤ i ∧ i < hi ∧ f i j = some x := by
  simp only [entrySlice, List.mem_filterMap, List.mem_range'_1, Nat.add_sub_of_le hle]
  exact ⟨fun ⟨i, ⟨h1, h2⟩, hf⟩ ↦ ⟨i, h1, h2, hf⟩, fun ⟨i, h1, h2, hf⟩ ↦ ⟨i, ⟨h1, h2⟩, hf⟩⟩
private theorem filterMap_length_of_isSome {β : Type*} (l : List β) (g : β → Option α)
    (h : ∀ x ∈ l, (g x).isSome) : (l.filterMap g).length = l.length := by
  induction l with | nil => rfl | cons a l ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    simp [hv, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
private theorem filterMap_getElem_of_isSome {β : Type*} (l : List β) (g : β → Option α)
    (h : ∀ x ∈ l, (g x).isSome) (k : ℕ) (hk : k < (l.filterMap g).length) :
    g (l[k]'(filterMap_length_of_isSome l g h ▸ hk)) = some (l.filterMap g)[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    cases k with | zero => simp [hv] | succ k =>
      simpa [hv] using ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) k (by simpa [hv] using hk)
private theorem entrySlice_length {f : ℕ → ℕ → Option α} {j lo hi : ℕ}
    (h : ∀ i, lo ≤ i → i < hi → (f i j).isSome) : (entrySlice f j lo hi).length = hi - lo := by
  rw [entrySlice, filterMap_length_of_isSome, List.length_range']
  intro i hi'; have hm := List.mem_range'_1.mp hi'; exact h i hm.1 (by omega)
private theorem entrySlice_getElem {f : ℕ → ℕ → Option α} {j lo hi : ℕ}
    (h : ∀ i, lo ≤ i → i < hi → (f i j).isSome) (k : ℕ) (hk : k < (entrySlice f j lo hi).length) :
    f (lo + k) j = some (entrySlice f j lo hi)[k] := by
  have hget := filterMap_getElem_of_isSome (List.range' lo (hi - lo)) (fun i ↦ f i j)
    (fun i hi' ↦ let hm := List.mem_range'_1.mp hi'; h i hm.1 (by omega)) k hk
  rwa [List.getElem_range', Nat.one_mul] at hget
private theorem range'_0_eq_range (n : ℕ) : List.range' 0 n = List.range n := by
  induction n with | zero => rfl | succ n ih =>
    rw [List.range'_concat, List.range_succ, ih, Nat.zero_add, Nat.one_mul]
private def moveEntry (f : ℕ → ℕ → Option α) (dst src : ℕ × ℕ) (val : α) (i j : ℕ) : Option α :=
  if (i, j) = dst then some val else if (i, j) = src then none else f i j
private theorem moveEntry_dst (f : ℕ → ℕ → Option α) (dst src : ℕ × ℕ) (val : α) :
    moveEntry f dst src val dst.1 dst.2 = some val := by simp [moveEntry]
private theorem moveEntry_other (f : ℕ → ℕ → Option α) {dst src : ℕ × ℕ} {i j : ℕ}
    (h₁ : (i, j) ≠ dst) (h₂ : (i, j) ≠ src) (val : α) :
    moveEntry f dst src val i j = f i j := by simp [moveEntry, h₁, h₂]
private theorem moveEntry_eq_some_of_ne_dst {f : ℕ → ℕ → Option α} {dst src : ℕ × ℕ} {val a : α}
    {i j : ℕ} (hne : (i, j) ≠ dst) (h : moveEntry f dst src val i j = some a) :
    (i, j) ≠ src ∧ f i j = some a := by
  rw [moveEntry, ite_eq_right hne] at h
  by_cases hs : (i, j) = src
  · rw [ite_eq_left hs] at h; cases h
  · rw [ite_eq_right hs] at h; exact ⟨hs, h⟩
private theorem pair_ne_fst {a b c d : ℕ} (h : a ≠ c) : (a, b) ≠ (c, d) :=
  fun heq ↦ h (congrArg Prod.fst heq)
private theorem pair_ne_snd {a b c d : ℕ} (h : b ≠ d) : (a, b) ≠ (c, d) :=
  fun heq ↦ h (congrArg Prod.snd heq)
private def twoColRows : List α → List α → List (List α)
  | [], _ => [] | a :: ps, [] => [a] :: twoColRows ps []
  | a :: ps, b :: qs => [a, b] :: twoColRows ps qs
private theorem twoColRows_nil_right (p : List α) : twoColRows p [] = p.map ([·]) := by
  induction p with | nil => rfl | cons a ps ih => simp [twoColRows, ih]
private theorem twoColRows_append {p₁ p₂ q₁ q₂ : List α} (hlen : p₁.length = q₁.length) :
    twoColRows (p₁ ++ p₂) (q₁ ++ q₂) = twoColRows p₁ q₁ ++ twoColRows p₂ q₂ := by
  induction p₁ generalizing q₁ with
  | nil => cases q₁ with | nil => rfl | cons _ _ => simp at hlen
  | cons a p₁ ih => cases q₁ with
    | nil => simp at hlen | cons b q₁ => simpa [twoColRows] using ih (by simpa using hlen)
end SliceHelpers
section TwoColPlactic
variable {α : Type*} [LinearOrder α]
private theorem superRS_fst_append_eq_foldl (ε : α → ZMod 2) (u v : List α) :
    (superRS ε (u ++ v)).1 = v.foldl (fun r x ↦ superRowInsert ε x r) (superRS ε u).1 := by
  induction v using List.reverseRecOn with | nil => simp | append_singleton v x ih =>
    rw [← List.append_assoc, superRS_append_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih]
private theorem superRowInsert_singleCol (ε : α → ZMod 2) (x : α) (p : List α)
    (hxp : ∀ z ∈ p, superColRel ε x z) (hp : p.Pairwise (superColRel ε)) :
    superRowInsert ε x (p.map ([·])) = (x :: p).map ([·]) := by
  induction p generalizing x with | nil => simp [superRowInsert_nil] | cons a p ih =>
    have hb : superRowBump ε x [a] = ([x], some a) :=
      superRowBump_cons_of_colRel [] (hxp a List.mem_cons_self)
    rw [List.map_cons, superRowInsert_cons_of_eq_some ε _ (congrArg Prod.snd hb),
      congrArg Prod.fst hb, ih a (List.pairwise_cons.mp hp).1 (List.pairwise_cons.mp hp).2]; rfl
private theorem superRS_fst_reverse_col (ε : α → ZMod 2) (p : List α)
    (hp : p.Pairwise (superColRel ε)) : (superRS ε p.reverse).1 = p.map ([·]) := by
  induction p with | nil => simp | cons a p ih =>
    have hpa := List.pairwise_cons.mp hp
    rw [List.reverse_cons, superRS_append_singleton, ih hpa.2,
      superRowInsert_singleCol ε a p hpa.1 hpa.2]
private theorem superRowInsert_twoCol_col1 (ε : α → ZMod 2) :
    ∀ (p q : List α) (b : α) (hlt : q.length < p.length),
      (∀ z ∈ q, superColRel ε b z) → q.Pairwise (superColRel ε) →
      (∀ i (hi : i < q.length), superRowRel ε (p[i]'(hi.trans hlt)) q[i]) →
      superRowRel ε (p[0]'(Nat.zero_lt_of_lt hlt)) b →
      (∀ i (hi : i + 1 < q.length), superRowRel ε (p[i + 1]'(hi.trans hlt)) q[i]) →
      (∀ (hq : 0 < q.length),
        superRowRel ε (p[q.length]'hlt) (q[q.length - 1]'(by omega))) →
      superRowInsert ε b (twoColRows p q) = twoColRows p (b :: q) := by
  intro p; induction p with | nil => intro q _ hlt; simp at hlt | cons a p ih =>
    intro q b hlt hbq hq hrow hb0 hrow1 hlast
    have hab : superRowRel ε a b := by simpa using hb0
    cases q with
    | nil =>
      have hb : superRowBump ε b [a] = ([a, b], none) := by
        simpa using superRowBump_of_forall_rowRel ε b [a] (by simpa using hab)
      rw [twoColRows, superRowInsert_cons_of_eq_none ε _ (congrArg Prod.snd hb),
        congrArg Prod.fst hb, twoColRows]
    | cons c q =>
      have hb : superRowBump ε b [a, c] = ([a, b], some c) := by
        rw [superRowBump_cons_of_rowRel _ hab,
          superRowBump_cons_of_colRel [] (hbq c List.mem_cons_self)]
      have hlen' : q.length < p.length := by simpa using hlt
      have hq' := List.pairwise_cons.mp hq
      have hc0 : superRowRel ε (p[0]'(Nat.zero_lt_of_lt hlen')) c := by
        cases q with | nil => simpa using hlast (Nat.zero_lt_succ 0) | cons _ _ =>
          simpa using hrow1 0 (by simp)
      rw [twoColRows, superRowInsert_cons_of_eq_some ε _ (congrArg Prod.snd hb),
        congrArg Prod.fst hb, ih q c hlen' hq'.1 hq'.2
          (fun i hi ↦ by simpa using hrow (i + 1) (Nat.succ_lt_succ hi)) hc0
          (fun i hi ↦ by simpa using hrow1 (i + 1) (by simp; omega)) fun hqpos ↦ by
            have h := hlast (Nat.zero_lt_succ _)
            cases q with | nil => simp at hqpos | cons _ _ => simpa using h]; rfl
private theorem superRowInsert_twoCol_col0 (ε : α → ZMod 2) (z : α) :
    ∀ (p q : List α), p.length = q.length → (∀ x ∈ p, superColRel ε z x) →
      p.Pairwise (superColRel ε) →
      superRowInsert ε z (twoColRows p q) = twoColRows (z :: p) q := by
  intro p; induction p generalizing z with
  | nil => intro q hlen _ _; cases q with
    | nil => simp [twoColRows, superRowInsert_nil] | cons _ _ => simp at hlen
  | cons x p ih => intro q hlen hzp hp; cases q with | nil => simp at hlen | cons u q =>
      have hb : superRowBump ε z [x, u] = ([z, u], some x) :=
        superRowBump_cons_of_colRel [u] (hzp x List.mem_cons_self)
      rw [twoColRows, superRowInsert_cons_of_eq_some ε _ (congrArg Prod.snd hb),
        congrArg Prod.fst hb, ih x q (by simpa using hlen) (List.pairwise_cons.mp hp).1
        (List.pairwise_cons.mp hp).2]; rfl
private theorem superRowInsert_twoCol_step_pair (ε : α → ZMod 2) :
    ∀ (p q : List α) (b y : α) (rest : List (List α)) (hlen : p.length = q.length + 1),
      (∀ i (hi : i < p.length), superRowRel ε p[i] ((b :: q)[i]'(by simp; omega))) →
      (b :: q ++ [y]).Pairwise (superColRel ε) →
      superRowInsert ε b (twoColRows p (q ++ [y]) ++ rest) =
        twoColRows p (b :: q) ++ superRowInsert ε y rest := by
  intro p; induction p with | nil => intro q _ _ _ hlen; simp at hlen | cons a p ih =>
    intro q b y rest hlen hrow hcol
    have hab : superRowRel ε a b := by simpa using hrow 0 (Nat.zero_lt_succ _)
    cases q with
    | nil => cases p with | cons _ _ => simp at hlen | nil =>
        have hb : superRowBump ε b [a, y] = ([a, b], some y) := by
          rw [superRowBump_cons_of_rowRel _ hab,
            superRowBump_cons_of_colRel [] ((List.pairwise_cons.mp hcol).1 y (by simp))]
        simp only [List.nil_append, twoColRows, List.cons_append]
        rw [superRowInsert_cons_of_eq_some ε rest (congrArg Prod.snd hb), congrArg Prod.fst hb]
    | cons c q =>
      have hb : superRowBump ε b [a, c] = ([a, b], some c) := by
        rw [superRowBump_cons_of_rowRel _ hab,
          superRowBump_cons_of_colRel [] ((List.pairwise_cons.mp hcol).1 c (by simp))]
      simp only [List.cons_append, twoColRows]
      rw [superRowInsert_cons_of_eq_some ε _ (congrArg Prod.snd hb), congrArg Prod.fst hb]
      simpa [twoColRows] using congrArg ([a, b] :: ·) (ih q c y rest (by simpa using hlen)
        (fun i hi ↦ by simpa using hrow (i + 1) (Nat.succ_lt_succ hi))
        (List.pairwise_cons.mp hcol).2)
private theorem foldl_superRowInsert_twoCol (ε : α → ZMod 2) (p q : List α)
    (hlen : q.length ≤ p.length) (hp : p.Pairwise (superColRel ε))
    (hq : q.Pairwise (superColRel ε))
    (hrow : ∀ i (hi : i < q.length), superRowRel ε (p[i]'(hi.trans_le hlen)) q[i]) :
    (superRS ε (p.reverse ++ q.reverse)).1 = twoColRows p q := by
  rw [superRS_fst_append_eq_foldl, superRS_fst_reverse_col ε p hp]
  induction q with | nil => simp [twoColRows_nil_right] | cons b q ih =>
    have hq' := List.pairwise_cons.mp hq; have hlt : q.length < p.length := by simpa using hlen
    have hrow_q : ∀ i (hi : i < q.length), superRowRel ε (p[i]'(hi.trans hlt)) q[i] := fun i hi ↦
      superRowRel_of_lt (lt_of_superColRel_of_superRowRel
        (List.pairwise_iff_getElem.mp hp i (i + 1) (hi.trans hlt) (by omega) (Nat.lt_succ_self i))
        (by simpa using hrow (i + 1) (Nat.succ_lt_succ hi)))
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih hlt.le hq'.2 hrow_q]
    refine superRowInsert_twoCol_col1 ε p q b hlt hq'.1 hq'.2 hrow_q
      (by simpa using hrow 0 (Nat.zero_lt_succ _)) (fun i hi ↦ by
        have h := hrow (i + 1) (by rw [List.length_cons]; exact hi.trans (Nat.lt_succ_self _))
        rw [List.getElem_cons_succ] at h; exact h) fun hqpos ↦ by
      have h := hrow q.length (Nat.lt_succ_self _)
      cases q with | nil => simp at hqpos | cons _ _ => simpa using h
private theorem superPlacticRel_twoCol_horiz (ε : α → ZMod 2)
    (A B X U : List α) (y : α) (hAB : A.length = B.length) (hXU : X.length = U.length)
    (hAX : (A ++ X).Pairwise (superColRel ε)) (hByU : (B ++ y :: U).Pairwise (superColRel ε))
    (hrowAB : ∀ i (hi : i < A.length), superRowRel ε A[i] (B[i]'(hAB ▸ hi)))
    (hrowXU : ∀ i (hi : i < X.length), superRowRel ε X[i] (U[i]'(hXU ▸ hi)))
    (hyX : ∀ x ∈ X, superColRel ε y x) :
    SuperPlacticRel ε (X.reverse ++ A.reverse ++ U.reverse ++ [y] ++ B.reverse)
      (X.reverse ++ [y] ++ A.reverse ++ U.reverse ++ B.reverse) := by
  rw [crossSectionProperty_rows]
  have hAX_s := List.pairwise_append.mp hAX; have hByU_s := List.pairwise_append.mp hByU
  have hAy : ∀ a ∈ A, a < y := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact lt_of_superRowRel_of_superColRel (hrowAB i hi)
      (hByU_s.2.2 _ (List.getElem_mem _) y List.mem_cons_self)
  have hC' : (A ++ y :: X).Pairwise (superColRel ε) :=
    List.pairwise_append.mpr ⟨hAX_s.1, List.pairwise_cons.mpr ⟨hyX, hAX_s.2.1⟩, fun a ha z hz ↦
      (List.mem_cons.mp hz).elim (fun h ↦ h ▸ superColRel_of_lt (hAy a ha)) (hAX_s.2.2 a ha z)⟩
  have hD' : (B ++ U).Pairwise (superColRel ε) := List.pairwise_append.mpr
    ⟨hByU_s.1, (List.pairwise_cons.mp hByU_s.2.1).2,
      fun b hb u hu ↦ hByU_s.2.2 b hb u (List.mem_cons_of_mem _ hu)⟩
  have hrow' : ∀ i (hi : i < (B ++ U).length),
      superRowRel ε ((A ++ y :: X)[i]'(by simp [hAB, hXU] at hi ⊢; omega)) (B ++ U)[i] := by
    intro i hi; by_cases hiA : i < A.length
    · simpa [List.getElem_append_left hiA, List.getElem_append_left (hAB ▸ hiA)]
        using hrowAB i hiA
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      rcases Nat.eq_zero_or_pos (i - A.length) with h0 | _
      · simp only [h0, show i - B.length = 0 by omega, List.getElem_cons_zero]
        exact superRowRel_of_lt (lt_of_superColRel_of_superRowRel
          (hyX _ (List.getElem_mem _)) (hrowXU 0 (by simp at hi; omega)))
      · obtain ⟨j, hj⟩ : ∃ j, i - A.length = j + 1 := ⟨i - A.length - 1, by omega⟩
        simp only [hj, show i - B.length = j + 1 by omega, List.getElem_cons_succ]
        exact superRowRel_of_lt (lt_of_superColRel_of_superRowRel
          (List.pairwise_iff_getElem.mp hAX_s.2.1 j (j + 1) (by simp at hi; omega)
            (by simp at hi; omega) (Nat.lt_succ_self j)) (hrowXU (j + 1) (by simp at hi; omega)))
  rw [show X.reverse ++ [y] ++ A.reverse ++ U.reverse ++ B.reverse =
      (A ++ y :: X).reverse ++ (B ++ U).reverse by simp [List.reverse_append, List.append_assoc],
    foldl_superRowInsert_twoCol ε (A ++ y :: X) (B ++ U) (by simp [hAB, hXU]) hC' hD' hrow']
  cases B with
  | nil => cases A with | cons _ _ => simp at hAB | nil =>
      rw [show X.reverse ++ ([] : List α).reverse ++ U.reverse ++ [y] ++ [].reverse =
          (X.reverse ++ U.reverse) ++ [y] by simp [List.append_assoc],
        superRS_append_singleton, foldl_superRowInsert_twoCol ε X U hXU.symm.le hAX_s.2.1
          (List.pairwise_cons.mp hByU_s.2.1).2 (fun i hi ↦ hrowXU i (hXU ▸ hi)),
        superRowInsert_twoCol_col0 ε y X U hXU hyX hAX_s.2.1]; simp
  | cons b₁ B' =>
    have hAB_len : A.length = B'.length + 1 := by simpa using hAB
    have hrow_pre : ∀ i (hi : i < (B' ++ y :: U).length),
        superRowRel ε ((A ++ X)[i]'(by simp [hAB_len, hXU] at hi ⊢; omega))
          (B' ++ y :: U)[i] := by
      intro i hi; have hi_len : i < B'.length + (U.length + 1) := by simpa using hi
      by_cases hiB' : i < B'.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hiB']
        exact superRowRel_of_lt (lt_of_superColRel_of_superRowRel
          (List.pairwise_iff_getElem.mp hAX_s.1 i (i + 1) (by omega) (by omega)
            (Nat.lt_succ_self i)) (by simpa using hrowAB (i + 1) (by omega)))
      · rw [List.getElem_append_right (not_lt.mp hiB')]
        rcases Nat.eq_zero_or_pos (i - B'.length) with h0 | _
        · rw [List.getElem_append_left (by omega)]; simp only [h0, List.getElem_cons_zero]
          exact superRowRel_of_lt (hAy (A[i]'(by omega)) (List.getElem_mem _))
        · obtain ⟨j, hj⟩ : ∃ j, i - B'.length = j + 1 := ⟨i - B'.length - 1, by omega⟩
          rw [List.getElem_append_right (by omega)]
          simp only [hj, show i - A.length = j by omega, List.getElem_cons_succ]
          exact hrowXU j (by omega)
    rw [show X.reverse ++ A.reverse ++ U.reverse ++ [y] ++ (b₁ :: B').reverse =
        ((A ++ X).reverse ++ (B' ++ y :: U).reverse) ++ [b₁] by
          simp [List.reverse_append, List.append_assoc],
      superRS_append_singleton, foldl_superRowInsert_twoCol ε (A ++ X) (B' ++ y :: U)
        (by simp [hAB_len, hXU]; omega) hAX (by simpa using (List.pairwise_cons.mp hByU).2)
        hrow_pre,
      show twoColRows (A ++ X) (B' ++ y :: U) = twoColRows A (B' ++ [y]) ++ twoColRows X U by
        rw [show B' ++ y :: U = (B' ++ [y]) ++ U by simp, twoColRows_append (by simp [hAB_len])],
      twoColRows_append hAB, superRowInsert_twoCol_step_pair ε A B' b₁ y (twoColRows X U) hAB_len
        hrowAB (hByU.sublist (by simp)), superRowInsert_twoCol_col0 ε y X U hXU hyX hAX_s.2.1]
end TwoColPlactic

/-! ### Section 2.1: Inner and Outer Corners of Super Skew Tableaux -/

section Corners
/-- A cell `c` is an **inner corner** of a skew shape `outer / inner` if `inner ≤ outer` and `c`
is a corner of `inner`. -/
def IsInnerCorner (inner outer : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  inner ≤ outer ∧ c ∈ inner ∧ (c.1 + 1, c.2) ∉ inner ∧ (c.1, c.2 + 1) ∉ inner
/-- Explicit unfolding of `IsInnerCorner`. -/
theorem isInnerCorner_def (inner outer : YoungDiagram) (c : ℕ × ℕ) :
    IsInnerCorner inner outer c ↔
      inner ≤ outer ∧ c ∈ inner ∧ (c.1 + 1, c.2) ∉ inner ∧ (c.1, c.2 + 1) ∉ inner := Iff.rfl
@[simp] theorem isInnerCorner_iff {inner outer : YoungDiagram} {c : ℕ × ℕ} :
    IsInnerCorner inner outer c ↔ inner ≤ outer ∧ inner.IsCorner c := by
  rw [isInnerCorner_def, YoungDiagram.isCorner_def]; tauto
/-- Decidability of `IsInnerCorner`. -/
instance instDecidableIsInnerCorner (inner outer : YoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsInnerCorner inner outer c) :=
  decidable_of_iff (inner.cells ⊆ outer.cells ∧ inner.IsCorner c) <| by
    rw [isInnerCorner_iff, YoungDiagram.cells_subset_iff]
/-- Canonical bottom-rightmost inner corner of a nonempty `YoungDiagram`, used to make
`rectify` computable. -/
def botInnerCorner (inner : YoungDiagram) : ℕ × ℕ :=
  (inner.colLen 0 - 1, inner.rowLen (inner.colLen 0 - 1) - 1)
theorem isCorner_botInnerCorner {inner : YoungDiagram} (hne : inner ≠ ⊥) :
    inner.IsCorner (botInnerCorner inner) := by
  have h00 : (0, 0) ∈ inner := by
    by_contra hnot
    exact hne (SetLike.ext fun c ↦ by
      simp only [YoungDiagram.notMem_bot, iff_false]
      exact fun hc ↦ hnot (inner.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc))
  have hcol : 0 < inner.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h00
  have hrow : 0 < inner.rowLen (inner.colLen 0 - 1) := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_lt hcol Nat.one_pos))
  refine (YoungDiagram.isCorner_def _ _).mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr
    (Nat.sub_lt hrow Nat.one_pos), ?_, ?_⟩
  · rw [YoungDiagram.mem_iff_lt_rowLen]; dsimp [botInnerCorner]; omega
  · intro hmem
    have hbot : (inner.colLen 0, (botInnerCorner inner).2) ∈ inner := by
      rwa [show (botInnerCorner inner).1 + 1 = inner.colLen 0 by dsimp [botInnerCorner]; omega]
        at hmem
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp
      (inner.up_left_mem le_rfl (Nat.zero_le _) hbot))
theorem isInnerCorner_botInnerCorner {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (hne : inner ≠ ⊥) : IsInnerCorner inner outer (botInnerCorner inner) :=
  isInnerCorner_iff.mpr ⟨hle, isCorner_botInnerCorner hne⟩
/-- Every skew shape `outer / inner` with `inner ≠ ⊥` admits an inner corner. -/
theorem exists_isInnerCorner_of_ne_bot {inner outer : YoungDiagram} (hle : inner ≤ outer)
    (hne : inner ≠ ⊥) : ∃ c, IsInnerCorner inner outer c :=
  ⟨botInnerCorner inner, isInnerCorner_botInnerCorner hle hne⟩
/-- Erase an inner corner `c` from `inner`, producing the reduced inner Young diagram `inner'`. -/
def eraseInnerCorner (inner : YoungDiagram) (c : ℕ × ℕ) : YoungDiagram := inner.erase c
/-- Explicit unfolding of `eraseInnerCorner`. -/
theorem eraseInnerCorner_def (inner : YoungDiagram) (c : ℕ × ℕ) :
    eraseInnerCorner inner c = inner.erase c := by unfold eraseInnerCorner; rfl
@[simp] theorem mem_eraseInnerCorner_iff {inner : YoungDiagram} {c d : ℕ × ℕ}
    (hc : inner.IsCorner c) : d ∈ eraseInnerCorner inner c ↔ d ∈ inner ∧ d ≠ c := by
  rw [eraseInnerCorner_def]; exact hc.mem_erase_iff
theorem eraseInnerCorner_le (inner : YoungDiagram) (c : ℕ × ℕ) :
    eraseInnerCorner inner c ≤ inner := by rw [eraseInnerCorner_def]; exact inner.erase_le c
theorem card_eraseInnerCorner {inner outer : YoungDiagram} {c : ℕ × ℕ}
    (hc : IsInnerCorner inner outer c) : (eraseInnerCorner inner c).card + 1 = inner.card := by
  rw [eraseInnerCorner_def]; exact (isInnerCorner_iff.mp hc).2.card_erase
/-- A skew cell `c ∈ outer \ inner` is an **outer corner** of `outer / inner` if neither the cell
below nor the cell to the right lies in `outer`. -/
def IsOuterCorner (inner outer : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ outer.cells \ inner.cells ∧ (c.1 + 1, c.2) ∉ outer ∧ (c.1, c.2 + 1) ∉ outer
/-- Explicit unfolding of `IsOuterCorner`. -/
theorem isOuterCorner_def (inner outer : YoungDiagram) (c : ℕ × ℕ) :
    IsOuterCorner inner outer c ↔
      c ∈ outer.cells \ inner.cells ∧ (c.1 + 1, c.2) ∉ outer ∧ (c.1, c.2 + 1) ∉ outer := Iff.rfl
@[simp] theorem isOuterCorner_iff {inner outer : YoungDiagram} {c : ℕ × ℕ} :
    IsOuterCorner inner outer c ↔ c ∉ inner ∧ outer.IsCorner c := by
  rw [isOuterCorner_def, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.isCorner_def]; tauto
/-- Decidability of `IsOuterCorner`. -/
instance instDecidableIsOuterCorner (inner outer : YoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsOuterCorner inner outer c) :=
  decidable_of_iff (c ∉ inner ∧ outer.IsCorner c) isOuterCorner_iff.symm
/-- An **empty outer corner** adjacent to `outer` is an addable cell `outer.IsAddable c`, serving
as a starting position for reverse super jeu de taquin sliding. -/
def IsEmptyOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ) : Prop := outer.IsAddable c
/-- Explicit unfolding of `IsEmptyOuterCorner`. -/
theorem isEmptyOuterCorner_def (outer : YoungDiagram) (c : ℕ × ℕ) :
    IsEmptyOuterCorner outer c ↔ outer.IsAddable c := Iff.rfl
@[simp] theorem isEmptyOuterCorner_iff {outer : YoungDiagram} {c : ℕ × ℕ} :
    IsEmptyOuterCorner outer c ↔ outer.IsAddable c := Iff.rfl
/-- Decidability of `IsEmptyOuterCorner`. -/
instance instDecidableIsEmptyOuterCorner (outer : YoungDiagram) (c : ℕ × ℕ) :
    Decidable (IsEmptyOuterCorner outer c) := inferInstanceAs (Decidable (outer.IsAddable c))
end Corners
/-! ### Section 2.4: Punctured Skew Tableaux and 5-Case Sliding Steps -/
section PuncturedSliding
variable {α : Type*} [LinearOrder α]
/-- A skew super tableau of shape `outer / inner'` punctured by a single empty box `hole` in
`outer \ inner'`, maintaining full row and column signed inequalities across the hole. -/
structure PuncturedSkewTableau (ε : α → ZMod 2) (inner' outer : YoungDiagram) where
  /-- Coordinates `(r, c)` of the empty sliding box. -/
  hole : ℕ × ℕ
  /-- Cell filling (`some a` on `(outer \ inner') \ {hole}`, `none` elsewhere). -/
  entry : ℕ → ℕ → Option α
  /-- Containment `inner' ≤ outer`. -/
  le_outer : inner' ≤ outer
  /-- The hole lies in `outer`. -/
  hole_mem_outer : hole ∈ outer
  /-- The hole lies outside `inner'`. -/
  hole_notMem_inner : hole ∉ inner'
  /-- The hole carries `none`. -/
  none_hole : entry hole.1 hole.2 = none
  /-- Cells of `inner'` carry `none`. -/
  none_inner : ∀ {i j : ℕ}, (i, j) ∈ inner' → entry i j = none
  /-- Cells outside `outer` carry `none`. -/
  none_outer : ∀ {i j : ℕ}, (i, j) ∉ outer → entry i j = none
  /-- Every skew cell other than `hole` carries `some`. -/
  is_some_skew : ∀ {i j : ℕ}, (i, j) ∉ inner' → (i, j) ∈ outer → (i, j) ≠ hole →
    (entry i j).isSome
  /-- Filled entries along any row satisfy `superRowRel ε` (including across the hole). -/
  row_rel : ∀ {i j₁ j₂ : ℕ} {x y : α}, j₁ < j₂ →
    entry i j₁ = some x → entry i j₂ = some y → superRowRel ε x y
  /-- Filled entries down any column satisfy `superColRel ε` (including across the hole). -/
  col_rel : ∀ {i₁ i₂ j : ℕ} {x y : α}, i₁ < i₂ →
    entry i₁ j = some x → entry i₂ j = some y → superColRel ε x y
namespace PuncturedSkewTableau
variable {ε : α → ZMod 2} {inner' outer : YoungDiagram}
@[ext]
theorem ext {P₁ P₂ : PuncturedSkewTableau ε inner' outer} (hhole : P₁.hole = P₂.hole)
    (hentry : ∀ i j, P₁.entry i j = P₂.entry i j) : P₁ = P₂ := by
  cases P₁; cases P₂; dsimp at hhole hentry; subst hhole; congr; funext i j; exact hentry i j
theorem mem_outer_of_eq_some (P : PuncturedSkewTableau ε inner' outer) {i j : ℕ} {x : α}
    (h : P.entry i j = some x) : (i, j) ∈ outer := by
  by_contra hout; rw [P.none_outer hout] at h; cases h
theorem notMem_inner_of_eq_some (P : PuncturedSkewTableau ε inner' outer) {i j : ℕ} {x : α}
    (h : P.entry i j = some x) : (i, j) ∉ inner' := fun hin ↦ by
  rw [P.none_inner hin] at h; cases h
theorem hole_sum_lt (P : PuncturedSkewTableau ε inner' outer) :
    P.hole.1 + P.hole.2 < outer.colLen 0 + outer.rowLen 0 := by
  have h1 : P.hole.1 < outer.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (outer.up_left_mem le_rfl (Nat.zero_le _) P.hole_mem_outer)
  have h2 : P.hole.2 < outer.rowLen 0 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (outer.up_left_mem (Nat.zero_le _) le_rfl P.hole_mem_outer)
  omega
private def mkMove (P : PuncturedSkewTableau ε inner' outer) (src : ℕ × ℕ) (val : α)
    (hsrc : P.entry src.1 src.2 = some val) (hne : src ≠ P.hole)
    (hrow : ∀ {i j₁ j₂ a b}, j₁ < j₂ →
      moveEntry P.entry P.hole src val i j₁ = some a →
      moveEntry P.entry P.hole src val i j₂ = some b → superRowRel ε a b)
    (hcol : ∀ {i₁ i₂ j a b}, i₁ < i₂ →
      moveEntry P.entry P.hole src val i₁ j = some a →
      moveEntry P.entry P.hole src val i₂ j = some b → superColRel ε a b) :
    PuncturedSkewTableau ε inner' outer where
  hole := src; entry := moveEntry P.entry P.hole src val; le_outer := P.le_outer
  hole_mem_outer := P.mem_outer_of_eq_some hsrc
  hole_notMem_inner := P.notMem_inner_of_eq_some hsrc
  none_hole := by simp [moveEntry, hne]
  none_inner {i j} hin := by
    rw [moveEntry_other _ (fun h ↦ P.hole_notMem_inner (by rwa [← h]))
      (fun h ↦ P.notMem_inner_of_eq_some hsrc (by rwa [← h]))]
    exact P.none_inner hin
  none_outer {i j} hout := by
    rw [moveEntry_other _ (fun h ↦ hout (by rw [h]; exact P.hole_mem_outer))
      (fun h ↦ hout (by rw [h]; exact P.mem_outer_of_eq_some hsrc))]
    exact P.none_outer hout
  is_some_skew {i j} hin hout hne' := by
    by_cases h : (i, j) = P.hole
    · simp [moveEntry, h]
    · rw [moveEntry_other _ h hne']; exact P.is_some_skew hin hout h
  row_rel := hrow; col_rel := hcol
private theorem moveEntry_row_rel (P : PuncturedSkewTableau ε inner' outer) {src : ℕ × ℕ}
    {val : α}
    (hleft : ∀ {j₁ a}, j₁ < P.hole.2 → (P.hole.1, j₁) ≠ src →
      P.entry P.hole.1 j₁ = some a → superRowRel ε a val)
    (hright : ∀ {j₂ b}, P.hole.2 < j₂ → (P.hole.1, j₂) ≠ src →
      P.entry P.hole.1 j₂ = some b → superRowRel ε val b) :
    ∀ {i j₁ j₂ a b}, j₁ < j₂ →
      moveEntry P.entry P.hole src val i j₁ = some a →
      moveEntry P.entry P.hole src val i j₂ = some b → superRowRel ε a b := by
  intro i j₁ j₂ a b hj ha hb
  by_cases hi : i = P.hole.1
  · subst hi; by_cases h₁ : j₁ = P.hole.2
    · subst h₁; rw [moveEntry_dst] at ha; cases ha
      exact hright hj (moveEntry_eq_some_of_ne_dst (pair_ne_snd hj.ne') hb).1
        (moveEntry_eq_some_of_ne_dst (pair_ne_snd hj.ne') hb).2
    · by_cases h₂ : j₂ = P.hole.2
      · subst h₂; rw [moveEntry_dst] at hb; cases hb
        exact hleft hj (moveEntry_eq_some_of_ne_dst (pair_ne_snd h₁) ha).1
          (moveEntry_eq_some_of_ne_dst (pair_ne_snd h₁) ha).2
      · exact P.row_rel hj (moveEntry_eq_some_of_ne_dst (pair_ne_snd h₁) ha).2
          (moveEntry_eq_some_of_ne_dst (pair_ne_snd h₂) hb).2
  · exact P.row_rel hj (moveEntry_eq_some_of_ne_dst (pair_ne_fst hi) ha).2
      (moveEntry_eq_some_of_ne_dst (pair_ne_fst hi) hb).2
private theorem moveEntry_col_rel (P : PuncturedSkewTableau ε inner' outer) {src : ℕ × ℕ}
    {val : α}
    (habove : ∀ {i₁ a}, i₁ < P.hole.1 → (i₁, P.hole.2) ≠ src →
      P.entry i₁ P.hole.2 = some a → superColRel ε a val)
    (hbelow : ∀ {i₂ b}, P.hole.1 < i₂ → (i₂, P.hole.2) ≠ src →
      P.entry i₂ P.hole.2 = some b → superColRel ε val b) :
    ∀ {i₁ i₂ j a b}, i₁ < i₂ →
      moveEntry P.entry P.hole src val i₁ j = some a →
      moveEntry P.entry P.hole src val i₂ j = some b → superColRel ε a b := by
  intro i₁ i₂ j a b hi ha hb
  by_cases hj : j = P.hole.2
  · subst hj; by_cases h₁ : i₁ = P.hole.1
    · subst h₁; rw [moveEntry_dst] at ha; cases ha
      exact hbelow hi (moveEntry_eq_some_of_ne_dst (pair_ne_fst hi.ne') hb).1
        (moveEntry_eq_some_of_ne_dst (pair_ne_fst hi.ne') hb).2
    · by_cases h₂ : i₂ = P.hole.1
      · subst h₂; rw [moveEntry_dst] at hb; cases hb
        exact habove hi (moveEntry_eq_some_of_ne_dst (pair_ne_fst h₁) ha).1
          (moveEntry_eq_some_of_ne_dst (pair_ne_fst h₁) ha).2
      · exact P.col_rel hi (moveEntry_eq_some_of_ne_dst (pair_ne_fst h₁) ha).2
          (moveEntry_eq_some_of_ne_dst (pair_ne_fst h₂) hb).2
  · exact P.col_rel hi (moveEntry_eq_some_of_ne_dst (pair_ne_snd hj) ha).2
      (moveEntry_eq_some_of_ne_dst (pair_ne_snd hj) hb).2
private theorem skew_exists (P : PuncturedSkewTableau ε inner' outer) {i j : ℕ}
    (hin : (i, j) ∉ inner') (hout : (i, j) ∈ outer) (hne : (i, j) ≠ P.hole) :
    ∃ x, P.entry i j = some x := Option.isSome_iff_exists.mp (P.is_some_skew hin hout hne)
private theorem slide_col_lt_up {P : PuncturedSkewTableau ε inner' outer} {x y : α}
    (hx : P.entry (P.hole.1 + 1) P.hole.2 = some x) {j : ℕ} (hj : j < P.hole.2)
    (ha : P.entry P.hole.1 j = some y) : superRowRel ε y x := by
  obtain ⟨z, hz⟩ := P.skew_exists
    (fun hc ↦ P.notMem_inner_of_eq_some ha (inner'.up_left_mem (Nat.le_succ _) le_rfl hc))
    (outer.up_left_mem le_rfl hj.le (P.mem_outer_of_eq_some hx))
    (pair_ne_fst (Nat.succ_ne_self _))
  exact superRowRel_of_lt (lt_of_superColRel_of_superRowRel
    (P.col_rel (Nat.lt_succ_self _) ha hz) (P.row_rel hj hz hx))
private theorem slide_row_lt_left {P : PuncturedSkewTableau ε inner' outer} {y z : α}
    (hy : P.entry P.hole.1 (P.hole.2 + 1) = some y) {i : ℕ} (hi : i < P.hole.1)
    (ha : P.entry i P.hole.2 = some z) : superColRel ε z y := by
  obtain ⟨w, hw⟩ := P.skew_exists
    (fun hc ↦ P.notMem_inner_of_eq_some ha (inner'.up_left_mem le_rfl (Nat.le_succ _) hc))
    (outer.up_left_mem hi.le le_rfl (P.mem_outer_of_eq_some hy))
    (pair_ne_snd (Nat.succ_ne_self _))
  exact superColRel_of_lt (lt_of_superRowRel_of_superColRel
    (P.row_rel (Nat.lt_succ_self _) ha hw) (P.col_rel hi hw hy))
/-- Vertical forward slide: moves `x` from `(r + 1, c)` up into `hole = (r, c)`. -/
def slideUp (P : PuncturedSkewTableau ε inner' outer) (x : α)
    (hx : P.entry (P.hole.1 + 1) P.hole.2 = some x)
    (hright : ∀ y, P.entry P.hole.1 (P.hole.2 + 1) = some y → superRowRel ε x y) :
    PuncturedSkewTableau ε inner' outer :=
  P.mkMove (P.hole.1 + 1, P.hole.2) x hx (pair_ne_fst (Nat.succ_ne_self _))
    (moveEntry_row_rel P (fun hj _ ha ↦ slide_col_lt_up hx hj ha)
      (fun {j₂ b} hj _ hb ↦ by
        obtain ⟨y, hy⟩ := P.skew_exists
          (fun hc ↦ P.hole_notMem_inner (inner'.up_left_mem le_rfl (Nat.le_succ _) hc))
          (outer.up_left_mem le_rfl hj (P.mem_outer_of_eq_some hb))
          (pair_ne_snd (Nat.succ_ne_self _))
        rcases (show P.hole.2 + 1 ≤ j₂ from hj).eq_or_lt with rfl | hjlt
        · rw [hy] at hb; obtain rfl := Option.some.inj hb; exact hright y hy
        · exact (hright y hy).trans (P.row_rel hjlt hy hb)))
    (moveEntry_col_rel P (fun hi _ ha ↦ P.col_rel (hi.trans (Nat.lt_succ_self _)) ha hx)
      (fun hi hne hb ↦ P.col_rel (by have : _ ≠ _ := fun h ↦ hne (Prod.ext h rfl); omega) hx hb))
/-- Horizontal forward slide: moves `y` from `(r, c + 1)` left into `hole = (r, c)`. -/
def slideLeft (P : PuncturedSkewTableau ε inner' outer) (y : α)
    (hy : P.entry P.hole.1 (P.hole.2 + 1) = some y)
    (hbelow : ∀ x, P.entry (P.hole.1 + 1) P.hole.2 = some x → superColRel ε y x) :
    PuncturedSkewTableau ε inner' outer :=
  P.mkMove (P.hole.1, P.hole.2 + 1) y hy (pair_ne_snd (Nat.succ_ne_self _))
    (moveEntry_row_rel P (fun hj _ ha ↦ P.row_rel (hj.trans (Nat.lt_succ_self _)) ha hy)
      (fun hj hne hb ↦ P.row_rel (by have : _ ≠ _ := fun h ↦ hne (Prod.ext rfl h); omega) hy hb))
    (moveEntry_col_rel P (fun hi _ ha ↦ slide_row_lt_left hy hi ha)
      (fun {i₂ b} hi _ hb ↦ by
        obtain ⟨x, hx⟩ := P.skew_exists
          (fun hc ↦ P.hole_notMem_inner (inner'.up_left_mem (Nat.le_succ _) le_rfl hc))
          (outer.up_left_mem hi le_rfl (P.mem_outer_of_eq_some hb))
          (pair_ne_fst (Nat.succ_ne_self _))
        rcases (show P.hole.1 + 1 ≤ i₂ from hi).eq_or_lt with rfl | hilt
        · rw [hx] at hb; obtain rfl := Option.some.inj hb; exact hbelow x hx
        · exact (hbelow x hx).trans (P.col_rel hilt hx hb)))
/-- Vertical reverse slide: moves `y` from `(r - 1, c)` down into `hole = (r, c)`. -/
def slideDown (P : PuncturedSkewTableau ε inner' outer) (hr : 0 < P.hole.1) (y : α)
    (hy : P.entry (P.hole.1 - 1) P.hole.2 = some y)
    (hleft : ∀ x, 0 < P.hole.2 → P.entry P.hole.1 (P.hole.2 - 1) = some x → superRowRel ε x y) :
    PuncturedSkewTableau ε inner' outer :=
  P.mkMove (P.hole.1 - 1, P.hole.2) y hy (pair_ne_fst (Nat.sub_lt hr Nat.one_pos).ne)
    (moveEntry_row_rel P
      (fun {j₁ a} hj _ ha ↦ by
        have hcpos : 0 < P.hole.2 := Nat.zero_lt_of_lt hj
        obtain ⟨x, hx⟩ := P.skew_exists (fun hc ↦ P.notMem_inner_of_eq_some ha
            (inner'.up_left_mem le_rfl (Nat.le_sub_one_of_lt hj) hc))
          (outer.up_left_mem le_rfl (Nat.sub_le _ 1) P.hole_mem_outer)
          (pair_ne_snd (Nat.sub_lt hcpos Nat.one_pos).ne)
        rcases (Nat.le_sub_one_of_lt hj).eq_or_lt with hjeq | hjlt
        · rw [hjeq, hx] at ha; obtain rfl := Option.some.inj ha; exact hleft x hcpos hx
        · exact (P.row_rel hjlt ha hx).trans (hleft x hcpos hx))
      (fun hj _ hb ↦ by
        obtain ⟨z, hz⟩ := P.skew_exists
          (fun hc ↦ P.notMem_inner_of_eq_some hy (inner'.up_left_mem le_rfl hj.le hc))
          (outer.up_left_mem (Nat.sub_le _ 1) le_rfl (P.mem_outer_of_eq_some hb))
          (pair_ne_fst (Nat.sub_lt hr Nat.one_pos).ne)
        exact superRowRel_of_lt (lt_of_superRowRel_of_superColRel
          (P.row_rel hj hy hz) (P.col_rel (Nat.sub_lt hr Nat.one_pos) hz hb))))
    (moveEntry_col_rel P
      (fun hi hne ha ↦ P.col_rel (by have : _ ≠ _ := fun h ↦ hne (Prod.ext h rfl); omega) ha hy)
      (fun hi _ hb ↦ P.col_rel ((Nat.sub_lt hr Nat.one_pos).trans hi) hy hb))
/-- Horizontal reverse slide: moves `x` from `(r, c - 1)` right into `hole = (r, c)`. -/
def slideRight (P : PuncturedSkewTableau ε inner' outer) (hc : 0 < P.hole.2) (x : α)
    (hx : P.entry P.hole.1 (P.hole.2 - 1) = some x)
    (habove : ∀ y, 0 < P.hole.1 → P.entry (P.hole.1 - 1) P.hole.2 = some y → superColRel ε y x) :
    PuncturedSkewTableau ε inner' outer :=
  P.mkMove (P.hole.1, P.hole.2 - 1) x hx (pair_ne_snd (Nat.sub_lt hc Nat.one_pos).ne)
    (moveEntry_row_rel P
      (fun hj hne ha ↦ P.row_rel (by have : _ ≠ _ := fun h ↦ hne (Prod.ext rfl h); omega) ha hx)
      (fun hj _ hb ↦ P.row_rel ((Nat.sub_lt hc Nat.one_pos).trans hj) hx hb))
    (moveEntry_col_rel P
      (fun {i₁ a} hi _ ha ↦ by
        have hrpos : 0 < P.hole.1 := Nat.zero_lt_of_lt hi
        obtain ⟨y, hy⟩ := P.skew_exists (fun hc' ↦ P.notMem_inner_of_eq_some ha
            (inner'.up_left_mem (Nat.le_sub_one_of_lt hi) le_rfl hc'))
          (outer.up_left_mem (Nat.sub_le _ 1) le_rfl P.hole_mem_outer)
          (pair_ne_fst (Nat.sub_lt hrpos Nat.one_pos).ne)
        rcases (Nat.le_sub_one_of_lt hi).eq_or_lt with hieq | hilt
        · rw [hieq, hy] at ha; obtain rfl := Option.some.inj ha; exact habove y hrpos hy
        · exact (P.col_rel hilt ha hy).trans (habove y hrpos hy))
      (fun hi _ hb ↦ by
        obtain ⟨z, hz⟩ := P.skew_exists
          (fun hc' ↦ P.notMem_inner_of_eq_some hx (inner'.up_left_mem hi.le le_rfl hc'))
          (outer.up_left_mem le_rfl (Nat.sub_le _ 1) (P.mem_outer_of_eq_some hb))
          (pair_ne_snd (Nat.sub_lt hc Nat.one_pos).ne)
        exact superColRel_of_lt (lt_of_superColRel_of_superRowRel
          (P.col_rel hi hx hz) (P.row_rel (Nat.sub_lt hc Nat.one_pos) hz hb))))
private theorem mkMove_mkMove_eq {P : PuncturedSkewTableau ε inner' outer} {src dst : ℕ × ℕ}
    {val val' : α} (hsrc : P.entry src.1 src.2 = some val) (hne : src ≠ P.hole)
    {hrow₁ hcol₁ hdst hne₂ hrow₂ hcol₂} (hval : val' = val) (hdst_eq : dst = P.hole) :
    (P.mkMove src val hsrc hne hrow₁ hcol₁).mkMove dst val' hdst hne₂ hrow₂ hcol₂ = P := by
  subst hval; subst hdst_eq; refine ext rfl fun i j ↦ ?_
  by_cases h1 : (i, j) = src
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [mkMove, moveEntry, hsrc]
  · by_cases h2 : (i, j) = P.hole
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [mkMove, moveEntry, hne.symm, P.none_hole]
    · simp [mkMove, moveEntry, h1, h2]
end PuncturedSkewTableau
/-- The 5-case **forward super jeu de taquin step** (`SuperRSK.tex:844-903`). -/
def forwardSlideStep {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) : Option (PuncturedSkewTableau ε inner' outer) :=
  if h1 : (P.entry (P.hole.1 + 1) P.hole.2).isSome then
    let x := (P.entry (P.hole.1 + 1) P.hole.2).get h1
    have hx : P.entry (P.hole.1 + 1) P.hole.2 = some x := (Option.some_get h1).symm
    if h2 : (P.entry P.hole.1 (P.hole.2 + 1)).isSome then
      let y := (P.entry P.hole.1 (P.hole.2 + 1)).get h2
      have hy : P.entry P.hole.1 (P.hole.2 + 1) = some y := (Option.some_get h2).symm
      if hxy : superRowRel ε x y then
        some (P.slideUp x hx fun y' hy' ↦ by rw [hy] at hy'; cases hy'; exact hxy)
      else some (P.slideLeft y hy fun x' hx' ↦ by
        rw [hx] at hx'; cases hx'; exact (not_superRowRel_iff ε y x).mp hxy)
    else some (P.slideUp x hx fun y' hy' ↦ absurd (by simp [hy']) h2)
  else if h2 : (P.entry P.hole.1 (P.hole.2 + 1)).isSome then
    some (P.slideLeft (Option.get _ h2) (Option.some_get h2).symm
      fun x' hx' ↦ absurd (by simp [hx']) h1)
  else none
/-- The 5-case **reverse super jeu de taquin step** (`SuperRSK.tex:1199-1260`). -/
def reverseSlideStep {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) : Option (PuncturedSkewTableau ε inner' outer) :=
  if hr : 0 < P.hole.1 ∧ (P.entry (P.hole.1 - 1) P.hole.2).isSome then
    let y := (P.entry (P.hole.1 - 1) P.hole.2).get hr.2
    have hy : P.entry (P.hole.1 - 1) P.hole.2 = some y := (Option.some_get hr.2).symm
    if hc : 0 < P.hole.2 ∧ (P.entry P.hole.1 (P.hole.2 - 1)).isSome then
      let x := (P.entry P.hole.1 (P.hole.2 - 1)).get hc.2
      have hx : P.entry P.hole.1 (P.hole.2 - 1) = some x := (Option.some_get hc.2).symm
      if hxy : superRowRel ε x y then
        some (P.slideDown hr.1 y hy fun x' _ hx' ↦ by rw [hx] at hx'; cases hx'; exact hxy)
      else some (P.slideRight hc.1 x hx fun y' _ hy' ↦ by
        rw [hy] at hy'; cases hy'; exact (not_superRowRel_iff ε y x).mp hxy)
    else some (P.slideDown hr.1 y hy fun x' hc' hx' ↦ absurd ⟨hc', by simp [hx']⟩ hc)
  else if hc : 0 < P.hole.2 ∧ (P.entry P.hole.1 (P.hole.2 - 1)).isSome then
    some (P.slideRight hc.1 (Option.get _ hc.2) (Option.some_get hc.2).symm
      fun y' hr' hy' ↦ absurd ⟨hr', by simp [hy']⟩ hr)
  else none
private theorem forwardSlideStep_elim {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : forwardSlideStep P = some P')
    {motive : PuncturedSkewTableau ε inner' outer → Prop}
    (hup : ∀ x hx hr, motive (P.slideUp x hx hr))
    (hleft : ∀ y hy hb, motive (P.slideLeft y hy hb)) : motive P' := by
  unfold forwardSlideStep at h
  by_cases h1 : (P.entry (P.hole.1 + 1) P.hole.2).isSome
  · rw [dite_eq_left h1] at h; by_cases h2 : (P.entry P.hole.1 (P.hole.2 + 1)).isSome
    · rw [dite_eq_left h2] at h
      by_cases hxy : superRowRel ε (Option.get _ h1) (Option.get _ h2)
      · rw [dite_eq_left hxy] at h; cases h; exact hup _ _ _
      · rw [dite_eq_right hxy] at h; cases h; exact hleft _ _ _
    · rw [dite_eq_right h2] at h; cases h; exact hup _ _ _
  · rw [dite_eq_right h1] at h; by_cases h2 : (P.entry P.hole.1 (P.hole.2 + 1)).isSome
    · rw [dite_eq_left h2] at h; cases h; exact hleft _ _ _
    · rw [dite_eq_right h2] at h; cases h
private theorem reverseSlideStep_elim {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : reverseSlideStep P = some P')
    {motive : PuncturedSkewTableau ε inner' outer → Prop}
    (hdown : ∀ hr y hy hl, motive (P.slideDown hr y hy hl))
    (hright : ∀ hc x hx ha, motive (P.slideRight hc x hx ha)) : motive P' := by
  unfold reverseSlideStep at h
  by_cases hr : 0 < P.hole.1 ∧ (P.entry (P.hole.1 - 1) P.hole.2).isSome
  · rw [dite_eq_left hr] at h
    by_cases hc : 0 < P.hole.2 ∧ (P.entry P.hole.1 (P.hole.2 - 1)).isSome
    · rw [dite_eq_left hc] at h
      by_cases hxy : superRowRel ε (Option.get _ hc.2) (Option.get _ hr.2)
      · rw [dite_eq_left hxy] at h; cases h; exact hdown _ _ _ _
      · rw [dite_eq_right hxy] at h; cases h; exact hright _ _ _ _
    · rw [dite_eq_right hc] at h; cases h; exact hdown _ _ _ _
  · rw [dite_eq_right hr] at h
    by_cases hc : 0 < P.hole.2 ∧ (P.entry P.hole.1 (P.hole.2 - 1)).isSome
    · rw [dite_eq_left hc] at h; cases h; exact hright _ _ _ _
    · rw [dite_eq_right hc] at h; cases h
/-- Any non-terminal `forwardSlideStep` is undone in one step by `reverseSlideStep`. -/
theorem reverseSlideStep_of_forwardSlideStep {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : forwardSlideStep P = some P') :
    reverseSlideStep P' = some P := by
  refine forwardSlideStep_elim (motive := fun Q ↦ reverseSlideStep Q = some P) h ?_ ?_
  · intro x hx hr'; set Q := P.slideUp x hx hr'
    have hy : Q.entry (Q.hole.1 - 1) Q.hole.2 = some x := by
      change Q.entry (P.hole.1 + 1 - 1) P.hole.2 = some x
      rw [Nat.add_sub_cancel]; exact moveEntry_dst _ _ _ _
    have hr : 0 < Q.hole.1 ∧ (Q.entry (Q.hole.1 - 1) Q.hole.2).isSome :=
      ⟨Nat.zero_lt_succ _, by simp [hy]⟩
    have hinv : ∀ hr1 y' hy' hl', Q.slideDown hr1 y' hy' hl' = P := fun _ _ hy' _ ↦
      PuncturedSkewTableau.mkMove_mkMove_eq hx _ (Option.some.inj (hy'.symm.trans hy))
        (Prod.ext (Nat.add_sub_cancel _ _) rfl)
    unfold reverseSlideStep; rw [dite_eq_left hr]
    by_cases hc : 0 < Q.hole.2 ∧ (Q.entry Q.hole.1 (Q.hole.2 - 1)).isSome
    · have hw : P.entry (P.hole.1 + 1) (P.hole.2 - 1) = some (Option.get _ hc.2) :=
        (moveEntry_other P.entry (pair_ne_fst (Nat.succ_ne_self _))
          (pair_ne_snd (Nat.sub_lt hc.1 Nat.one_pos).ne) x).symm.trans (Option.some_get hc.2).symm
      rw [dite_eq_left hc, dite_eq_left (by
        rw [Option.some.inj ((Option.some_get hr.2).trans hy)]
        exact P.row_rel (Nat.sub_lt hc.1 Nat.one_pos) hw hx)]
      exact congrArg some (hinv _ _ _ _)
    · rw [dite_eq_right hc]; exact congrArg some (hinv _ _ _ _)
  · intro y hy hb'; set Q := P.slideLeft y hy hb'
    have hx : Q.entry Q.hole.1 (Q.hole.2 - 1) = some y := by
      change Q.entry P.hole.1 (P.hole.2 + 1 - 1) = some y
      rw [Nat.add_sub_cancel]; exact moveEntry_dst _ _ _ _
    have hc : 0 < Q.hole.2 ∧ (Q.entry Q.hole.1 (Q.hole.2 - 1)).isSome :=
      ⟨Nat.zero_lt_succ _, by simp [hx]⟩
    have hinv : ∀ hc1 x' hx' ha', Q.slideRight hc1 x' hx' ha' = P := fun _ _ hx' _ ↦
      PuncturedSkewTableau.mkMove_mkMove_eq hy _ (Option.some.inj (hx'.symm.trans hx))
        (Prod.ext rfl (Nat.add_sub_cancel _ _))
    unfold reverseSlideStep
    by_cases hr : 0 < Q.hole.1 ∧ (Q.entry (Q.hole.1 - 1) Q.hole.2).isSome
    · have hz : P.entry (P.hole.1 - 1) (P.hole.2 + 1) = some (Option.get _ hr.2) :=
        (moveEntry_other P.entry (pair_ne_snd (Nat.succ_ne_self _))
          (pair_ne_fst (Nat.sub_lt hr.1 Nat.one_pos).ne) y).symm.trans (Option.some_get hr.2).symm
      rw [dite_eq_left hr, dite_eq_left hc, dite_eq_right (by
        rw [Option.some.inj ((Option.some_get hc.2).trans hx)]
        exact (not_superRowRel_iff ε _ y).mpr (P.col_rel (Nat.sub_lt hr.1 Nat.one_pos) hz hy))]
      exact congrArg some (hinv _ _ _ _)
    · rw [dite_eq_right hr, dite_eq_left hc]; exact congrArg some (hinv _ _ _ _)
/-- Any non-terminal `reverseSlideStep` is undone in one step by `forwardSlideStep`. -/
theorem forwardSlideStep_of_reverseSlideStep {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : reverseSlideStep P = some P') :
    forwardSlideStep P' = some P := by
  refine reverseSlideStep_elim (motive := fun Q ↦ forwardSlideStep Q = some P) h ?_ ?_
  · intro hr y hy hl'; set Q := P.slideDown hr y hy hl'
    have hx : Q.entry (Q.hole.1 + 1) Q.hole.2 = some y := by
      change Q.entry (P.hole.1 - 1 + 1) P.hole.2 = some y
      rw [Nat.sub_add_cancel hr]; exact moveEntry_dst _ _ _ _
    have h1 : (Q.entry (Q.hole.1 + 1) Q.hole.2).isSome := by simp [hx]
    have hinv : ∀ x' hx' hr', Q.slideUp x' hx' hr' = P := fun _ hx' _ ↦
      PuncturedSkewTableau.mkMove_mkMove_eq hy _ (Option.some.inj (hx'.symm.trans hx))
        (Prod.ext (Nat.sub_add_cancel hr) rfl)
    unfold forwardSlideStep; rw [dite_eq_left h1]
    by_cases h2 : (Q.entry Q.hole.1 (Q.hole.2 + 1)).isSome
    · have hz : P.entry (P.hole.1 - 1) (P.hole.2 + 1) = some (Option.get _ h2) :=
        (moveEntry_other P.entry (pair_ne_snd (Nat.succ_ne_self _))
          (pair_ne_snd (Nat.succ_ne_self _)) y).symm.trans (Option.some_get h2).symm
      rw [dite_eq_left h2, dite_eq_left (by
        rw [Option.some.inj ((Option.some_get h1).trans hx)]
        exact P.row_rel (Nat.lt_succ_self _) hy hz)]
      exact congrArg some (hinv _ _ _)
    · rw [dite_eq_right h2]; exact congrArg some (hinv _ _ _)
  · intro hc x hx ha'; set Q := P.slideRight hc x hx ha'
    have hy : Q.entry Q.hole.1 (Q.hole.2 + 1) = some x := by
      change Q.entry P.hole.1 (P.hole.2 - 1 + 1) = some x
      rw [Nat.sub_add_cancel hc]; exact moveEntry_dst _ _ _ _
    have h2 : (Q.entry Q.hole.1 (Q.hole.2 + 1)).isSome := by simp [hy]
    have hinv : ∀ y' hy' hb', Q.slideLeft y' hy' hb' = P := fun _ hy' _ ↦
      PuncturedSkewTableau.mkMove_mkMove_eq hx _ (Option.some.inj (hy'.symm.trans hy))
        (Prod.ext rfl (Nat.sub_add_cancel hc))
    unfold forwardSlideStep
    by_cases h1 : (Q.entry (Q.hole.1 + 1) Q.hole.2).isSome
    · have hw : P.entry (P.hole.1 + 1) (P.hole.2 - 1) = some (Option.get _ h1) :=
        (moveEntry_other P.entry (pair_ne_fst (Nat.succ_ne_self _))
          (pair_ne_fst (Nat.succ_ne_self _)) x).symm.trans (Option.some_get h1).symm
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_right (by
        rw [Option.some.inj ((Option.some_get h2).trans hy)]
        exact (not_superRowRel_iff ε x _).mpr (P.col_rel (Nat.lt_succ_self _) hx hw))]
      exact congrArg some (hinv _ _ _)
    · rw [dite_eq_right h1, dite_eq_left h2]; exact congrArg some (hinv _ _ _)
private theorem hole_sum_forwardSlideStep {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : forwardSlideStep P = some P') :
    P'.hole.1 + P'.hole.2 = P.hole.1 + P.hole.2 + 1 :=
  forwardSlideStep_elim (motive := fun Q ↦ Q.hole.1 + Q.hole.2 = P.hole.1 + P.hole.2 + 1) h
    (fun _ _ _ ↦ by dsimp [PuncturedSkewTableau.slideUp, PuncturedSkewTableau.mkMove]; omega)
    (fun _ _ _ ↦ by dsimp [PuncturedSkewTableau.slideLeft, PuncturedSkewTableau.mkMove]; omega)
private theorem hole_sum_reverseSlideStep {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : reverseSlideStep P = some P') :
    P'.hole.1 + P'.hole.2 + 1 = P.hole.1 + P.hole.2 :=
  (hole_sum_forwardSlideStep (forwardSlideStep_of_reverseSlideStep h)).symm
theorem isOuterCorner_iff_forwardSlideStep_eq_none {ε : α → ZMod 2}
    {inner' outer : YoungDiagram} (P : PuncturedSkewTableau ε inner' outer) :
    IsOuterCorner inner' outer P.hole ↔ forwardSlideStep P = none := by
  rw [isOuterCorner_iff, YoungDiagram.isCorner_def]
  have h1 : ¬ (P.entry (P.hole.1 + 1) P.hole.2).isSome ↔ (P.hole.1 + 1, P.hole.2) ∉ outer :=
    ⟨fun h hm ↦ h (P.is_some_skew (fun hc ↦ P.hole_notMem_inner
      (inner'.up_left_mem (Nat.le_succ _) le_rfl hc)) hm (pair_ne_fst (Nat.succ_ne_self _))),
      fun ho hs ↦ ho (P.mem_outer_of_eq_some (Option.some_get hs).symm)⟩
  have h2 : ¬ (P.entry P.hole.1 (P.hole.2 + 1)).isSome ↔ (P.hole.1, P.hole.2 + 1) ∉ outer :=
    ⟨fun h hm ↦ h (P.is_some_skew (fun hc ↦ P.hole_notMem_inner
      (inner'.up_left_mem le_rfl (Nat.le_succ _) hc)) hm (pair_ne_snd (Nat.succ_ne_self _))),
      fun ho hs ↦ ho (P.mem_outer_of_eq_some (Option.some_get hs).symm)⟩
  refine ⟨fun ⟨_, _, hnr, hnb⟩ ↦ by
    unfold forwardSlideStep; rw [dite_eq_right (h1.mpr hnb), dite_eq_right (h2.mpr hnr)],
    fun hnone ↦ ?_⟩
  have ha : ¬ (P.entry (P.hole.1 + 1) P.hole.2).isSome := fun ha ↦ by
    unfold forwardSlideStep at hnone; rw [dite_eq_left ha] at hnone
    by_cases hb : (P.entry P.hole.1 (P.hole.2 + 1)).isSome
    · rw [dite_eq_left hb] at hnone
      by_cases hxy : superRowRel ε (Option.get _ ha) (Option.get _ hb)
      · rw [dite_eq_left hxy] at hnone; cases hnone
      · rw [dite_eq_right hxy] at hnone; cases hnone
    · rw [dite_eq_right hb] at hnone; cases hnone
  have hb : ¬ (P.entry P.hole.1 (P.hole.2 + 1)).isSome := fun hb ↦ by
    unfold forwardSlideStep at hnone; rw [dite_eq_right ha, dite_eq_left hb] at hnone; cases hnone
  exact ⟨P.hole_notMem_inner, P.hole_mem_outer, h2.mp hb, h1.mp ha⟩
theorem isAddable_iff_reverseSlideStep_eq_none {ε : α → ZMod 2}
    {inner' outer : YoungDiagram} (P : PuncturedSkewTableau ε inner' outer) :
    inner'.IsAddable P.hole ↔ reverseSlideStep P = none := by
  have hup : ∀ hr : 0 < P.hole.1,
      ¬ (P.entry (P.hole.1 - 1) P.hole.2).isSome ↔ (P.hole.1 - 1, P.hole.2) ∈ inner' := fun hr ↦
    ⟨fun hn ↦ by_contra fun hin ↦ hn (P.is_some_skew hin
      (outer.up_left_mem (Nat.sub_le _ 1) le_rfl P.hole_mem_outer)
      (pair_ne_fst (Nat.sub_lt hr Nat.one_pos).ne)),
      fun hin hs ↦ P.notMem_inner_of_eq_some (Option.some_get hs).symm hin⟩
  have hlt : ∀ hc : 0 < P.hole.2,
      ¬ (P.entry P.hole.1 (P.hole.2 - 1)).isSome ↔ (P.hole.1, P.hole.2 - 1) ∈ inner' := fun hc ↦
    ⟨fun hn ↦ by_contra fun hin ↦ hn (P.is_some_skew hin
      (outer.up_left_mem le_rfl (Nat.sub_le _ 1) P.hole_mem_outer)
      (pair_ne_snd (Nat.sub_lt hc Nat.one_pos).ne)),
      fun hin hs ↦ P.notMem_inner_of_eq_some (Option.some_get hs).symm hin⟩
  refine ⟨fun hadd ↦ by
    unfold reverseSlideStep
    rw [dite_eq_right fun ⟨h, hs⟩ ↦ (hup h).mpr (hadd.mem_above (Nat.sub_add_cancel h).symm) hs,
      dite_eq_right fun ⟨h, hs⟩ ↦ (hlt h).mpr (hadd.mem_left (Nat.sub_add_cancel h).symm) hs],
    fun hnone ↦ ?_⟩
  have hr : ¬ (0 < P.hole.1 ∧ (P.entry (P.hole.1 - 1) P.hole.2).isSome) := fun hr ↦ by
    unfold reverseSlideStep at hnone; rw [dite_eq_left hr] at hnone
    by_cases hc : 0 < P.hole.2 ∧ (P.entry P.hole.1 (P.hole.2 - 1)).isSome
    · rw [dite_eq_left hc] at hnone
      by_cases hxy : superRowRel ε (Option.get _ hc.2) (Option.get _ hr.2)
      · rw [dite_eq_left hxy] at hnone; cases hnone
      · rw [dite_eq_right hxy] at hnone; cases hnone
    · rw [dite_eq_right hc] at hnone; cases hnone
  have hc : ¬ (0 < P.hole.2 ∧ (P.entry P.hole.1 (P.hole.2 - 1)).isSome) := fun hc ↦ by
    unfold reverseSlideStep at hnone; rw [dite_eq_right hr, dite_eq_left hc] at hnone; cases hnone
  rw [YoungDiagram.isAddable_def]; refine ⟨P.hole_notMem_inner, fun ⟨i, j⟩ h ↦ ?_⟩
  rcases Prod.lt_iff.mp h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have hp : 0 < P.hole.1 := by dsimp at hi; omega
    exact inner'.up_left_mem (by dsimp at hi; omega) hj ((hup hp).mp fun hs ↦ hr ⟨hp, hs⟩)
  · have hp : 0 < P.hole.2 := by dsimp at hj; omega
    exact inner'.up_left_mem hi (by dsimp at hj; omega) ((hlt hp).mp fun hs ↦ hc ⟨hp, hs⟩)
/-! #### Column reading word and super-plactic invariance of forward sliding -/
namespace PuncturedSkewTableau
/-- The `j`-th column reading word (bottom to top) of a punctured skew tableau `P`. -/
def colWord {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (j : ℕ) : List α :=
  colSlice P.entry j 0 (outer.colLen 0)
/-- The column reading word `\R(P)` of a punctured skew tableau `P`. -/
def colReading {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) : List α :=
  (List.range (outer.rowLen 0)).flatMap P.colWord
private theorem colWord_eq_split {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (j a b c : ℕ)
    (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ outer.colLen 0) :
    P.colWord j = colSlice P.entry j c (outer.colLen 0 - c) ++
      colSlice P.entry j b (c - b) ++ colSlice P.entry j a (b - a) ++ colSlice P.entry j 0 a := by
  rw [colWord, colSlice_split_zero _ j c _ hc, colSlice_split_zero _ j b c hb,
    colSlice_split_zero _ j a b ha]
  simp only [List.append_assoc]
private theorem colWord_slideUp_eq {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (x : α)
    (hx : P.entry (P.hole.1 + 1) P.hole.2 = some x) (hright) (j : ℕ) :
    (P.slideUp x hx hright).colWord j = P.colWord j := by
  by_cases hj : j = P.hole.2
  · subst hj; set r := P.hole.1; set c := P.hole.2; set H := outer.colLen 0
    have hr2 : r + 2 ≤ H := by
      have : r + 1 < H := YoungDiagram.mem_iff_lt_colLen.mp
        (outer.up_left_mem le_rfl (Nat.zero_le _) (P.mem_outer_of_eq_some hx))
      omega
    have heq : ∀ Q : PuncturedSkewTableau ε inner' outer, Q.colWord c =
        colSlice Q.entry c (r + 2) (H - (r + 2)) ++ colSlice Q.entry c (r + 1) 1 ++
          colSlice Q.entry c r 1 ++ colSlice Q.entry c 0 r := fun Q ↦ by
      simpa [show r + 2 - (r + 1) = 1 by omega, show r + 1 - r = 1 by omega] using
        Q.colWord_eq_split c r (r + 1) (r + 2) (Nat.le_succ _) (Nat.le_succ _) hr2
    have hbot : colSlice (P.slideUp x hx hright).entry c (r + 2) (H - (r + 2)) =
        colSlice P.entry c (r + 2) (H - (r + 2)) := colSlice_congr fun i hi _ ↦
      moveEntry_other _ (pair_ne_fst (by change i ≠ r; omega)) (pair_ne_fst (by omega)) x
    have htop : colSlice (P.slideUp x hx hright).entry c 0 r = colSlice P.entry c 0 r :=
      colSlice_congr fun i _ hi ↦
        moveEntry_other _ (pair_ne_fst (by change i ≠ r; omega)) (pair_ne_fst (by omega)) x
    have hm1 : colSlice (P.slideUp x hx hright).entry c (r + 1) 1 = [] := by
      rw [colSlice_one, show (P.slideUp x hx hright).entry (r + 1) c = none from
        (P.slideUp x hx hright).none_hole]; rfl
    have hm2 : colSlice (P.slideUp x hx hright).entry c r 1 = [x] := by
      rw [colSlice_one, show (P.slideUp x hx hright).entry r c = some x from
        moveEntry_dst _ _ _ _]; rfl
    rw [heq _, heq P, hbot, htop, hm1, hm2, colSlice_one, colSlice_one, hx, P.none_hole]; simp
  · exact colSlice_congr fun i _ _ ↦ moveEntry_other _ (pair_ne_snd hj) (pair_ne_snd hj) x
private theorem colReading_slideUp {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (x : α)
    (hx : P.entry (P.hole.1 + 1) P.hole.2 = some x) (hright) :
    (P.slideUp x hx hright).colReading = P.colReading :=
  List.flatMap_congr fun j _ ↦ colWord_slideUp_eq P x hx hright j
private theorem range_split_two {n c : ℕ} (hc : c + 1 < n) :
    List.range n = List.range c ++ [c, c + 1] ++ List.range' (c + 2) (n - (c + 2)) := by
  have h2 := (List.range'_append (s := 0) (m := c + 2) (n := n - (c + 2)) (step := 1)).symm
  rw [Nat.one_mul, Nat.zero_add, show c + 2 + (n - (c + 2)) = n by omega,
    range'_0_eq_range, range'_0_eq_range] at h2
  rw [h2, List.range_succ, List.range_succ]; simp [List.append_assoc]
private theorem entrySlice_pairwise {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) {j lo hi : ℕ}
    (hs : ∀ i, lo ≤ i → i < hi → (P.entry i j).isSome) :
    (entrySlice P.entry j lo hi).Pairwise (superColRel ε) :=
  List.pairwise_iff_getElem.mpr fun i₁ i₂ h₁ h₂ hij ↦
    P.col_rel (by omega) (entrySlice_getElem hs i₁ h₁) (entrySlice_getElem hs i₂ h₂)
private theorem colReading_slideLeft {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (y : α)
    (hy : P.entry P.hole.1 (P.hole.2 + 1) = some y)
    (hbelow : ∀ x, P.entry (P.hole.1 + 1) P.hole.2 = some x → superColRel ε y x) :
    SuperPlacticRel ε P.colReading (P.slideLeft y hy hbelow).colReading := by
  set Q := P.slideLeft y hy hbelow; set r := P.hole.1; set c := P.hole.2; set H := outer.colLen 0
  have hc1_lt : c + 1 < outer.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp
    (outer.up_left_mem (Nat.zero_le _) le_rfl (P.mem_outer_of_eq_some hy))
  have hother : ∀ j, j ≠ c → j ≠ c + 1 → P.colWord j = Q.colWord j := fun j h1 h2 ↦
    colSlice_congr fun i _ _ ↦ (moveEntry_other _ (pair_ne_snd h1) (pair_ne_snd h2) y).symm
  rw [colReading, colReading, range_split_two hc1_lt, List.flatMap_append, List.flatMap_append,
    List.flatMap_append, List.flatMap_append,
    List.flatMap_congr fun j hj ↦ hother j (by simp at hj; omega) (by simp at hj; omega),
    List.flatMap_congr fun j hj ↦
      let hm := List.mem_range'_1.mp hj; hother j (by omega) (by omega)]
  refine (SuperPlacticRel.append_left _ ?_).append_right _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  set a := inner'.colLen c; set b := outer.colLen (c + 1)
  have ha_le : a ≤ r := by_contra fun h ↦
    P.hole_notMem_inner (YoungDiagram.mem_iff_lt_colLen.mpr (by change r < a; omega))
  have hr_lt_b : r < b := YoungDiagram.mem_iff_lt_colLen.mp (P.mem_outer_of_eq_some hy)
  have hb_le_H : b ≤ H := outer.colLen_anti 0 (c + 1) (Nat.zero_le _)
  have ha1_le : inner'.colLen (c + 1) ≤ a := inner'.colLen_anti c (c + 1) (Nat.le_succ c)
  have hget : ∀ j i, a ≤ i → i < b → (i, j) ≠ P.hole → (j = c ∨ j = c + 1) →
      (P.entry i j).isSome := fun j i hi1 hi2 hne hj ↦ P.is_some_skew
    (fun hm ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp hm; rcases hj with rfl | rfl <;> omega)
    (by rcases hj with rfl | rfl
        · exact outer.up_left_mem le_rfl (Nat.le_succ c) (YoungDiagram.mem_iff_lt_colLen.mpr hi2)
        · exact YoungDiagram.mem_iff_lt_colLen.mpr hi2) hne
  have hsA := fun i h1 (h2 : i < r) ↦
    hget c i h1 (h2.trans hr_lt_b) (pair_ne_fst h2.ne) (.inl rfl)
  have hsB := fun i h1 (h2 : i < r) ↦
    hget (c + 1) i h1 (h2.trans hr_lt_b) (pair_ne_snd (Nat.succ_ne_self c)) (.inr rfl)
  have hsX := fun i (h1 : r + 1 ≤ i) h2 ↦
    hget c i (by omega) h2 (pair_ne_fst (by change i ≠ r; omega)) (.inl rfl)
  have hsU := fun i (h1 : r + 1 ≤ i) h2 ↦
    hget (c + 1) i (by omega) h2 (pair_ne_snd (Nat.succ_ne_self c)) (.inr rfl)
  set A := entrySlice P.entry c a r; set B := entrySlice P.entry (c + 1) a r
  set X := entrySlice P.entry c (r + 1) b; set U := entrySlice P.entry (c + 1) (r + 1) b
  have hsplit : ∀ (R : PuncturedSkewTableau ε inner' outer) (j : ℕ),
      R.colWord j = colSlice R.entry j b (H - b) ++ colSlice R.entry j (r + 1) (b - (r + 1)) ++
        colSlice R.entry j r 1 ++ colSlice R.entry j a (r - a) ++ colSlice R.entry j 0 a := by
    intro R j; rw [R.colWord_eq_split j a (r + 1) b (by omega) (by omega) hb_le_H,
      show r + 1 - a = (r - a) + 1 by omega, colSlice_add, show a + (r - a) = r by omega]
    simp only [List.append_assoc]; rfl
  have htop : ∀ R : PuncturedSkewTableau ε inner' outer, colSlice R.entry c 0 a = [] := fun R ↦
    colSlice_eq_nil fun i _ hi ↦ R.none_inner (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hbot : ∀ R : PuncturedSkewTableau ε inner' outer,
      colSlice R.entry (c + 1) b (H - b) = [] := fun R ↦ colSlice_eq_nil fun i hi _ ↦
    R.none_outer fun hm ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp hm; omega
  have hQ_eq : ∀ j i, i ≠ r → Q.entry i j = P.entry i j := fun j i hi ↦
    moveEntry_other _ (pair_ne_fst hi) (pair_ne_fst hi) y
  have hQ_c : ∀ j lo hi, hi ≤ r ∨ r < lo → colSlice Q.entry j lo (hi - lo) =
      (entrySlice P.entry j lo hi).reverse := fun j lo hi hdisj ↦ by
    rw [colSlice_congr fun i h1 h2 ↦ hQ_eq j i (by rcases hdisj with h | h <;> omega),
      colSlice_eq_reverse_entrySlice]
  rw [hsplit P c, htop P, colSlice_one, P.none_hole,
    colSlice_eq_reverse_entrySlice P.entry c (r + 1) b,
    colSlice_eq_reverse_entrySlice P.entry c a r, hsplit P (c + 1), hbot P, colSlice_one, hy,
    colSlice_eq_reverse_entrySlice P.entry (c + 1) (r + 1) b,
    colSlice_eq_reverse_entrySlice P.entry (c + 1) a r,
    hsplit Q c, htop Q, colSlice_one, colSlice_congr fun i h1 _ ↦ hQ_eq c i (by omega),
    hQ_c c (r + 1) b (Or.inr (Nat.lt_succ_self r)), hQ_c c a r (Or.inl le_rfl),
    show Q.entry r c = some y from moveEntry_dst _ _ _ _,
    hsplit Q (c + 1), hbot Q, colSlice_one, show Q.entry r (c + 1) = none from Q.none_hole,
    hQ_c (c + 1) (r + 1) b (Or.inr (Nat.lt_succ_self r)), hQ_c (c + 1) a r (Or.inl le_rfl),
    colSlice_congr fun i _ h2 ↦ hQ_eq (c + 1) i (by omega)]
  simp only [Option.toList_none, Option.toList_some, List.nil_append, List.append_nil]
  have hAB : A.length = B.length := by rw [entrySlice_length hsA, entrySlice_length hsB]
  have hXU : X.length = U.length := by rw [entrySlice_length hsX, entrySlice_length hsU]
  have hmid := superPlacticRel_twoCol_horiz ε A B X U y hAB hXU ?_ ?_ ?_ ?_ ?_
  · simpa only [List.append_assoc] using (hmid.append_left (colSlice P.entry c b (H - b)))
      |>.append_right (colSlice P.entry (c + 1) 0 a)
  · rw [List.pairwise_append]
    refine ⟨P.entrySlice_pairwise hsA, P.entrySlice_pairwise hsX, fun u hu v hv ↦ ?_⟩
    obtain ⟨i, _, hi2, hiu⟩ := (mem_entrySlice ha_le).mp hu
    obtain ⟨j, hj1, _, hjv⟩ := (mem_entrySlice hr_lt_b).mp hv; exact P.col_rel (by omega) hiu hjv
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨P.entrySlice_pairwise hsB, ⟨fun u hu ↦ ?_, P.entrySlice_pairwise hsU⟩,
      fun u hu v hv ↦ ?_⟩
    · obtain ⟨j, hj1, _, hju⟩ := (mem_entrySlice hr_lt_b).mp hu; exact P.col_rel (by omega) hy hju
    · obtain ⟨i, _, hi2, hiu⟩ := (mem_entrySlice ha_le).mp hu
      rcases List.mem_cons.mp hv with rfl | hv
      · exact P.col_rel hi2 hiu hy
      · obtain ⟨j, _, _, hjv⟩ := (mem_entrySlice hr_lt_b).mp hv
        exact P.col_rel (by omega) hiu hjv
  · exact fun i hi ↦ P.row_rel (Nat.lt_succ_self c)
      (entrySlice_getElem hsA i hi) (entrySlice_getElem hsB i (hAB ▸ hi))
  · exact fun i hi ↦ P.row_rel (Nat.lt_succ_self c)
      (entrySlice_getElem hsX i hi) (entrySlice_getElem hsU i (hXU ▸ hi))
  · intro x hx; obtain ⟨j, hj1, _, hjx⟩ := (mem_entrySlice hr_lt_b).mp hx
    obtain ⟨x₀, hx₀⟩ := Option.isSome_iff_exists.mp (hsX (r + 1) le_rfl (by omega))
    rcases hj1.eq_or_lt with rfl | hlt
    · exact hbelow x hjx
    · exact (hbelow x₀ hx₀).trans (P.col_rel hlt hx₀ hjx)
end PuncturedSkewTableau
/-- Every forward sliding step preserves the super-plactic equivalence class of `colReading`. -/
theorem colReading_forwardSlideStep_rel {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : forwardSlideStep P = some P') :
    SuperPlacticRel ε P.colReading P'.colReading :=
  forwardSlideStep_elim (motive := fun Q ↦ SuperPlacticRel ε P.colReading Q.colReading) h
    (fun x hx hr ↦ by rw [P.colReading_slideUp x hx hr])
    (fun y hy hb ↦ P.colReading_slideLeft y hy hb)
end PuncturedSliding
/-! ### Full Forward and Reverse Sliding, Rectification, and Confluence -/
section ForwardReverseSlide
variable {α : Type*} [LinearOrder α]
/-- Open an inner corner `c` of `S : SuperSkewTableau ε inner outer` into a punctured skew tableau
of shape `outer / eraseInnerCorner inner c` with hole at `c`. -/
def ofSkewAtInner {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    PuncturedSkewTableau ε (eraseInnerCorner inner c) outer where
  hole := c; entry := S.entry; le_outer := (eraseInnerCorner_le inner c).trans S.le
  hole_mem_outer := S.le (isInnerCorner_def _ _ _ |>.mp hc).2.1
  hole_notMem_inner h := ((mem_eraseInnerCorner_iff (isInnerCorner_iff.mp hc).2).mp h).2 rfl
  none_hole := S.none_of_mem_inner (isInnerCorner_def _ _ _ |>.mp hc).2.1
  none_inner hin := S.none_of_mem_inner (eraseInnerCorner_le inner c hin)
  none_outer hout := S.none_of_notMem_outer hout
  is_some_skew hin hout hne := S.isSome
    (fun hm ↦ hin ((mem_eraseInnerCorner_iff (isInnerCorner_iff.mp hc).2).mpr ⟨hm, hne⟩)) hout
  row_rel hj ha hb := S.row_rel' hj (fun hm ↦ by rw [S.none_inner' hm] at ha; cases ha)
    (by by_contra ho; rw [S.none_outer' ho] at hb; cases hb) ha hb
  col_rel hi ha hb := S.col_rel' hi (fun hm ↦ by rw [S.none_inner' hm] at ha; cases ha)
    (by by_contra ho; rw [S.none_outer' ho] at hb; cases hb) ha hb
private theorem colReading_ofSkewAtInner {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    (ofSkewAtInner S c hc).colReading = S.colReading :=
  List.flatMap_congr fun j _ ↦ by
    simp only [PuncturedSkewTableau.colWord, colSlice, SuperSkewTableau.colWord_def,
      range'_0_eq_range, ofSkewAtInner]; rfl
/-- Remove a terminal outer-corner hole from `P` to produce a `SuperSkewTableau` of shape
`(outer.erase P.hole) / inner'`. -/
def toSkewAtOuter {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (h : IsOuterCorner inner' outer P.hole) :
    SuperSkewTableau ε inner' (outer.erase P.hole) where
  entry := P.entry
  le c hc := (isOuterCorner_iff.mp h).2.mem_erase_iff.mpr
    ⟨P.le_outer hc, fun heq ↦ P.hole_notMem_inner (heq ▸ hc)⟩
  isSome' hin hout :=
    let ⟨hm, hne⟩ := (isOuterCorner_iff.mp h).2.mem_erase_iff.mp hout; P.is_some_skew hin hm hne
  none_inner' hin := P.none_inner hin
  none_outer' {i j} hout := by
    by_cases h1 : (i, j) = P.hole
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact P.none_hole
    · exact P.none_outer fun hm ↦ hout ((isOuterCorner_iff.mp h).2.mem_erase_iff.mpr ⟨hm, h1⟩)
  row_rel' hj _ _ ha hb := P.row_rel hj ha hb; col_rel' hi _ _ ha hb := P.col_rel hi ha hb
private theorem colReading_toSkewAtOuter {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (h : IsOuterCorner inner' outer P.hole) :
    (toSkewAtOuter P h).colReading = P.colReading := by
  have hcol_le : (outer.erase P.hole).colLen 0 ≤ outer.colLen 0 := by_contra fun hlt ↦
    (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp
      (outer.erase_le P.hole (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hlt))))
  have hrow_le : (outer.erase P.hole).rowLen 0 ≤ outer.rowLen 0 := by_contra fun hlt ↦
    (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp
      (outer.erase_le P.hole (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hlt))))
  have hcw : ∀ j, (toSkewAtOuter P h).colWord j = P.colWord j := fun j ↦ by
    have hnil : colSlice P.entry j ((outer.erase P.hole).colLen 0)
        (outer.colLen 0 - (outer.erase P.hole).colLen 0) = [] := colSlice_eq_nil fun i hi _ ↦
      (toSkewAtOuter P h).none_of_notMem_outer fun hm ↦ by
        have := YoungDiagram.mem_iff_lt_colLen.mp
          ((outer.erase P.hole).up_left_mem le_rfl (Nat.zero_le _) hm); omega
    rw [SuperSkewTableau.colWord_def, PuncturedSkewTableau.colWord,
      colSlice_split_zero P.entry j _ _ hcol_le, hnil, List.nil_append, colSlice,
      range'_0_eq_range]; rfl
  rw [SuperSkewTableau.colReading_def, PuncturedSkewTableau.colReading]
  have hr := (List.range'_append (s := 0) (m := (outer.erase P.hole).rowLen 0)
    (n := outer.rowLen 0 - (outer.erase P.hole).rowLen 0) (step := 1)).symm
  rw [Nat.one_mul, Nat.zero_add, Nat.add_sub_of_le hrow_le, range'_0_eq_range,
    range'_0_eq_range] at hr
  have htail : (List.range' ((outer.erase P.hole).rowLen 0)
      (outer.rowLen 0 - (outer.erase P.hole).rowLen 0)).flatMap P.colWord = [] :=
    List.flatMap_eq_nil_iff.mpr fun j hj ↦ by
      have hm := List.mem_range'_1.mp hj
      rw [← hcw, SuperSkewTableau.colWord_def, List.filterMap_eq_nil_iff]
      exact fun i _ ↦ (toSkewAtOuter P h).none_of_notMem_outer fun hmem ↦ by
        have := YoungDiagram.mem_iff_lt_rowLen.mp
          ((outer.erase P.hole).up_left_mem (Nat.zero_le _) le_rfl hmem); omega
  rw [hr, List.flatMap_append, htail, List.append_nil]; exact List.flatMap_congr fun j _ ↦ hcw j
/-- Open an empty outer corner `c` of `S' : SuperSkewTableau ε inner' outer'` into a punctured
skew tableau of shape `(outer'.addCell c) / inner'` with hole at `c`. -/
def ofSkewAtEmptyOuter {ε : α → ZMod 2} {inner' outer' : YoungDiagram}
    (S' : SuperSkewTableau ε inner' outer') (c : ℕ × ℕ) (hc : IsEmptyOuterCorner outer' c) :
    PuncturedSkewTableau ε inner' (outer'.addCell c) where
  hole := c; entry := S'.entry; le_outer := S'.le.trans (outer'.le_addCell c)
  hole_mem_outer := (isEmptyOuterCorner_iff.mp hc).mem_addCell_iff.mpr (Or.inr rfl)
  hole_notMem_inner h :=
    (YoungDiagram.isAddable_def _ _).mp (isEmptyOuterCorner_iff.mp hc) |>.1 (S'.le h)
  none_hole := S'.none_of_notMem_outer ((YoungDiagram.isAddable_def _ _).mp hc).1
  none_inner hin := S'.none_of_mem_inner hin
  none_outer hout := S'.none_of_notMem_outer fun hm ↦ hout (outer'.le_addCell c hm)
  is_some_skew hin hout hne :=
    S'.isSome hin (((isEmptyOuterCorner_iff.mp hc).mem_addCell_iff.mp hout).resolve_right hne)
  row_rel hj ha hb := S'.row_rel' hj (fun hm ↦ by rw [S'.none_inner' hm] at ha; cases ha)
    (by by_contra ho; rw [S'.none_outer' ho] at hb; cases hb) ha hb
  col_rel hi ha hb := S'.col_rel' hi (fun hm ↦ by rw [S'.none_inner' hm] at ha; cases ha)
    (by by_contra ho; rw [S'.none_outer' ho] at hb; cases hb) ha hb
/-- Absorb a terminal addable inner hole of `P` into `inner'`, producing a `SuperSkewTableau`
of shape `outer / (inner'.addCell P.hole)`. -/
def toSkewAtAddableInner {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) (h : inner'.IsAddable P.hole) :
    SuperSkewTableau ε (inner'.addCell P.hole) outer where
  entry := P.entry
  le c hc := (h.mem_addCell_iff.mp hc).elim (fun hm ↦ P.le_outer hm) (· ▸ P.hole_mem_outer)
  isSome' hin hout := P.is_some_skew (fun hm ↦ hin (inner'.le_addCell _ hm)) hout
    fun heq ↦ hin (h.mem_addCell_iff.mpr (Or.inr heq))
  none_inner' {i j} hin := (h.mem_addCell_iff.mp hin).elim (P.none_inner ·)
    fun heq ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact P.none_hole
  none_outer' hout := P.none_outer hout
  row_rel' hj _ _ ha hb := P.row_rel hj ha hb; col_rel' hi _ _ ha hb := P.col_rel hi ha hb
/-- Iterate `forwardSlideStep` until the hole reaches an outer corner of `outer`. -/
def forwardSlideLoop {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) : PuncturedSkewTableau ε inner' outer :=
  match _h : forwardSlideStep P with | none => P | some P' => forwardSlideLoop P'
termination_by outer.colLen 0 + outer.rowLen 0 - (P.hole.1 + P.hole.2)
decreasing_by have h1 := P.hole_sum_lt; have h2 := hole_sum_forwardSlideStep _h; omega
/-- Iterate `reverseSlideStep` until the hole reaches an addable cell of `inner'`. -/
def reverseSlideLoop {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) : PuncturedSkewTableau ε inner' outer :=
  match _h : reverseSlideStep P with | none => P | some P' => reverseSlideLoop P'
termination_by P.hole.1 + P.hole.2
decreasing_by have h1 := hole_sum_reverseSlideStep _h; omega
private theorem forwardSlideLoop_eq_of_none {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P : PuncturedSkewTableau ε inner' outer} (h : forwardSlideStep P = none) :
    forwardSlideLoop P = P := by rw [forwardSlideLoop]; split <;> simp_all
private theorem forwardSlideLoop_of_step {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : forwardSlideStep P = some P') :
    forwardSlideLoop P = forwardSlideLoop P' := by rw [forwardSlideLoop]; split <;> simp_all
private theorem reverseSlideLoop_eq_of_none {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P : PuncturedSkewTableau ε inner' outer} (h : reverseSlideStep P = none) :
    reverseSlideLoop P = P := by rw [reverseSlideLoop]; split <;> simp_all
private theorem reverseSlideLoop_of_step {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    {P P' : PuncturedSkewTableau ε inner' outer} (h : reverseSlideStep P = some P') :
    reverseSlideLoop P = reverseSlideLoop P' := by rw [reverseSlideLoop]; split <;> simp_all
private theorem forwardSlideStep_forwardSlideLoop_eq_none {ε : α → ZMod 2}
    {inner' outer : YoungDiagram} (P : PuncturedSkewTableau ε inner' outer) :
    forwardSlideStep (forwardSlideLoop P) = none := by
  cases h : forwardSlideStep P with
  | none => rw [forwardSlideLoop_eq_of_none h]; exact h
  | some P' => rw [forwardSlideLoop_of_step h]; exact forwardSlideStep_forwardSlideLoop_eq_none P'
termination_by outer.colLen 0 + outer.rowLen 0 - (P.hole.1 + P.hole.2)
decreasing_by have := P.hole_sum_lt; have := hole_sum_forwardSlideStep h; omega
private theorem reverseSlideStep_reverseSlideLoop_eq_none {ε : α → ZMod 2}
    {inner' outer : YoungDiagram} (P : PuncturedSkewTableau ε inner' outer) :
    reverseSlideStep (reverseSlideLoop P) = none := by
  cases h : reverseSlideStep P with
  | none => rw [reverseSlideLoop_eq_of_none h]; exact h
  | some P' => rw [reverseSlideLoop_of_step h]; exact reverseSlideStep_reverseSlideLoop_eq_none P'
termination_by P.hole.1 + P.hole.2
decreasing_by have := hole_sum_reverseSlideStep h; omega
private theorem colReading_forwardSlideLoop_rel {ε : α → ZMod 2} {inner' outer : YoungDiagram}
    (P : PuncturedSkewTableau ε inner' outer) :
    SuperPlacticRel ε P.colReading (forwardSlideLoop P).colReading := by
  cases h : forwardSlideStep P with | none => rw [forwardSlideLoop_eq_of_none h] | some P' =>
    rw [forwardSlideLoop_of_step h]
    exact (colReading_forwardSlideStep_rel h).trans (colReading_forwardSlideLoop_rel P')
termination_by outer.colLen 0 + outer.rowLen 0 - (P.hole.1 + P.hole.2)
decreasing_by have := P.hole_sum_lt; have := hole_sum_forwardSlideStep h; omega
private theorem reverseSlideLoop_forwardSlideLoop_eq {ε : α → ZMod 2}
    {inner' outer : YoungDiagram} (Q : PuncturedSkewTableau ε inner' outer) :
    reverseSlideLoop (forwardSlideLoop Q) = reverseSlideLoop Q := by
  cases h : forwardSlideStep Q with | none => rw [forwardSlideLoop_eq_of_none h] | some Q' =>
    rw [forwardSlideLoop_of_step h, reverseSlideLoop_forwardSlideLoop_eq Q',
      reverseSlideLoop_of_step (reverseSlideStep_of_forwardSlideStep h)]
termination_by outer.colLen 0 + outer.rowLen 0 - (Q.hole.1 + Q.hole.2)
decreasing_by have := Q.hole_sum_lt; have := hole_sum_forwardSlideStep h; omega
private theorem forwardSlideLoop_reverseSlideLoop_eq {ε : α → ZMod 2}
    {inner' outer : YoungDiagram} (Q : PuncturedSkewTableau ε inner' outer) :
    forwardSlideLoop (reverseSlideLoop Q) = forwardSlideLoop Q := by
  cases h : reverseSlideStep Q with | none => rw [reverseSlideLoop_eq_of_none h] | some Q' =>
    rw [reverseSlideLoop_of_step h, forwardSlideLoop_reverseSlideLoop_eq Q',
      forwardSlideLoop_of_step (forwardSlideStep_of_reverseSlideStep h)]
termination_by Q.hole.1 + Q.hole.2
decreasing_by have := hole_sum_reverseSlideStep h; omega
/-- Full **forward super jeu de taquin slide** starting from a skew super tableau `S` and an
inner corner `c` (`SuperRSK.tex:844-903`). Returns the reduced outer diagram `outer'` together
with the resulting skew super tableau of shape `outer' / eraseInnerCorner inner c`. -/
def forwardSlide {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    Σ outer' : YoungDiagram, SuperSkewTableau ε (eraseInnerCorner inner c) outer' :=
  let P := forwardSlideLoop (ofSkewAtInner S c hc)
  have hterm : IsOuterCorner (eraseInnerCorner inner c) outer P.hole :=
    (isOuterCorner_iff_forwardSlideStep_eq_none P).mpr
      (forwardSlideStep_forwardSlideLoop_eq_none _)
  ⟨outer.erase P.hole, toSkewAtOuter P hterm⟩
/-- The outer corner vacated by `forwardSlide S c hc`. -/
def forwardSlideCorner {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    ℕ × ℕ :=
  (forwardSlideLoop (ofSkewAtInner S c hc)).hole
theorem isEmptyOuterCorner_forwardSlideCorner {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    IsEmptyOuterCorner (forwardSlide S c hc).1 (forwardSlideCorner S c hc) :=
  (isOuterCorner_iff.mp ((isOuterCorner_iff_forwardSlideStep_eq_none _).mpr
    (forwardSlideStep_forwardSlideLoop_eq_none _))).2.isAddable_erase
theorem forwardSlide_outer_card {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    (forwardSlide S c hc).1.card + 1 = outer.card :=
  (isOuterCorner_iff.mp ((isOuterCorner_iff_forwardSlideStep_eq_none _).mpr
    (forwardSlideStep_forwardSlideLoop_eq_none _))).2.card_erase
/-- Forward super jeu de taquin sliding preserves the super-plactic class of `colReading`. -/
theorem colReading_forwardSlide_rel {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    SuperPlacticRel ε S.colReading (forwardSlide S c hc).2.colReading := by
  unfold forwardSlide; dsimp only
  rw [colReading_toSkewAtOuter, ← colReading_ofSkewAtInner S c hc]
  exact colReading_forwardSlideLoop_rel (ofSkewAtInner S c hc)
/-- Full **reverse super jeu de taquin slide** (`SSS:ReverseSlidings`, `SuperRSK.tex:1197-1263`)
starting from a skew super tableau `S'` and an empty outer corner `c_out`. Returns the enlarged
inner diagram `inner` together with the resulting skew super tableau of shape
`(outer'.addCell c_out) / inner`. -/
def reverseSlide {ε : α → ZMod 2} {inner' outer' : YoungDiagram}
    (S' : SuperSkewTableau ε inner' outer') (c_out : ℕ × ℕ)
    (hc : IsEmptyOuterCorner outer' c_out) :
    Σ inner : YoungDiagram, SuperSkewTableau ε inner (outer'.addCell c_out) :=
  let P := reverseSlideLoop (ofSkewAtEmptyOuter S' c_out hc)
  have hterm : inner'.IsAddable P.hole :=
    (isAddable_iff_reverseSlideStep_eq_none P).mpr (reverseSlideStep_reverseSlideLoop_eq_none _)
  ⟨inner'.addCell P.hole, toSkewAtAddableInner P hterm⟩
/-- The inner corner created by `reverseSlide S' c_out hc`. -/
def reverseSlideCorner {ε : α → ZMod 2} {inner' outer' : YoungDiagram}
    (S' : SuperSkewTableau ε inner' outer') (c_out : ℕ × ℕ)
    (hc : IsEmptyOuterCorner outer' c_out) : ℕ × ℕ :=
  (reverseSlideLoop (ofSkewAtEmptyOuter S' c_out hc)).hole
theorem isInnerCorner_reverseSlideCorner {ε : α → ZMod 2} {inner' outer' : YoungDiagram}
    (S' : SuperSkewTableau ε inner' outer') (c_out : ℕ × ℕ)
    (hc : IsEmptyOuterCorner outer' c_out) :
    IsInnerCorner (reverseSlide S' c_out hc).1 (outer'.addCell c_out)
      (reverseSlideCorner S' c_out hc) :=
  isInnerCorner_iff.mpr ⟨(reverseSlide S' c_out hc).2.le,
    ((isAddable_iff_reverseSlideStep_eq_none _).mpr
      (reverseSlideStep_reverseSlideLoop_eq_none _)).isCorner_addCell⟩
private theorem sigma_skew_ext {ε : α → ZMod 2} {μ₁ μ₂ ν₁ ν₂ : YoungDiagram}
    {T₁ : SuperSkewTableau ε μ₁ ν₁} {T₂ : SuperSkewTableau ε μ₂ ν₂}
    (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂) (he : ∀ i j, T₁ i j = T₂ i j) :
    (⟨μ₁, ν₁, T₁⟩ : Σ μ ν : YoungDiagram, SuperSkewTableau ε μ ν) = ⟨μ₂, ν₂, T₂⟩ := by
  subst hμ; subst hν; rw [SuperSkewTableau.ext he]
private theorem cast_outer_rev {ε : α → ZMod 2} {inner' outer₁ outer₂ : YoungDiagram}
    (ho : outer₁ = outer₂) (P₁ : PuncturedSkewTableau ε inner' outer₁)
    (P₂ : PuncturedSkewTableau ε inner' outer₂) (hh : P₁.hole = P₂.hole)
    (he : P₁.entry = P₂.entry) : (reverseSlideLoop P₁).hole = (reverseSlideLoop P₂).hole ∧
      (reverseSlideLoop P₁).entry = (reverseSlideLoop P₂).entry := by
  subst ho
  rw [PuncturedSkewTableau.ext hh fun i j ↦ congrFun (congrFun he i) j]; exact ⟨rfl, rfl⟩
private theorem cast_inner_fwd {ε : α → ZMod 2} {inner₁ inner₂ outer : YoungDiagram}
    (hi : inner₁ = inner₂) (P₁ : PuncturedSkewTableau ε inner₁ outer)
    (P₂ : PuncturedSkewTableau ε inner₂ outer) (hh : P₁.hole = P₂.hole)
    (he : P₁.entry = P₂.entry) : (forwardSlideLoop P₁).hole = (forwardSlideLoop P₂).hole ∧
      (forwardSlideLoop P₁).entry = (forwardSlideLoop P₂).entry := by
  subst hi
  rw [PuncturedSkewTableau.ext hh fun i j ↦ congrFun (congrFun he i) j]; exact ⟨rfl, rfl⟩
/-- Reverse sliding at the vacated outer corner recovers the original skew super tableau and inner
shape (`SuperRSK.tex:1261-1263`). -/
theorem reverseSlide_forwardSlide {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c) :
    let res := forwardSlide S c hc
    let c_out := forwardSlideCorner S c hc
    let hout := isEmptyOuterCorner_forwardSlideCorner S c hc
    (⟨(reverseSlide res.2 c_out hout).1, res.1.addCell c_out, (reverseSlide res.2 c_out hout).2⟩ :
        Σ μ ν : YoungDiagram, SuperSkewTableau ε μ ν) = ⟨inner, outer, S⟩ := by
  intro res c_out hout; set P₀ := ofSkewAtInner S c hc; set P₁ := forwardSlideLoop P₀
  have houter : res.1.addCell c_out = outer :=
    (isOuterCorner_iff.mp ((isOuterCorner_iff_forwardSlideStep_eq_none P₁).mpr
      (forwardSlideStep_forwardSlideLoop_eq_none P₀))).2.addCell_erase
  have hrev_P1 : reverseSlideLoop P₁ = P₀ := by
    rw [reverseSlideLoop_forwardSlideLoop_eq P₀, reverseSlideLoop_eq_of_none
      ((isAddable_iff_reverseSlideStep_eq_none P₀).mp
        (isInnerCorner_iff.mp hc).2.isAddable_erase)]
  obtain ⟨hh, he⟩ := cast_outer_rev houter (ofSkewAtEmptyOuter res.2 c_out hout) P₁ rfl rfl
  have hhole : (reverseSlideLoop (ofSkewAtEmptyOuter res.2 c_out hout)).hole = c :=
    hh.trans (congrArg PuncturedSkewTableau.hole hrev_P1)
  refine sigma_skew_ext ?_ houter fun i j ↦ by
    change (reverseSlideLoop (ofSkewAtEmptyOuter res.2 c_out hout)).entry i j = S i j
    rw [he, hrev_P1]; rfl
  change (eraseInnerCorner inner c).addCell
    (reverseSlideLoop (ofSkewAtEmptyOuter res.2 c_out hout)).hole = inner
  rw [hhole, eraseInnerCorner_def]; exact (isInnerCorner_iff.mp hc).2.addCell_erase
/-- Forward sliding at the created inner corner recovers the original skew super tableau and outer
shape (`SuperRSK.tex:1261-1263`). -/
theorem forwardSlide_reverseSlide {ε : α → ZMod 2} {inner' outer' : YoungDiagram}
    (S' : SuperSkewTableau ε inner' outer') (c_out : ℕ × ℕ)
    (hc : IsEmptyOuterCorner outer' c_out) :
    let res := reverseSlide S' c_out hc
    let c_in := reverseSlideCorner S' c_out hc
    let hin := isInnerCorner_reverseSlideCorner S' c_out hc
    (⟨eraseInnerCorner res.1 c_in, (forwardSlide res.2 c_in hin).1,
      (forwardSlide res.2 c_in hin).2⟩ : Σ μ ν : YoungDiagram, SuperSkewTableau ε μ ν) =
      ⟨inner', outer', S'⟩ := by
  intro res c_in hin; set P₀ := ofSkewAtEmptyOuter S' c_out hc; set P₁ := reverseSlideLoop P₀
  have hinner : eraseInnerCorner res.1 c_in = inner' :=
    ((isAddable_iff_reverseSlideStep_eq_none P₁).mpr
      (reverseSlideStep_reverseSlideLoop_eq_none P₀)).erase_addCell
  have hfwd_P1 : forwardSlideLoop P₁ = P₀ := by
    rw [forwardSlideLoop_reverseSlideLoop_eq P₀, forwardSlideLoop_eq_of_none
      ((isOuterCorner_iff_forwardSlideStep_eq_none P₀).mp (isOuterCorner_iff.mpr
        ⟨P₀.hole_notMem_inner, (isEmptyOuterCorner_iff.mp hc).isCorner_addCell⟩))]
  obtain ⟨hh, he⟩ := cast_inner_fwd hinner (ofSkewAtInner res.2 c_in hin) P₁ rfl rfl
  refine sigma_skew_ext hinner ?_ fun i j ↦ by
    change (forwardSlideLoop (ofSkewAtInner res.2 c_in hin)).entry i j = S' i j
    rw [he, hfwd_P1]; rfl
  change (outer'.addCell c_out).erase (forwardSlideLoop (ofSkewAtInner res.2 c_in hin)).hole =
    outer'
  rw [hh.trans (congrArg PuncturedSkewTableau.hole hfwd_P1)]
  exact (isEmptyOuterCorner_iff.mp hc).erase_addCell
end ForwardReverseSlide
/-! ### Rectification, Confluence, `P:SuperJeuDeTaquinPlactic`, and Concatenation -/
section Rectification
variable {α : Type*} [LinearOrder α]
private theorem inner_eq_bot_iff_card_zero (inner : YoungDiagram) : inner = ⊥ ↔ inner.card = 0 :=
  ⟨fun h ↦ h ▸ by simp [YoungDiagram.card], fun h ↦ SetLike.ext fun c ↦ by
    simp only [YoungDiagram.notMem_bot, iff_false]
    exact fun hc ↦ by
      have := Finset.card_pos.mpr ⟨c, hc⟩; change inner.cells.card = 0 at h; omega⟩
/-- The **rectification** `\Rec(S)` of a super skew tableau `S` (`SuperRSK.tex:904`), obtained by
iteratively applying `forwardSlide` until the inner shape becomes `⊥`. -/
def rectify {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) : Σ μ : YoungDiagram, SuperTableau ε μ :=
  if h : inner.card = 0 then
    ⟨outer, SuperSkewTableau.botEquiv ε outer (((inner_eq_bot_iff_card_zero inner).mpr h) ▸ S)⟩
  else
    let hc := isInnerCorner_botInnerCorner S.le fun hb ↦
      h ((inner_eq_bot_iff_card_zero _).mp hb)
    rectify (forwardSlide S (botInnerCorner inner) hc).2
termination_by inner.card
decreasing_by have := card_eraseInnerCorner hc; omega
/-- Rectification preserves the super-plactic equivalence class of the column reading word. -/
theorem colReading_rectify_rel {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) :
    SuperPlacticRel ε S.colReading (rectify S).2.colReading := by
  rw [rectify]
  by_cases h : inner.card = 0
  · rw [dite_eq_left h]; obtain rfl : inner = ⊥ := (inner_eq_bot_iff_card_zero inner).mpr h
    simp only [SuperSkewTableau.colReading_botEquiv]; exact .refl ε _
  · rw [dite_eq_right h]
    exact (colReading_forwardSlide_rel S (botInnerCorner inner)
      (isInnerCorner_botInnerCorner S.le
        (fun hb ↦ h ((inner_eq_bot_iff_card_zero _).mp hb)))).trans (colReading_rectify_rel _)
termination_by inner.card
decreasing_by
  have := card_eraseInnerCorner (isInnerCorner_botInnerCorner S.le
    (fun hb ↦ h ((inner_eq_bot_iff_card_zero _).mp hb))); omega
/-- Rectification coincides with super Robinson--Schensted insertion of `S.colReading`. -/
theorem rectify_eq_ofWord {ε : α → ZMod 2} {inner outer : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) :
    rectify S = ⟨SuperTableau.wordShape ε S.colReading, SuperTableau.ofWord ε S.colReading⟩ := by
  have hcs := (crossSectionProperty ε S.colReading (rectify S).2.colReading).mp
    (colReading_rectify_rel S)
  have hself : (⟨SuperTableau.wordShape ε (rectify S).2.colReading,
      SuperTableau.ofWord ε (rectify S).2.colReading⟩ : Σ μ, SuperTableau ε μ) = rectify S :=
    sigma_superTableau_eq_iff_toRows.mpr
      (by rw [SuperTableau.toRows_ofWord, SuperTableau.superRS_fst_colReading])
  exact hself.symm.trans hcs.symm
/-- Valid multi-step sequences of forward super jeu de taquin slides with arbitrary choices of
inner corners (`SuperRSK.tex:905-914`). -/
inductive ForwardSlideSeq {ε : α → ZMod 2} :
    ∀ {inner outer inner' outer' : YoungDiagram},
      SuperSkewTableau ε inner outer → SuperSkewTableau ε inner' outer' → Prop
  | refl {inner outer : YoungDiagram} (S : SuperSkewTableau ε inner outer) : ForwardSlideSeq S S
  | step {inner outer inner'' outer'' : YoungDiagram}
      (S : SuperSkewTableau ε inner outer) (c : ℕ × ℕ) (hc : IsInnerCorner inner outer c)
      {S'' : SuperSkewTableau ε inner'' outer''}
      (hrest : ForwardSlideSeq (forwardSlide S c hc).2 S'') : ForwardSlideSeq S S''
/-- Super jeu de taquin equivalence implies super-plactic equivalence of column reading words
(`SuperRSK.tex:906`). -/
theorem colReading_rel_of_slide_seq {ε : α → ZMod 2} {inner outer inner' outer' : YoungDiagram}
    {S : SuperSkewTableau ε inner outer} {S' : SuperSkewTableau ε inner' outer'}
    (h : ForwardSlideSeq S S') : SuperPlacticRel ε S.colReading S'.colReading := by
  induction h with | refl => exact .refl ε _ | step S c hc _ ih =>
    exact (colReading_forwardSlide_rel S c hc).trans ih
/-- **Confluence of super jeu de taquin** (`SuperRSK.tex:913-914`): any valid sequence of forward
slides from `S` to a straight super tableau `⟨μ, T⟩` produces `rectify S`. -/
theorem rectify_eq_of_slide_seq {ε : α → ZMod 2} {inner outer μ : YoungDiagram}
    {S : SuperSkewTableau ε inner outer} {T : SuperTableau ε μ}
    (h : ForwardSlideSeq S ((SuperSkewTableau.botEquiv ε μ).symm T)) :
    (⟨μ, T⟩ : Σ ν : YoungDiagram, SuperTableau ε ν) = rectify S := by
  have hrel := colReading_rel_of_slide_seq h
  rw [← SuperSkewTableau.colReading_botEquiv, Equiv.apply_symm_apply] at hrel
  rw [rectify_eq_ofWord, (crossSectionProperty ε S.colReading T.colReading).mp hrel]
  exact (sigma_superTableau_eq_iff_toRows.mpr
    (by rw [SuperTableau.toRows_ofWord, SuperTableau.superRS_fst_colReading])).symm
/-- **Property `P:SuperJeuDeTaquinPlactic`** (`SuperRSK.tex:908-911`): two super skew tableaux
have the same rectification iff their column reading words are super-plactic equivalent. -/
theorem superJeuDeTaquinPlactic {ε : α → ZMod 2} {inner outer inner' outer' : YoungDiagram}
    (S : SuperSkewTableau ε inner outer) (S' : SuperSkewTableau ε inner' outer') :
    rectify S = rectify S' ↔ SuperPlacticRel ε S.colReading S'.colReading := by
  rw [rectify_eq_ofWord S, rectify_eq_ofWord S', crossSectionProperty]
/-- **Worked example `Ex:SuperJeuDeTaquin`** (`SuperRSK.tex:915-1194`): rectifying the concrete
`(6, 4, 2, 2, 1, 1)/(3, 2, 2, 1)` skew tableau `exSkewTableau` yields `exTableau`. -/
theorem rectify_exSkewTableau :
    rectify exSkewTableau = ⟨isSuperTableauRows_exTabRows.shape, exTableau⟩ := by
  rw [rectify_eq_ofWord,
    ← (crossSectionProperty stdParity exTableau.colReading exSkewTableau.colReading).mp
      superplacticEquivalent_example]
  exact sigma_superTableau_eq_iff_toRows.mpr
    (by rw [SuperTableau.toRows_ofWord, SuperTableau.superRS_fst_colReading])
/-- The **insertion product** `S₁ ⋆_{St(Σ)} S₂` of two super skew tableaux
(`SSS:InsertionsSuperJeuDeTaquin`, `SuperRSK.tex:1284`). -/
noncomputable def skewTableauMul {ε : α → ZMod 2} {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (S₁ : SuperSkewTableau ε inner₁ outer₁) (S₂ : SuperSkewTableau ε inner₂ outer₂) :
    Σ μ : YoungDiagram, SuperTableau ε μ :=
  ⟨SuperTableau.wordShape ε (S₁.colReading ++ S₂.colReading),
    SuperTableau.ofWord ε (S₁.colReading ++ S₂.colReading)⟩
/-- Explicit unfolding of `skewTableauMul`. -/
theorem skewTableauMul_def {ε : α → ZMod 2} {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (S₁ : SuperSkewTableau ε inner₁ outer₁) (S₂ : SuperSkewTableau ε inner₂ outer₂) :
    skewTableauMul S₁ S₂ = ⟨SuperTableau.wordShape ε (S₁.colReading ++ S₂.colReading),
      SuperTableau.ofWord ε (S₁.colReading ++ S₂.colReading)⟩ := by unfold skewTableauMul; rfl
/-- Agreement of the skew insertion product with rectification of the skew concatenation
`[S₁, S₂]` (`SuperRSK.tex:1285-1286`). -/
theorem skewTableauMul_eq_rectify_concat {ε : α → ZMod 2}
    {inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (S₁ : SuperSkewTableau ε inner₁ outer₁) (S₂ : SuperSkewTableau ε inner₂ outer₂) :
    skewTableauMul S₁ S₂ = rectify (S₁.concat S₂) := by
  rw [skewTableauMul_def, rectify_eq_ofWord, SuperSkewTableau.colReading_concat]
end Rectification
end Papers.arxiv_2206_15451
end
