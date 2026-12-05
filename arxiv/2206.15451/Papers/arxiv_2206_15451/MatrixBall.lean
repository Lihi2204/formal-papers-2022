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

public import Papers.arxiv_2206_15451.SuperRSK
public import Mathlib.Data.List.Dedup

/-!
# Super Matrix-Ball Construction and Symmetry of Super-RSK

This module formalizes the super matrix-ball construction and proves the symmetry theorem for the
super Robinson--Schensted--Knuth correspondence under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Signed ball arrays and Steps 1--3 (`rowLabels`, `colLabels`, `ballGridStep1`, `ballCoords`,
   `ballNumbering`, `ballNextLayer`, `matrixBallSequence`, `matrixBallTRows`,
   `matrixBallQRows`)**: constructs the canonical row- and column-indexed ball grid of a signed
   two-rowed array following the four parity placement rules, numbers balls from northwest to
   southeast with consecutive integers on stacked positions, and iterates southwest-to-northeast
   string pairing until empty.
2. **Equivalence with forward super-RSK (`matrixBall_append_singleton`,
   `matrixBallConstruction_eq`, `matrixBallT`, `matrixBallQ`)**: proves that appending a final
   couple `(x, y)` row-inserts `y` into `matrixBallTRows` and appends `x` to the newly created
   cell of `matrixBallQRows`, establishing `(T(Ba(w)), Q(Ba(w))) = (T(w), Q(w))`.
3. **Symmetry of super-RSK (`symmetryRSK`, `superRSK_symmetry_diagram`)**: proves that passing
   from `w` to `signedTwoRowInv ε₂ w` transposes the Step-1 ball array (up to order-preserving
   coordinate shift) and exchanges `matrixBallTRows` with `matrixBallQRows`, proving
   `HasRSKSymmetry ε₁ ε₂ w` for all valid signed two-rowed arrays `w`.
4. **Worked examples**: verifies the matrix-ball construction and its symmetry on the paper's
   worked examples over `Fin 6` and `ℕ`.
-/

public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

/-! ### Abstract Coordinate Sorting, Step 2 Numbering, and Step 3 Layer Extraction -/

section AbstractMatrixBall

private theorem le_foldr_max {x : ℕ} {L : List ℕ} (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with | nil => simp at h | cons _ _ ih =>
    exact (mem_cons.mp h).elim (· ▸ le_max_left _ _) fun h' ↦ (ih h').trans (le_max_right _ _)
private theorem exists_mem_eq_foldr_max {L : List ℕ} (h : 0 < L.foldr max 0) :
    ∃ x ∈ L, x = L.foldr max 0 := by
  induction L with | nil => simp at h | cons n ns ih =>
    simp only [foldr_cons] at h ⊢; rcases le_total (ns.foldr max 0) n with hle | hle
    · exact ⟨n, mem_cons_self, (max_eq_left hle).symm⟩
    · obtain ⟨x, hx, hx'⟩ := ih (by omega)
      exact ⟨x, mem_cons_of_mem _ hx, hx'.trans (max_eq_right hle).symm⟩
private theorem foldr_max_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    L₁.foldr max 0 = L₂.foldr max 0 := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih] | swap _ _ _ =>
    simp [Nat.max_left_comm] | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- Pair consecutive elements `(r_a, c_a)` and `(r_{a+1}, c_{a+1})` of a southwest-to-northeast
ball string into new ball positions `(r_a, c_{a+1})`. -/
def pairBallString {R C : Type*} (s : List (R × C)) : List (R × C) :=
  s.zipWith (fun a b ↦ (a.1, b.2)) s.tail
theorem pairBallString_def {R C : Type*} (s : List (R × C)) :
    pairBallString s = s.zipWith (fun a b ↦ (a.1, b.2)) s.tail := (rfl)
@[simp] theorem pairBallString_nil {R C : Type*} :
    pairBallString ([] : List (R × C)) = [] := (rfl)
@[simp] theorem pairBallString_singleton {R C : Type*} (p : R × C) :
    pairBallString [p] = [] := (rfl)
@[simp] theorem pairBallString_cons_cons {R C : Type*} (a b : R × C) (rest : List (R × C)) :
    pairBallString (a :: b :: rest) = (a.1, b.2) :: pairBallString (b :: rest) := (rfl)
@[simp] theorem length_pairBallString {R C : Type*} (s : List (R × C)) :
    (pairBallString s).length = s.length - 1 := by simp [pairBallString_def]
variable {R C : Type*} [LinearOrder R] [LinearOrder C]
/-- Sort a list of ball coordinates `(r, c)` in lexicographic order `R ×ₗ C` (top-to-bottom,
breaking ties left-to-right). -/
def sortBallCoords (B : List (R × C)) : List (R × C) :=
  B.mergeSort fun a b ↦ decide (toLex a ≤ toLex b)
theorem sortBallCoords_def (B : List (R × C)) :
    sortBallCoords B = B.mergeSort fun a b ↦ decide (toLex a ≤ toLex b) := (rfl)
@[simp] theorem sortBallCoords_nil : sortBallCoords ([] : List (R × C)) = [] := by
  simp [sortBallCoords_def]
theorem sortBallCoords_perm (B : List (R × C)) : (sortBallCoords B).Perm B := mergeSort_perm B _
@[simp] theorem length_sortBallCoords (B : List (R × C)) :
    (sortBallCoords B).length = B.length := (sortBallCoords_perm B).length_eq
theorem sortedLE_map_toLex_sortBallCoords (B : List (R × C)) :
    ((sortBallCoords B).map toLex).SortedLE := by
  rw [sortedLE_iff_pairwise, pairwise_map, sortBallCoords_def]
  exact (pairwise_mergeSort (le := fun a b ↦ decide (toLex a ≤ toLex b))
    (fun _ _ _ h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (fun a b ↦ by rcases le_total (toLex a) (toLex b) with h | h <;> simp [h]) B).imp
    of_decide_eq_true
theorem sortBallCoords_eq_of_perm_of_sortedLE {L B : List (R × C)} (hp : L.Perm B)
    (hs : (L.map toLex).SortedLE) : sortBallCoords B = L :=
  Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ toLex.injective (le_antisymm hab hba))
    (pairwise_map.mp (sortedLE_iff_pairwise.mp (sortedLE_map_toLex_sortBallCoords B)))
    (pairwise_map.mp (sortedLE_iff_pairwise.mp hs)) ((sortBallCoords_perm B).trans hp.symm)
theorem sortBallCoords_eq_self_of_sortedLE {L : List (R × C)} (hs : (L.map toLex).SortedLE) :
    sortBallCoords L = L := sortBallCoords_eq_of_perm_of_sortedLE Perm.rfl hs
theorem sortBallCoords_eq_iff_perm {B₁ B₂ : List (R × C)} :
    sortBallCoords B₁ = sortBallCoords B₂ ↔ B₁.Perm B₂ :=
  ⟨fun h ↦ (sortBallCoords_perm B₁).symm.trans (h ▸ sortBallCoords_perm B₂),
    fun h ↦ sortBallCoords_eq_of_perm_of_sortedLE ((sortBallCoords_perm B₂).trans h.symm)
      (sortedLE_map_toLex_sortBallCoords B₂)⟩
private def nwMaxIn (numbered : List ((R × C) × ℕ)) (p : R × C) : ℕ :=
  ((numbered.filter fun q ↦ decide (q.1.1 ≤ p.1 ∧ q.1.2 ≤ p.2)).map Prod.snd).foldr max 0
private def ballNumberingSorted (L : List (R × C)) : List ((R × C) × ℕ) :=
  L.foldl (fun acc p ↦ acc ++ [(p, nwMaxIn acc p + 1)]) []
/-- **Step 2 of the super matrix-ball construction (`ballNumbering`)**: sorts balls from
top-leftmost to bottom-rightmost and fills each ball with `1` plus the largest integer occurring
northwest of it (assigning consecutive integers to stacked balls at the same position). -/
def ballNumbering (B : List (R × C)) : List ((R × C) × ℕ) :=
  ballNumberingSorted (sortBallCoords B)
theorem ballNumbering_def (B : List (R × C)) : ballNumbering B = (sortBallCoords B).foldl
    (fun acc p ↦ acc ++ [(p, ((acc.filter fun q ↦
      decide (q.1.1 ≤ p.1 ∧ q.1.2 ≤ p.2)).map Prod.snd).foldr max 0 + 1)]) [] := (rfl)
@[simp] theorem ballNumbering_nil : ballNumbering ([] : List (R × C)) = [] := by
  simp [ballNumbering_def]
private theorem ballNumberingSorted_snoc (L : List (R × C)) (p : R × C) :
    ballNumberingSorted (L ++ [p]) = ballNumberingSorted L ++
      [(p, nwMaxIn (ballNumberingSorted L) p + 1)] := by simp [ballNumberingSorted]
private theorem map_fst_ballNumberingSorted (L : List (R × C)) :
    (ballNumberingSorted L).map Prod.fst = L := by induction L using reverseRecOn with
  | nil => rfl | append_singleton L p ih => simp [ballNumberingSorted_snoc, ih]
@[simp] theorem map_fst_ballNumbering (B : List (R × C)) :
    (ballNumbering B).map Prod.fst = sortBallCoords B := map_fst_ballNumberingSorted _
@[simp] theorem length_ballNumbering (B : List (R × C)) :
    (ballNumbering B).length = B.length := by
  rw [← length_map Prod.fst, map_fst_ballNumbering, length_sortBallCoords]
/-- Southwest-to-northeast string of balls carrying label `j` in `ballNumbering B`. -/
def ballString (B : List (R × C)) (j : ℕ) : List (R × C) :=
  (((ballNumbering B).filter fun q ↦ q.2 == j).map Prod.fst).reverse
theorem ballString_def (B : List (R × C)) (j : ℕ) :
    ballString B j = (((ballNumbering B).filter fun q ↦ q.2 == j).map Prod.fst).reverse := (rfl)
/-- Maximum integer label appearing in `ballNumbering B` (`0` when `B` is empty). -/
def ballMaxLabel (B : List (R × C)) : ℕ := ((ballNumbering B).map Prod.snd).foldr max 0
theorem ballMaxLabel_def (B : List (R × C)) :
    ballMaxLabel B = ((ballNumbering B).map Prod.snd).foldr max 0 := (rfl)
@[simp] theorem ballMaxLabel_nil : ballMaxLabel ([] : List (R × C)) = 0 := by
  simp [ballMaxLabel_def]
/-- **Step 3 single-step layer transition (`ballNextLayer`)**: pairs consecutive
southwest-to-northeast balls `(r_a, c_a), (r_{a+1}, c_{a+1})` of each label
`1 ≤ j ≤ ballMaxLabel B` into `(r_a, c_{a+1})` and canonicalizes via `sortBallCoords`. -/
def ballNextLayer (B : List (R × C)) : List (R × C) := sortBallCoords
  ((List.range' 1 (ballMaxLabel B)).flatMap fun j ↦ pairBallString (ballString B j))
theorem ballNextLayer_def (B : List (R × C)) : ballNextLayer B = sortBallCoords
    ((List.range' 1 (ballMaxLabel B)).flatMap fun j ↦ pairBallString (ballString B j)) := (rfl)
@[simp] theorem ballNextLayer_nil : ballNextLayer ([] : List (R × C)) = [] := by
  simp [ballNextLayer_def]
theorem one_le_snd_of_mem_ballNumbering {B : List (R × C)} {q : (R × C) × ℕ}
    (hq : q ∈ ballNumbering B) : 1 ≤ q.2 := by
  suffices ∀ L : List (R × C), ∀ q ∈ ballNumberingSorted L, 1 ≤ q.2 from this _ q hq
  intro L; induction L using reverseRecOn with
  | nil => simp [ballNumberingSorted] | append_singleton L p ih =>
    rw [ballNumberingSorted_snoc]; intro q hq
    exact (mem_append.mp hq).elim (ih q) fun h ↦ (mem_singleton.mp h) ▸ Nat.le_add_left 1 _
theorem pairwise_sw_ne_ballString (B : List (R × C)) (j : ℕ) :
    (ballString B j).Pairwise (fun u v ↦ v.1 < u.1 ∧ u.2 < v.2) := by
  have hfst : ∀ (L : List (R × C)) {a : ℕ} (ha : a < (ballNumberingSorted L).length),
      (ballNumberingSorted L)[a].1 = L[a]'(by
        have h := ha; rw [← length_map Prod.fst, map_fst_ballNumberingSorted] at h; exact h) := by
    intro L a ha; have haL : a < L.length := by
      have h := ha; rw [← length_map Prod.fst, map_fst_ballNumberingSorted] at h; exact h
    have hq := congrArg (·[a]?) (map_fst_ballNumberingSorted L)
    rw [getElem?_map, getElem?_eq_getElem ha, getElem?_eq_getElem haL] at hq
    exact Option.some.inj hq
  have hnw : ∀ (L : List (R × C)) {a b : ℕ} (hab : a < b)
      (hb : b < (ballNumberingSorted L).length),
      (ballNumberingSorted L)[a].1.1 ≤ (ballNumberingSorted L)[b].1.1 →
      (ballNumberingSorted L)[a].1.2 ≤ (ballNumberingSorted L)[b].1.2 →
      (ballNumberingSorted L)[a].2 < (ballNumberingSorted L)[b].2 := by
    intro L a b hab; induction L using reverseRecOn with
    | nil => intro hb; simp [ballNumberingSorted] at hb | append_singleton L p ih =>
      simp only [ballNumberingSorted_snoc, length_append, length_singleton]; intro hb hr hc
      by_cases hbL : b < (ballNumberingSorted L).length
      · simp only [getElem_append_left (hab.trans hbL), getElem_append_left hbL] at hr hc ⊢
        exact ih hbL hr hc
      · obtain rfl : b = (ballNumberingSorted L).length := by omega
        simp only [getElem_append_left hab, getElem_append_right le_rfl, Nat.sub_self,
          getElem_singleton] at hr hc ⊢
        exact Nat.lt_succ_of_le (le_foldr_max (mem_map_of_mem (mem_filter.mpr
          ⟨getElem_mem hab, decide_eq_true ⟨hr, hc⟩⟩)))
  rw [ballString_def, pairwise_reverse, pairwise_map, pairwise_filter, pairwise_iff_getElem]
  have hlex := pairwise_iff_getElem.mp
    (pairwise_map.mp (sortedLE_iff_pairwise.mp (sortedLE_map_toLex_sortBallCoords B)))
  intro a b ha hb hab hja hjb; rw [beq_iff_eq] at hja hjb
  have hab_lex := hlex a b (by simpa using ha) (by simpa using hb) hab
  rw [← hfst (sortBallCoords B) (hab.trans hb), ← hfst (sortBallCoords B) hb,
    Prod.Lex.toLex_le_toLex] at hab_lex
  have hnot_nw : ¬ ((ballNumbering B)[a].1.1 ≤ (ballNumbering B)[b].1.1 ∧
      (ballNumbering B)[a].1.2 ≤ (ballNumbering B)[b].1.2) :=
    fun ⟨hr, hc⟩ ↦ absurd (hja.trans hjb.symm) (hnw _ hab hb hr hc).ne
  exact hab_lex.elim (fun hr ↦ ⟨hr, not_le.mp fun hc ↦ hnot_nw ⟨hr.le, hc⟩⟩)
    fun ⟨hr, hc⟩ ↦ absurd ⟨hr.le, hc⟩ hnot_nw
private theorem exists_pred_label_nw {L : List (R × C)} {q : (R × C) × ℕ}
    (hq : q ∈ ballNumberingSorted L) {i : ℕ} (hi : 1 ≤ i) (hij : i < q.2) :
    ∃ q' ∈ ballNumberingSorted L, q'.2 = i ∧ q'.1.1 ≤ q.1.1 ∧ q'.1.2 ≤ q.1.2 := by
  induction L using reverseRecOn generalizing q i with
  | nil => simp [ballNumberingSorted] at hq | append_singleton L p ih =>
    rw [ballNumberingSorted_snoc] at hq ⊢; rcases mem_append.mp hq with hqL | hqp
    · obtain ⟨q', hq'L, h⟩ := ih hqL hi hij; exact ⟨q', mem_append_left _ hq'L, h⟩
    · obtain rfl := mem_singleton.mp hqp; dsimp only at hij ⊢
      obtain ⟨m, hm_mem, hm_eq⟩ :=
        exists_mem_eq_foldr_max (show 0 < nwMaxIn (ballNumberingSorted L) p by omega)
      obtain ⟨q₁, hq₁_filt, hq₁_snd⟩ := mem_map.mp hm_mem
      obtain ⟨hq₁L, hq₁_nw⟩ := mem_filter.mp hq₁_filt
      obtain ⟨hr₁, hc₁⟩ := of_decide_eq_true hq₁_nw
      have hq₁_val : q₁.2 = nwMaxIn (ballNumberingSorted L) p := hq₁_snd.trans hm_eq
      rcases (Nat.le_of_lt_succ hij).lt_or_eq with hlt | rfl
      · obtain ⟨q', hq'L, hq'i, hr', hc'⟩ := ih hq₁L hi (hq₁_val.symm ▸ hlt)
        exact ⟨q', mem_append_left _ hq'L, hq'i, hr'.trans hr₁, hc'.trans hc₁⟩
      · exact ⟨q₁, mem_append_left _ hq₁L, hq₁_val, hr₁, hc₁⟩
theorem ballString_ne_nil_of_le_ballMaxLabel {B : List (R × C)} {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ ballMaxLabel B) : ballString B j ≠ [] := by
  rw [ballMaxLabel_def] at hj₂
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    exists_mem_eq_foldr_max (show 0 < ((ballNumbering B).map Prod.snd).foldr max 0 by omega)
  obtain ⟨q, hq_mem, rfl⟩ := mem_map.mp hm_mem
  obtain ⟨q', hq', rfl⟩ : ∃ q' ∈ ballNumbering B, q'.2 = j := by
    rcases (hm_eq ▸ hj₂).lt_or_eq with hlt | heq
    · obtain ⟨q', hq', hq'j, -⟩ := exists_pred_label_nw hq_mem hj₁ hlt; exact ⟨q', hq', hq'j⟩
    · exact ⟨q, hq_mem, heq.symm⟩
  rw [ballString_def, ne_eq, reverse_eq_nil_iff, map_eq_nil_iff, filter_eq_nil_iff]
  exact fun hall ↦ absurd (beq_self_eq_true q'.2) (hall q' hq')
@[simp] theorem ballMaxLabel_eq_zero_iff (B : List (R × C)) : ballMaxLabel B = 0 ↔ B = [] := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact ballMaxLabel_nil⟩; rcases B with _ | ⟨p, B⟩; · rfl
  have hmem := getElem_mem (show 0 < (ballNumbering (p :: B)).length by simp)
  have h1 := one_le_snd_of_mem_ballNumbering hmem
  have hle : (ballNumbering (p :: B))[0].2 ≤ ballMaxLabel (p :: B) :=
    le_foldr_max (mem_map_of_mem hmem); omega
theorem length_ballNextLayer_lt {B : List (R × C)} (hB : B ≠ []) :
    (ballNextLayer B).length < B.length := by
  rw [ballNextLayer_def, length_sortBallCoords, length_flatMap]
  have hM : 1 ≤ ballMaxLabel B := by have := mt (ballMaxLabel_eq_zero_iff B).mp hB; omega
  have hbound : ∀ (L : List ((R × C) × ℕ)) (S : List ℕ), S.Nodup →
      (∀ j ∈ S, 1 ≤ (L.filter fun q ↦ q.2 == j).length) →
      (S.map fun j ↦ (L.filter fun q ↦ q.2 == j).length - 1).sum + S.length ≤ L.length := by
    intro L S hnd hall; induction S generalizing L with | nil => simp | cons j S ih =>
      obtain ⟨hj, hS⟩ := nodup_cons.mp hnd; have hr1 := hall j mem_cons_self
      have hsub : ∀ r ∈ S, ((L.filter fun q ↦ !(q.2 == j)).filter fun q ↦ q.2 == r) =
          L.filter fun q ↦ q.2 == r := fun r hr ↦ filter_filter.trans <| filter_congr fun q _ ↦
        by by_cases hqr : q.2 = r <;> simp [hqr, show r ≠ j from fun h ↦ hj (h ▸ hr)]
      have hpart := ih (L.filter fun q ↦ !(q.2 == j)) hS fun r hr ↦
        hsub r hr ▸ hall r (mem_cons_of_mem _ hr)
      rw [map_congr_left fun r hr ↦ congrArg (·.length - 1) (hsub r hr)] at hpart
      have hlen :=
        (length_eq_length_filter_add (f := fun q : (R × C) × ℕ ↦ q.2 == j) (l := L)).symm
      simp only [map_cons, sum_cons, length_cons]; omega
  have hbd := hbound (ballNumbering B) (List.range' 1 (ballMaxLabel B)) nodup_range' fun j hj ↦ by
    obtain ⟨k, _, rfl⟩ := mem_range'.mp hj
    have hne := ballString_ne_nil_of_le_ballMaxLabel (B := B) (j := 1 + 1 * k) (by omega)
      (by omega)
    rw [ballString_def, ne_eq, reverse_eq_nil_iff, map_eq_nil_iff] at hne
    exact length_pos_iff.mpr hne
  simp_rw [length_pairBallString, ballString_def, length_reverse, length_map]
  simp only [length_range', length_ballNumbering] at hbd; omega
/-- **Step 3 full layer sequence (`matrixBallSequence`)**: collects `[B, ballNextLayer B, ...]`
until reaching the empty ball array. -/
def matrixBallSequence (B : List (R × C)) : List (List (R × C)) := if h : B = [] then [] else
  have : (ballNextLayer B).length < B.length := length_ballNextLayer_lt h
  sortBallCoords B :: matrixBallSequence (ballNextLayer B)
termination_by B.length
decreasing_by assumption
@[simp] theorem matrixBallSequence_nil : matrixBallSequence ([] : List (R × C)) = [] := by
  rw [matrixBallSequence]; simp
theorem matrixBallSequence_of_ne_nil {B : List (R × C)} (h : B ≠ []) :
    matrixBallSequence B = sortBallCoords B :: matrixBallSequence (ballNextLayer B) := by
  rw [matrixBallSequence, dite_eq_right_iff.mpr fun hc ↦ absurd hc h]
theorem matrixBallSequence_congr_perm {B₁ B₂ : List (R × C)} (hp : B₁.Perm B₂) :
    matrixBallSequence B₁ = matrixBallSequence B₂ := by
  have hb : ballNumbering B₁ = ballNumbering B₂ := by
    rw [ballNumbering, ballNumbering, sortBallCoords_eq_iff_perm.mpr hp]
  by_cases h₁ : B₁ = []
  · subst h₁; obtain rfl := hp.nil_eq; rfl
  · have h₂ : B₂ ≠ [] := by rintro rfl; exact h₁ hp.symm.nil_eq.symm
    have hnext : ballNextLayer B₁ = ballNextLayer B₂ := by
      simp only [ballNextLayer_def, ballMaxLabel_def, ballString_def, hb]
    rw [matrixBallSequence_of_ne_nil h₁, matrixBallSequence_of_ne_nil h₂,
      sortBallCoords_eq_iff_perm.mpr hp, hnext]
/-- Leftmost column coordinates for labels `1, ..., ballMaxLabel B` in a ball layer `B`. -/
def ballLayerLeftmostCols (B : List (R × C)) : List C :=
  (List.range' 1 (ballMaxLabel B)).filterMap fun j ↦ ((ballString B j).head?).map Prod.snd
/-- Topmost row coordinates for labels `1, ..., ballMaxLabel B` in a ball layer `B`. -/
def ballLayerTopmostRows (B : List (R × C)) : List R :=
  (List.range' 1 (ballMaxLabel B)).filterMap fun j ↦ ((ballString B j).getLast?).map Prod.fst
theorem ballLayerLeftmostCols_def (B : List (R × C)) : ballLayerLeftmostCols B =
    (List.range' 1 (ballMaxLabel B)).filterMap fun j ↦
      ((ballString B j).head?).map Prod.snd := (rfl)
theorem ballLayerTopmostRows_def (B : List (R × C)) : ballLayerTopmostRows B =
    (List.range' 1 (ballMaxLabel B)).filterMap fun j ↦
      ((ballString B j).getLast?).map Prod.fst := (rfl)
@[simp] theorem ballLayerLeftmostCols_nil :
    ballLayerLeftmostCols ([] : List (R × C)) = [] := by simp [ballLayerLeftmostCols_def]
@[simp] theorem ballLayerTopmostRows_nil :
    ballLayerTopmostRows ([] : List (R × C)) = [] := by simp [ballLayerTopmostRows_def]
/-! #### Order-Embedding Functoriality and Transpose Symmetry on Abstract Coordinates -/
section OrderEmbeddingAndTranspose
private theorem map_ballNumberingSorted_of_le_iff {R₁ C₁ R₂ C₂ : Type*} [LinearOrder R₁]
    [LinearOrder C₁] [LinearOrder R₂] [LinearOrder C₂] (f : R₁ × C₁ → R₂ × C₂)
    (hf : ∀ a b : R₁ × C₁, (f a).1 ≤ (f b).1 ∧ (f a).2 ≤ (f b).2 ↔ a.1 ≤ b.1 ∧ a.2 ≤ b.2)
    (L : List (R₁ × C₁)) :
    (ballNumberingSorted L).map (fun q ↦ (f q.1, q.2)) = ballNumberingSorted (L.map f) := by
  induction L using reverseRecOn with | nil => rfl | append_singleton L p ih =>
    rw [map_append, map_singleton, ballNumberingSorted_snoc, ballNumberingSorted_snoc,
      map_append, map_singleton, ih]
    refine congrArg (_ ++ ·) (congrArg List.singleton (Prod.ext rfl (congrArg (· + 1) ?_)))
    rw [← ih, nwMaxIn, nwMaxIn, filter_map, map_map]
    exact congrArg (fun M : List ((R₁ × C₁) × ℕ) ↦ (M.map Prod.snd).foldr max 0)
      (filter_congr fun q _ ↦ by simp only [Function.comp_def, hf])
variable {R' C' : Type*} [LinearOrder R'] [LinearOrder C']
private theorem map_sortBallCoords_orderEmbedding (fr : R ↪o R') (fc : C ↪o C')
    (B : List (R × C)) :
    (sortBallCoords B).map (Prod.map fr fc) = sortBallCoords (B.map (Prod.map fr fc)) := by
  symm; refine sortBallCoords_eq_of_perm_of_sortedLE ((sortBallCoords_perm B).map _) ?_
  rw [sortedLE_iff_pairwise, pairwise_map, pairwise_map]
  exact (pairwise_map.mp (sortedLE_iff_pairwise.mp (sortedLE_map_toLex_sortBallCoords B))).imp
    fun hab ↦ Prod.Lex.toLex_le_toLex.mpr <| (Prod.Lex.toLex_le_toLex.mp hab).elim
      (fun h ↦ Or.inl (fr.lt_iff_lt.mpr h))
      fun ⟨h1, h2⟩ ↦ Or.inr ⟨congrArg fr h1, fc.le_iff_le.mpr h2⟩
private theorem map_ballNumbering_orderEmbedding (fr : R ↪o R') (fc : C ↪o C')
    (B : List (R × C)) : (ballNumbering B).map (fun q ↦ (Prod.map fr fc q.1, q.2)) =
      ballNumbering (B.map (Prod.map fr fc)) := by
  rw [ballNumbering, ballNumbering, ← map_sortBallCoords_orderEmbedding fr fc B]
  exact map_ballNumberingSorted_of_le_iff _
    (fun _ _ ↦ by simp [Prod.map, fr.le_iff_le, fc.le_iff_le]) _
private theorem map_ballString_orderEmbedding (fr : R ↪o R') (fc : C ↪o C') (B : List (R × C))
    (j : ℕ) : (ballString B j).map (Prod.map fr fc) = ballString (B.map (Prod.map fr fc)) j := by
  rw [ballString_def, ballString_def, ← map_ballNumbering_orderEmbedding fr fc B,
    ← map_reverse, filter_map, map_map, map_map]; simp [Function.comp_def]
theorem map_matrixBallSequence_orderEmbedding (fr : R ↪o R') (fc : C ↪o C') (B : List (R × C)) :
    (matrixBallSequence B).map (List.map (Prod.map fr fc)) =
      matrixBallSequence (B.map (Prod.map fr fc)) := by
  have hm : ∀ X, ballMaxLabel (X.map (Prod.map fr fc)) = ballMaxLabel X := fun X ↦ by
    rw [ballMaxLabel_def, ballMaxLabel_def, ← map_ballNumbering_orderEmbedding fr fc X, map_map]
    rfl
  have hp : ∀ s : List (R × C),
      (pairBallString s).map (Prod.map fr fc) = pairBallString (s.map (Prod.map fr fc)) := by
    intro s; induction s with
    | nil => rfl | cons _ s ihs => cases s with | nil => rfl | cons _ _ => simp [Prod.map, ihs]
  obtain ⟨n, hn⟩ : ∃ n, B.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing B with | _ n ih =>
    by_cases hB : B = []
    · subst hB; simp
    · have hnext : (ballNextLayer B).map (Prod.map fr fc) =
          ballNextLayer (B.map (Prod.map fr fc)) := by
        rw [ballNextLayer_def, ballNextLayer_def, map_sortBallCoords_orderEmbedding fr fc, hm,
          map_flatMap]
        exact congrArg sortBallCoords (flatMap_congr fun j _ ↦ by
          rw [← map_ballString_orderEmbedding fr fc B j, hp])
      rw [matrixBallSequence_of_ne_nil hB, matrixBallSequence_of_ne_nil
        (B := B.map (Prod.map fr fc)) (by simp [hB]), map_cons,
        map_sortBallCoords_orderEmbedding fr fc, ← hnext]
      exact congrArg _ (ih _ (hn ▸ length_ballNextLayer_lt hB) (ballNextLayer B) rfl)
theorem map_ballLayerLeftmostCols_orderEmbedding (fr : R ↪o R') (fc : C ↪o C')
    (B : List (R × C)) :
    (ballLayerLeftmostCols B).map fc = ballLayerLeftmostCols (B.map (Prod.map fr fc)) := by
  rw [ballLayerLeftmostCols_def, ballLayerLeftmostCols_def, ballMaxLabel_def, ballMaxLabel_def,
    ← map_ballNumbering_orderEmbedding fr fc B, map_map, map_filterMap]
  refine filterMap_congr fun j _ ↦ ?_; rw [← map_ballString_orderEmbedding fr fc B j, head?_map]
  cases (ballString B j).head? <;> simp [Prod.map]
theorem map_ballLayerTopmostRows_orderEmbedding (fr : R ↪o R') (fc : C ↪o C') (B : List (R × C)) :
    (ballLayerTopmostRows B).map fr = ballLayerTopmostRows (B.map (Prod.map fr fc)) := by
  rw [ballLayerTopmostRows_def, ballLayerTopmostRows_def, ballMaxLabel_def, ballMaxLabel_def,
    ← map_ballNumbering_orderEmbedding fr fc B, map_map, map_filterMap]
  refine filterMap_congr fun j _ ↦ ?_
  rw [← map_ballString_orderEmbedding fr fc B j, getLast?_map]
  cases (ballString B j).getLast? <;> simp [Prod.map]
end OrderEmbeddingAndTranspose

section CoordinateSwapSymmetry
private def IsNWLinearExt (L : List (R × C)) : Prop :=
  L.Pairwise fun a b ↦ ¬ (b.1 < a.1 ∧ b.2 ≤ a.2) ∧ ¬ (b.1 ≤ a.1 ∧ b.2 < a.2)
private theorem isNWLinearExt_sortBallCoords (B : List (R × C)) :
    IsNWLinearExt (sortBallCoords B) :=
  (pairwise_map.mp (sortedLE_iff_pairwise.mp (sortedLE_map_toLex_sortBallCoords B))).imp
    fun hab ↦ (Prod.Lex.toLex_le_toLex.mp hab).elim
      (fun hr ↦ ⟨fun h ↦ lt_asymm hr h.1, fun h ↦ not_le_of_gt hr h.1⟩)
      fun ⟨hreq, hcle⟩ ↦ ⟨fun h ↦ h.1.ne hreq.symm, fun h ↦ not_lt_of_ge hcle h.2⟩
private theorem ballNumberingSorted_perm_of_isNWLinearExt {L₁ L₂ : List (R × C)}
    (h₁ : IsNWLinearExt L₁) (h₂ : IsNWLinearExt L₂) (hp : L₁.Perm L₂) :
    (ballNumberingSorted L₁).Perm (ballNumberingSorted L₂) := by
  have hnwp : ∀ {N₁ N₂ : List ((R × C) × ℕ)}, N₁.Perm N₂ → ∀ p, nwMaxIn N₁ p = nwMaxIn N₂ p :=
    fun h p ↦ foldr_max_perm ((h.filter _).map Prod.snd)
  have hlast : ∀ {x : R × C} {L : List (R × C)}, x ∈ L → ∃ A B, L = A ++ x :: B ∧ x ∉ B := by
    classical
    intro x L hx; induction L with | nil => simp at hx | cons y L ih =>
      by_cases hxt : x ∈ L
      · obtain ⟨A, B, rfl, hxB⟩ := ih hxt; exact ⟨y :: A, B, rfl, hxB⟩
      · obtain rfl := (mem_cons.mp hx).resolve_right hxt; exact ⟨[], L, rfl, hxt⟩
  have hins : ∀ (A B : List (R × C)) {p : R × C},
      (∀ q ∈ B, ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∧ ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2)) →
      (ballNumberingSorted (A ++ p :: B)).Perm (ballNumberingSorted (A ++ B ++ [p])) := by
    intro A B p hinc; induction B using reverseRecOn with
    | nil => simp | append_singleton B q ih =>
      obtain ⟨hqp, hpq⟩ := hinc q (by simp)
      have hB := ih fun x hx ↦ hinc x (mem_append_left _ hx)
      rw [show A ++ p :: (B ++ [q]) = (A ++ p :: B) ++ [q] by simp,
        show A ++ (B ++ [q]) ++ [p] = (A ++ B ++ [q]) ++ [p] by simp, ballNumberingSorted_snoc,
        ballNumberingSorted_snoc, ballNumberingSorted_snoc, hnwp hB q, ballNumberingSorted_snoc]
      simp only [nwMaxIn, filter_append, filter_cons, filter_nil, hpq, hqp,
        decide_false, Bool.false_eq_true, ↓reduceIte, append_nil]
      refine (hB.append_right _).trans ?_
      rw [ballNumberingSorted_snoc, append_assoc, append_assoc]
      exact Perm.append_left _ (Perm.swap _ _ [])
  induction L₂ using reverseRecOn generalizing L₁ with
  | nil => rw [hp.symm.nil_eq] | append_singleton L₂' p ih =>
    obtain ⟨A, B, rfl, hpB⟩ := hlast (hp.symm.subset (mem_append_right _ (mem_singleton.mpr rfl)))
    have hnot_le : ∀ {x y : R × C}, (¬ (y.1 < x.1 ∧ y.2 ≤ x.2) ∧ ¬ (y.1 ≤ x.1 ∧ y.2 < x.2)) →
        x ≠ y → ¬ (y.1 ≤ x.1 ∧ y.2 ≤ x.2) := fun ⟨h1, h2⟩ hne ⟨hle1, hle2⟩ ↦
      hle1.lt_or_eq.elim (fun h ↦ h1 ⟨h, hle2⟩) fun h ↦
        hle2.lt_or_eq.elim (fun h' ↦ h2 ⟨h.le, h'⟩) fun h' ↦ hne (Prod.ext h.symm h'.symm)
    have hinc : ∀ q ∈ B, ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∧ ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) := fun q hq ↦ by
      have hne : q ≠ p := fun h ↦ hpB (h ▸ hq)
      have hqL : q ∈ L₂' :=
        (mem_append.mp (hp.subset (by simp [hq]))).resolve_right (by simpa using hne)
      exact ⟨hnot_le ((pairwise_cons.mp (pairwise_append.mp h₁).2.1).1 q hq) hne.symm,
        hnot_le ((pairwise_append.mp h₂).2.2 q hqL p mem_cons_self) hne⟩
    have hih := ih (h₁.sublist (Sublist.append_left (sublist_cons_self p B) A))
      (h₂.sublist (sublist_append_left _ _))
      (((perm_middle.symm.trans hp).trans (perm_append_singleton p L₂')).cons_inv)
    refine (hins A B hinc).trans ?_
    rw [ballNumberingSorted_snoc, ballNumberingSorted_snoc, hnwp hih p]; exact hih.append_right _
/-- **Transpose symmetry of Step 2 (`ballNumbering_map_swap_perm`)**: swapping `(r, c) ↦ (c, r)`
permutes the numbered balls solely by swapping coordinates while preserving every label. -/
theorem ballNumbering_map_swap_perm (B : List (R × C)) :
    (ballNumbering (B.map Prod.swap)).Perm ((ballNumbering B).map fun q ↦ (q.1.swap, q.2)) := by
  rw [ballNumbering, ballNumbering,
    map_ballNumberingSorted_of_le_iff Prod.swap fun _ _ ↦ and_comm]
  exact ballNumberingSorted_perm_of_isNWLinearExt (isNWLinearExt_sortBallCoords _)
    (pairwise_map.mpr ((isNWLinearExt_sortBallCoords B).imp
      fun h ↦ ⟨fun x ↦ h.2 ⟨x.2, x.1⟩, fun x ↦ h.1 ⟨x.2, x.1⟩⟩))
    ((sortBallCoords_perm _).trans ((sortBallCoords_perm B).map Prod.swap).symm)
theorem ballMaxLabel_map_swap (B : List (R × C)) :
    ballMaxLabel (B.map Prod.swap) = ballMaxLabel B := foldr_max_perm
  (by simpa [map_map, Function.comp_def] using (ballNumbering_map_swap_perm B).map Prod.snd)
theorem ballString_map_swap (B : List (R × C)) (j : ℕ) :
    ballString (B.map Prod.swap) j = ((ballString B j).map Prod.swap).reverse := by
  refine Perm.eq_of_pairwise (fun _ _ _ _ huv hvu ↦ absurd (huv.1.trans hvu.1) (lt_irrefl _))
    (pairwise_sw_ne_ballString _ j) (pairwise_reverse.mpr
      (pairwise_map.mpr ((pairwise_sw_ne_ballString B j).imp fun h ↦ ⟨h.2, h.1⟩))) ?_
  rw [ballString_def, ballString_def, map_reverse, reverse_reverse]
  have hp := ((ballNumbering_map_swap_perm B).filter fun q ↦ q.2 == j).map Prod.fst
  rw [filter_map, map_map] at hp
  exact (reverse_perm _).trans (by simpa [map_map, Function.comp_def] using hp)
omit [LinearOrder R] [LinearOrder C] in
private theorem pairBallString_map_swap_reverse (s : List (R × C)) :
    pairBallString ((s.map Prod.swap).reverse) = ((pairBallString s).map Prod.swap).reverse := by
  induction s with | nil => rfl | cons a s ih => cases s with | nil => rfl | cons b rest =>
    simp only [map_cons, reverse_cons, pairBallString_cons_cons] at ih ⊢
    have hsnoc : ∀ (u : List (C × R)) (x y : C × R),
        pairBallString (u ++ [x, y]) = pairBallString (u ++ [x]) ++ [(x.1, y.2)] := by
      intro u x y; induction u with | nil => rfl | cons z u ihu => cases u with
        | nil => rfl | cons w _ => exact congrArg ((z.1, w.2) :: ·) ihu
    rw [show (rest.map Prod.swap).reverse ++ [b.swap] ++ [a.swap] =
      (rest.map Prod.swap).reverse ++ [b.swap, a.swap] by simp, hsnoc, ih]; simp [Prod.swap]
theorem ballNextLayer_map_swap (B : List (R × C)) :
    ballNextLayer (B.map Prod.swap) = sortBallCoords ((ballNextLayer B).map Prod.swap) := by
  rw [ballNextLayer_def, ballNextLayer_def, ballMaxLabel_map_swap, sortBallCoords_eq_iff_perm]
  refine Perm.trans ?_ ((sortBallCoords_perm _).map Prod.swap).symm
  rw [map_flatMap]; refine Perm.flatMap_left _ fun j _ ↦ ?_
  rw [ballString_map_swap, pairBallString_map_swap_reverse]; exact reverse_perm _
theorem ballLayerLeftmostCols_map_swap (B : List (R × C)) :
    ballLayerLeftmostCols (B.map Prod.swap) = ballLayerTopmostRows B := by
  rw [ballLayerLeftmostCols_def, ballLayerTopmostRows_def, ballMaxLabel_map_swap]
  refine filterMap_congr fun j _ ↦ ?_; rw [ballString_map_swap, head?_reverse, getLast?_map]
  cases (ballString B j).getLast? <;> simp [Prod.swap]
theorem ballLayerTopmostRows_map_swap (B : List (R × C)) :
    ballLayerTopmostRows (B.map Prod.swap) = ballLayerLeftmostCols B := by
  simpa [map_map, Function.comp_def] using (ballLayerLeftmostCols_map_swap (B.map Prod.swap)).symm
private theorem ballLayerLeftmostCols_sortBallCoords (B : List (R × C)) :
    ballLayerLeftmostCols (sortBallCoords B) = ballLayerLeftmostCols B := by
  simp only [ballLayerLeftmostCols_def, ballMaxLabel_def, ballString_def, ballNumbering,
    sortBallCoords_eq_iff_perm.mpr (sortBallCoords_perm B)]
private theorem ballLayerTopmostRows_sortBallCoords (B : List (R × C)) :
    ballLayerTopmostRows (sortBallCoords B) = ballLayerTopmostRows B := by
  simp only [ballLayerTopmostRows_def, ballMaxLabel_def, ballString_def, ballNumbering,
    sortBallCoords_eq_iff_perm.mpr (sortBallCoords_perm B)]
theorem map_ballLayerLeftmostCols_matrixBallSequence_swap (B : List (R × C)) :
    (matrixBallSequence (B.map Prod.swap)).map ballLayerLeftmostCols =
      (matrixBallSequence B).map ballLayerTopmostRows := by
  obtain ⟨n, hn⟩ : ∃ n, B.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing B with | _ n ih =>
    by_cases hB : B = []
    · subst hB; simp
    · rw [matrixBallSequence_of_ne_nil (by simp [hB]), matrixBallSequence_of_ne_nil hB, map_cons,
        map_cons, ballLayerLeftmostCols_sortBallCoords, ballLayerTopmostRows_sortBallCoords,
        ballLayerLeftmostCols_map_swap, ballNextLayer_map_swap,
        matrixBallSequence_congr_perm (sortBallCoords_perm ((ballNextLayer B).map Prod.swap))]
      exact congrArg _ (ih _ (hn ▸ length_ballNextLayer_lt hB) (ballNextLayer B) rfl)
theorem map_ballLayerTopmostRows_matrixBallSequence_swap (B : List (R × C)) :
    (matrixBallSequence (B.map Prod.swap)).map ballLayerTopmostRows =
      (matrixBallSequence B).map ballLayerLeftmostCols := by
  simpa [map_map, Function.comp_def] using
    (map_ballLayerLeftmostCols_matrixBallSequence_swap (B.map Prod.swap)).symm
end CoordinateSwapSymmetry
section AbstractAppendSingleton
private theorem ballNumbering_snoc_of_br {B₀ : List (R × C)} {r : R} {c : C}
    (hr : ∀ p ∈ B₀, p.1 ≤ r) (hc : ∀ p ∈ B₀, p.1 = r → p.2 ≤ c) :
    ballNumbering (B₀ ++ [(r, c)]) =
      ballNumbering B₀ ++ [((r, c), nwMaxIn (ballNumbering B₀) (r, c) + 1)] := by
  have hs : sortBallCoords (B₀ ++ [(r, c)]) = sortBallCoords B₀ ++ [(r, c)] := by
    refine sortBallCoords_eq_of_perm_of_sortedLE ((sortBallCoords_perm B₀).append_right _) ?_
    rw [map_append, map_singleton, sortedLE_iff_pairwise, pairwise_append]
    refine ⟨sortedLE_iff_pairwise.mp (sortedLE_map_toLex_sortBallCoords B₀),
      pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    obtain rfl := mem_singleton.mp hb; obtain ⟨p, hp, rfl⟩ := mem_map.mp ha
    have hpB := (sortBallCoords_perm B₀).subset hp; exact Prod.Lex.toLex_le_toLex.mpr
      ((hr p hpB).lt_or_eq.elim Or.inl fun h ↦ Or.inr ⟨h, hc p hpB h⟩)
  rw [ballNumbering, hs, ballNumberingSorted_snoc, ← ballNumbering]
private theorem ballString_snoc_of_br {B₀ : List (R × C)} {r : R} {c : C}
    (hr : ∀ p ∈ B₀, p.1 ≤ r) (hc : ∀ p ∈ B₀, p.1 = r → p.2 ≤ c) (i : ℕ) :
    ballString (B₀ ++ [(r, c)]) i = if nwMaxIn (ballNumbering B₀) (r, c) + 1 = i
      then (r, c) :: ballString B₀ i else ballString B₀ i := by
  rw [ballString_def, ballNumbering_snoc_of_br hr hc, filter_append, map_append,
    reverse_append, ← ballString_def]; split_ifs with h <;> simp [h]
private theorem length_filterMap_isSome {α β : Type*} {f : α → Option β} {L : List α}
    (h : ∀ x ∈ L, (f x).isSome = true) : (L.filterMap f).length = L.length := by
  induction L with | nil => simp | cons x _ ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x mem_cons_self)
    simp [hy, ih fun a ha ↦ h a (mem_cons_of_mem _ ha)]
private theorem isSome_head_ballString (B : List (R × C)) :
    ∀ j ∈ List.range' 1 (ballMaxLabel B),
      (((ballString B j).head?).map Prod.snd).isSome = true := fun j hj ↦ by
  obtain ⟨k, _, rfl⟩ := mem_range'.mp hj; simp only [Nat.one_mul] at *
  cases hs : ballString B (1 + k) with
  | nil => exact absurd hs (ballString_ne_nil_of_le_ballMaxLabel (by omega) (by omega))
  | cons _ _ => simp
private theorem length_ballLayerLeftmostCols (B : List (R × C)) :
    (ballLayerLeftmostCols B).length = ballMaxLabel B := by
  rw [ballLayerLeftmostCols_def,
    length_filterMap_isSome (isSome_head_ballString B), length_range']
private theorem getElem_ballLayerLeftmostCols {B : List (R × C)} {k : ℕ}
    (hk : k < ballMaxLabel B) :
    some ((ballLayerLeftmostCols B)[k]'(by rwa [length_ballLayerLeftmostCols])) =
      ((ballString B (k + 1)).head?).map Prod.snd := by
  have haux : ∀ {L : List ℕ} {f : ℕ → Option C} (hf : ∀ x ∈ L, (f x).isSome = true),
      ∀ i (hi : i < L.length),
        some ((L.filterMap f)[i]'(by rwa [length_filterMap_isSome hf])) = f L[i] := by
    intro L f hf i hi; induction L generalizing i with | nil => simp at hi | cons x L ih =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hf x mem_cons_self)
      cases i with | zero => simp [hy] | succ i =>
        simpa [filterMap_cons, hy] using
          ih (fun a ha ↦ hf a (mem_cons_of_mem _ ha)) i (Nat.succ_lt_succ_iff.mp hi)
  have h := haux (isSome_head_ballString B) k (by simpa using hk)
  rw [getElem_range'] at h; simpa [ballLayerLeftmostCols_def, Nat.add_comm] using h
private theorem leftmostCol_le_of_lt_nwMax {B₀ : List (R × C)} {r : R} {c : C} {i : ℕ}
    (hi : i < nwMaxIn (ballNumbering B₀) (r, c)) (hiM : i < ballMaxLabel B₀) :
    (ballLayerLeftmostCols B₀)[i]'(by rwa [length_ballLayerLeftmostCols]) ≤ c := by
  obtain ⟨u, rest, hs⟩ : ∃ u rest, ballString B₀ (i + 1) = u :: rest := by
    cases hs : ballString B₀ (i + 1) with
    | nil => exact absurd hs (ballString_ne_nil_of_le_ballMaxLabel (by omega) (by omega))
    | cons u rest => exact ⟨u, rest, rfl⟩
  rw [show (ballLayerLeftmostCols B₀)[i]'(by rwa [length_ballLayerLeftmostCols]) = u.2 from
    Option.some.inj (by simpa [hs] using getElem_ballLayerLeftmostCols hiM)]
  obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_foldr_max (Nat.zero_lt_of_lt hi)
  obtain ⟨qk, hqk_filt, hqk_snd⟩ := mem_map.mp hm_mem
  obtain ⟨hqk_mem, hqk_nw⟩ := mem_filter.mp hqk_filt; have hck := (of_decide_eq_true hqk_nw).2
  have hqk_val : qk.2 = nwMaxIn (ballNumbering B₀) (r, c) := hqk_snd.trans hm_eq
  obtain ⟨q', hq', hq'i, hq'c⟩ : ∃ q' ∈ ballNumbering B₀, q'.2 = i + 1 ∧ q'.1.2 ≤ c := by
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with hlt | heq
    · obtain ⟨q', hq', hq'i, _, hc'⟩ := exists_pred_label_nw hqk_mem (by omega) (hqk_val ▸ hlt)
      exact ⟨q', hq', hq'i, hc'.trans hck⟩
    · exact ⟨qk, hqk_mem, hqk_val.trans heq.symm, hck⟩
  have hq'_str : q'.1 ∈ ballString B₀ (i + 1) := by
    rw [ballString_def, mem_reverse]
    exact mem_map_of_mem (mem_filter.mpr ⟨hq', beq_iff_eq.mpr hq'i⟩)
  have hp := pairwise_sw_ne_ballString B₀ (i + 1); rw [hs, pairwise_cons] at hp
  rw [hs, mem_cons] at hq'_str; exact hq'_str.elim (· ▸ hq'c) fun h ↦ (hp.1 _ h).2.le.trans hq'c
private theorem ballMaxLabel_snoc_of_br {B₀ : List (R × C)} {r : R} {c : C}
    (hr : ∀ p ∈ B₀, p.1 ≤ r) (hc : ∀ p ∈ B₀, p.1 = r → p.2 ≤ c) :
    ballMaxLabel (B₀ ++ [(r, c)]) =
      max (ballMaxLabel B₀) (nwMaxIn (ballNumbering B₀) (r, c) + 1) := by
  rw [ballMaxLabel_def, ballNumbering_snoc_of_br hr hc, map_append, map_singleton]
  have hf : ∀ (L : List ℕ) (a : ℕ), (L ++ [a]).foldr max 0 = max (L.foldr max 0) a := by
    intro L a; induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.max_assoc]
  rw [hf, ← ballMaxLabel_def]
private theorem mem_ballNumbering_of_mem_ballString {B : List (R × C)} {j : ℕ} {p : R × C}
    (hp : p ∈ ballString B j) : (p, j) ∈ ballNumbering B := by
  rw [ballString_def, mem_reverse] at hp; obtain ⟨⟨_, _⟩, hf, rfl⟩ := mem_map.mp hp
  obtain ⟨hm, hj⟩ := mem_filter.mp hf; exact (beq_iff_eq.mp hj) ▸ hm
omit [LinearOrder R] [LinearOrder C] in
private theorem eq_append_cons_cons_of_mem_pairBallString {s : List (R × C)} {x : R × C}
    (hx : x ∈ pairBallString s) : ∃ pre a b suf, s = pre ++ a :: b :: suf ∧ x = (a.1, b.2) := by
  induction s with | nil => simp at hx | cons a s ih => cases s with
    | nil => simp at hx | cons b rest =>
      rcases mem_cons.mp hx with rfl | hx'
      · exact ⟨[], a, b, rest, rfl, rfl⟩
      · obtain ⟨pre, a', b', suf, hs, rfl⟩ := ih hx'
        exact ⟨a :: pre, a', b', suf, by simp [hs], rfl⟩
private theorem ballString_snoc_of_ne {B₀ : List (R × C)} {r : R} {c : C}
    (hr : ∀ p ∈ B₀, p.1 ≤ r) (hc : ∀ p ∈ B₀, p.1 = r → p.2 ≤ c) {j : ℕ}
    (hj : nwMaxIn (ballNumbering B₀) (r, c) + 1 ≠ j) :
    ballString (B₀ ++ [(r, c)]) j = ballString B₀ j := by
  rw [ballString_snoc_of_br hr hc, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
private theorem matrixBallSequence_snoc_eq_max {B₀ : List (R × C)} {r : R} {c : C}
    (hr : ∀ p ∈ B₀, p.1 ≤ r) (hc : ∀ p ∈ B₀, p.1 = r → p.2 ≤ c)
    (hmax : nwMaxIn (ballNumbering B₀) (r, c) = ballMaxLabel B₀) :
    rowBump c (ballLayerLeftmostCols B₀) = (ballLayerLeftmostCols (B₀ ++ [(r, c)]), none) ∧
      ballLayerTopmostRows (B₀ ++ [(r, c)]) = ballLayerTopmostRows B₀ ++ [r] ∧
      ballNextLayer (B₀ ++ [(r, c)]) = ballNextLayer B₀ := by
  set M := ballMaxLabel B₀; have hMn : ballMaxLabel (B₀ ++ [(r, c)]) = M + 1 := by
    rw [ballMaxLabel_snoc_of_br hr hc, hmax]; omega
  have hlt : ∀ j ∈ List.range' 1 M, ballString (B₀ ++ [(r, c)]) j = ballString B₀ j :=
    fun j hj ↦ ballString_snoc_of_ne hr hc
      (by obtain ⟨_, _, rfl⟩ := mem_range'.mp hj; rw [hmax]; omega)
  have htop : ballString (B₀ ++ [(r, c)]) (M + 1) = [(r, c)] := by
    rw [ballString_snoc_of_br hr hc, hmax, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      show ballString B₀ (M + 1) = [] by
        rw [ballString_def, reverse_eq_nil_iff, map_eq_nil_iff, filter_eq_nil_iff]
        intro q hq hqj; have := le_foldr_max (mem_map_of_mem (f := Prod.snd) hq)
        rw [beq_iff_eq] at hqj; change q.2 ≤ M at this; omega]
  have hrg : List.range' 1 (M + 1) = List.range' 1 M ++ [M + 1] := by
    simpa [Nat.add_comm] using (range'_concat (s := 1) (n := M) (step := 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [rowBump_of_forall_le c _ fun z hz ↦ by
      obtain ⟨k, hk, rfl⟩ := getElem_of_mem hz; have hkM : k < M := by
        rwa [length_ballLayerLeftmostCols] at hk
      exact leftmostCol_le_of_lt_nwMax (hmax ▸ hkM) hkM]
    congr 1; symm; rw [ballLayerLeftmostCols_def, hMn, hrg, filterMap_append, filterMap_cons,
      filterMap_nil, htop]; simp only [head?_cons, Option.map_some]
    exact congrArg (· ++ [c]) (filterMap_congr fun j hj ↦ by rw [hlt j hj])
  · rw [ballLayerTopmostRows_def, hMn, hrg, filterMap_append, filterMap_cons, filterMap_nil, htop]
    simp only [getLast?_singleton, Option.map_some]
    exact congrArg (· ++ [r]) (filterMap_congr fun j hj ↦ by rw [hlt j hj])
  · rw [ballNextLayer_def, ballNextLayer_def, hMn, hrg, flatMap_append, flatMap_singleton, htop,
      pairBallString_singleton, append_nil]
    exact congrArg sortBallCoords (flatMap_congr fun j hj ↦ by rw [hlt j hj])
private theorem matrixBallSequence_snoc_lt_max {B₀ : List (R × C)} {r : R} {c : C}
    (hr : ∀ p ∈ B₀, p.1 ≤ r) (hc : ∀ p ∈ B₀, p.1 = r → p.2 ≤ c)
    (hlt_max : nwMaxIn (ballNumbering B₀) (r, c) < ballMaxLabel B₀) :
    ∃ c' : C,
      rowBump c (ballLayerLeftmostCols B₀) = (ballLayerLeftmostCols (B₀ ++ [(r, c)]), some c') ∧
        ballLayerTopmostRows (B₀ ++ [(r, c)]) = ballLayerTopmostRows B₀ ∧
        (ballNextLayer (B₀ ++ [(r, c)])).Perm (ballNextLayer B₀ ++ [(r, c')]) ∧
        (∀ p ∈ ballNextLayer B₀, p.1 ≤ r) ∧ (∀ p ∈ ballNextLayer B₀, p.1 = r → p.2 ≤ c') := by
  set k := nwMaxIn (ballNumbering B₀) (r, c); set j := k + 1; set M := ballMaxLabel B₀
  have hMn : ballMaxLabel (B₀ ++ [(r, c)]) = M :=
    (ballMaxLabel_snoc_of_br hr hc).trans (max_eq_left hlt_max)
  obtain ⟨u₁, rest, hs_j⟩ : ∃ u₁ rest, ballString B₀ j = u₁ :: rest := by
    cases hs : ballString B₀ j with
    | nil => exact absurd hs (ballString_ne_nil_of_le_ballMaxLabel (by omega) hlt_max)
    | cons u₁ rest => exact ⟨u₁, rest, rfl⟩
  have hu₁_num := mem_ballNumbering_of_mem_ballString (hs_j ▸ mem_cons_self)
  have hu₁_B : u₁ ∈ B₀ := (sortBallCoords_perm B₀).subset
    (by rw [← map_fst_ballNumbering]; exact mem_map_of_mem hu₁_num)
  have hc_lt_u₁ : c < u₁.2 := by
    by_contra hnot; have : j ≤ k := le_foldr_max (mem_map_of_mem (f := Prod.snd)
      (mem_filter.mpr ⟨hu₁_num, decide_eq_true ⟨hr u₁ hu₁_B, not_lt.mp hnot⟩⟩)); omega
  have hu₁_r_lt : u₁.1 < r := (hr u₁ hu₁_B).lt_or_eq.resolve_right
    fun heq ↦ absurd (hc u₁ hu₁_B heq) (not_le_of_gt hc_lt_u₁)
  refine ⟨u₁.2, ?_, ?_, ?_, ?_, ?_⟩
  · have hrb : ∀ (row : List C) {k' : ℕ} (hk' : k' < row.length),
        (∀ i (hi : i < k'), row[i]'(hi.trans hk') ≤ c) → c < row[k'] →
        rowBump c row = (row.set k' c, some row[k']) := by
      intro row; induction row with | nil => simp | cons _ _ ih =>
        intro k' hk' hle hlt; cases k' with
        | zero =>
          simp only [getElem_cons_zero] at hlt ⊢; rw [rowBump_cons_of_lt _ hlt, set_cons_zero]
        | succ k' =>
          simp only [getElem_cons_succ] at hlt ⊢
          rw [rowBump_cons_of_le _ (by simpa using hle 0 (Nat.zero_lt_succ k')), set_cons_succ,
            ih (Nat.succ_lt_succ_iff.mp hk')
              (fun i hi ↦ by simpa using hle (i + 1) (Nat.succ_lt_succ hi)) hlt]
    have hrow_k :
        (ballLayerLeftmostCols B₀)[k]'(by rwa [length_ballLayerLeftmostCols]) = u₁.2 := by
      have hget := getElem_ballLayerLeftmostCols hlt_max; rw [hs_j] at hget
      exact Option.some.inj (by simpa using hget)
    rw [hrb _ (by rwa [length_ballLayerLeftmostCols])
      (fun i hi ↦ leftmostCol_le_of_lt_nwMax hi (hi.trans hlt_max)) (hrow_k ▸ hc_lt_u₁), hrow_k]
    congr 1; refine List.ext_getElem
      (by simp [length_ballLayerLeftmostCols, hMn, M]) fun i hi _ ↦ ?_
    have hiM : i < M := by rwa [length_set, length_ballLayerLeftmostCols] at hi
    have hg₂ := getElem_ballLayerLeftmostCols (hMn ▸ hiM)
    rw [ballString_snoc_of_br hr hc] at hg₂; by_cases hij : i = k
    · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hg₂
      rw [getElem_set_self]; exact (Option.some.inj (by simpa using hg₂)).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hg₂; rw [getElem_set_of_ne (Ne.symm hij)]
      exact Option.some.inj ((getElem_ballLayerLeftmostCols hiM).trans hg₂.symm)
  · rw [ballLayerTopmostRows_def, ballLayerTopmostRows_def, hMn]
    refine filterMap_congr fun i _ ↦ ?_; rw [ballString_snoc_of_br hr hc]; split_ifs with hij
    · subst hij; rw [hs_j, getLast?_cons_cons]
    · rfl
  · refine (sortBallCoords_perm _).trans ?_; rw [hMn]
    have hsplit : List.range' 1 M = List.range' 1 k ++ j :: List.range' (j + 1) (M - j) := by
      have h1 : M = k + ((M - j) + 1) := by omega
      have h2 := (range'_append (s := 1) (m := k) (n := (M - j) + 1) (step := 1)).symm
      rw [Nat.one_mul, Nat.add_comm 1 k] at h2; conv_lhs => rw [h1]; rw [h2, range'_succ]
    refine Perm.trans ?_ ((sortBallCoords_perm _).symm.append_right [(r, u₁.2)])
    rw [hsplit, flatMap_append, flatMap_cons, flatMap_append, flatMap_cons]
    have hL : ∀ S : List ℕ, (∀ i ∈ S, j ≠ i) →
        (S.flatMap fun i ↦ pairBallString (ballString (B₀ ++ [(r, c)]) i)) =
          (S.flatMap fun i ↦ pairBallString (ballString B₀ i)) := fun S hS ↦
      flatMap_congr fun i hi ↦ by rw [ballString_snoc_of_ne hr hc (hS i hi)]
    rw [hL _ (fun i hi ↦ by obtain ⟨m, _, rfl⟩ := mem_range'.mp hi; omega),
      hL _ (fun i hi ↦ by obtain ⟨m, _, rfl⟩ := mem_range'.mp hi; omega),
      ballString_snoc_of_br hr hc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hs_j,
      pairBallString_cons_cons, cons_append, append_assoc]
    exact Perm.append_left _ (perm_append_singleton (r, u₁.2) _).symm
  · intro p hp; obtain ⟨i, _, hp_pair⟩ := mem_flatMap.mp ((sortBallCoords_perm _).subset hp)
    obtain ⟨pre, a, b, suf, hs_i, rfl⟩ := eq_append_cons_cons_of_mem_pairBallString hp_pair
    exact hr a ((sortBallCoords_perm B₀).subset (by
      rw [← map_fst_ballNumbering]
      exact mem_map_of_mem (mem_ballNumbering_of_mem_ballString (by rw [hs_i]; simp))))
  · intro p hp hpr
    obtain ⟨lbl, hi_range, hp_pair⟩ := mem_flatMap.mp ((sortBallCoords_perm _).subset hp)
    have hlbl_pos : 1 ≤ lbl := by obtain ⟨m, _, rfl⟩ := mem_range'.mp hi_range; omega
    obtain ⟨pre, a, b, suf, hs_lbl, rfl⟩ := eq_append_cons_cons_of_mem_pairBallString hp_pair
    have ha_num :=
      mem_ballNumbering_of_mem_ballString (show a ∈ ballString B₀ lbl by rw [hs_lbl]; simp)
    have ha_B : a ∈ B₀ := (sortBallCoords_perm B₀).subset
      (by rw [← map_fst_ballNumbering]; exact mem_map_of_mem ha_num)
    have hlbl_lt_j : lbl < j := Nat.lt_succ_of_le (le_foldr_max (mem_map_of_mem (f := Prod.snd)
      (mem_filter.mpr ⟨ha_num, decide_eq_true ⟨hpr.le, hc a ha_B hpr⟩⟩)))
    obtain ⟨qw, hqw_num, hqw_lbl, hqw_r, hqw_c⟩ := exists_pred_label_nw hu₁_num hlbl_pos hlbl_lt_j
    have hqw_str : qw.1 ∈ ballString B₀ lbl := by
      rw [ballString_def, mem_reverse]
      exact mem_map_of_mem (mem_filter.mpr ⟨hqw_num, beq_iff_eq.mpr hqw_lbl⟩)
    have hqw_r_lt_a : qw.1.1 < a.1 := hqw_r.trans_lt (hpr ▸ hu₁_r_lt)
    have hpw := pairwise_sw_ne_ballString B₀ lbl
    rw [hs_lbl, pairwise_append, pairwise_cons, pairwise_cons] at hpw
    have hqw_in : qw.1 ∈ b :: suf := by
      rw [hs_lbl, mem_append, mem_cons] at hqw_str; rcases hqw_str with hpre | rfl | hbsuf
      · exact absurd (hpw.2.2 qw.1 hpre a mem_cons_self).1 (not_lt_of_gt hqw_r_lt_a)
      · exact absurd hqw_r_lt_a (lt_irrefl _)
      · exact hbsuf
    exact (mem_cons.mp hqw_in).elim (· ▸ hqw_c) fun h ↦ (hpw.2.1.2.1 _ h).2.le.trans hqw_c
/-- **Abstract bottom-rightmost ball insertion**: appending a ball `(r, c)` satisfying
`∀ p ∈ B₀, p.1 ≤ r` and `∀ p ∈ B₀, p.1 = r → p.2 ≤ c` performs classical Schensted `rowInsert c`
on the leftmost-column rows and `appendToRow r` at `rowInsertIndex c` on the topmost-row rows. -/
theorem matrixBallSequence_append_singleton_of_bottom_right {B₀ : List (R × C)} {r : R} {c : C}
    (hr : ∀ p ∈ B₀, p.1 ≤ r) (hc : ∀ p ∈ B₀, p.1 = r → p.2 ≤ c) :
    (matrixBallSequence (B₀ ++ [(r, c)])).map ballLayerLeftmostCols =
        rowInsert c ((matrixBallSequence B₀).map ballLayerLeftmostCols) ∧
      (matrixBallSequence (B₀ ++ [(r, c)])).map ballLayerTopmostRows =
        appendToRow r (rowInsertIndex c ((matrixBallSequence B₀).map ballLayerLeftmostCols))
          ((matrixBallSequence B₀).map ballLayerTopmostRows) := by
  obtain ⟨n, hn⟩ : ∃ n, B₀.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing B₀ c with | _ n ih =>
    by_cases hB₀ : B₀ = []
    · subst hB₀; have hs : sortBallCoords [(r, c)] = [(r, c)] :=
        sortBallCoords_eq_self_of_sortedLE (sortedLE_iff_pairwise.mpr (by simp))
      have hnext : ballNextLayer [(r, c)] = [] := by
        simp [ballNextLayer_def, ballMaxLabel_def, ballString_def, ballNumbering_def, hs]
      rw [nil_append, matrixBallSequence_of_ne_nil (cons_ne_nil _ _), hs, hnext]
      simp [ballLayerLeftmostCols_def, ballLayerTopmostRows_def, ballMaxLabel_def,
        ballString_def, ballNumbering_def, hs]
    · rw [matrixBallSequence_of_ne_nil (append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)),
        matrixBallSequence_of_ne_nil hB₀, map_cons, map_cons, map_cons, map_cons,
        ballLayerLeftmostCols_sortBallCoords, ballLayerLeftmostCols_sortBallCoords,
        ballLayerTopmostRows_sortBallCoords, ballLayerTopmostRows_sortBallCoords]
      have hnw_le : nwMaxIn (ballNumbering B₀) (r, c) ≤ ballMaxLabel B₀ := by
        have hfl : ∀ (L : List ℕ) {k : ℕ}, (∀ x ∈ L, x ≤ k) → L.foldr max 0 ≤ k := fun L {k} h ↦
          by induction L with | nil => simp | cons _ _ ih =>
            exact max_le (h _ mem_cons_self) (ih fun z hz ↦ h z (mem_cons_of_mem _ hz))
        exact hfl _ fun _ hv ↦ let ⟨_, hf, heq⟩ := mem_map.mp hv
          heq ▸ le_foldr_max (mem_map_of_mem (mem_filter.mp hf).1)
      rcases hnw_le.lt_or_eq with hlt | heq
      · obtain ⟨c', hbump, htop, hperm_next, hr_next, hc_next⟩ :=
          matrixBallSequence_snoc_lt_max hr hc hlt
        obtain ⟨ih₁, ih₂⟩ := ih _ (hn ▸ length_ballNextLayer_lt hB₀) hr_next hc_next rfl
        have hb₂ : (rowBump c (ballLayerLeftmostCols B₀)).2 = some c' := by rw [hbump]
        rw [rowInsert_cons_of_eq_some _ hb₂, rowInsertIndex_cons_of_eq_some _ hb₂,
          appendToRow_succ_cons, show (rowBump c (ballLayerLeftmostCols B₀)).1 =
            ballLayerLeftmostCols (B₀ ++ [(r, c)]) by rw [hbump], htop,
          matrixBallSequence_congr_perm hperm_next]; exact ⟨congrArg _ ih₁, congrArg _ ih₂⟩
      · obtain ⟨hbump, htop, hnext⟩ := matrixBallSequence_snoc_eq_max hr hc heq
        have hb₂ : (rowBump c (ballLayerLeftmostCols B₀)).2 = none := by rw [hbump]
        rw [rowInsert_cons_of_eq_none _ hb₂, rowInsertIndex_cons_of_eq_none _ hb₂,
          appendToRow_zero_cons, show (rowBump c (ballLayerLeftmostCols B₀)).1 =
            ballLayerLeftmostCols (B₀ ++ [(r, c)]) by rw [hbump], htop, hnext]; exact ⟨rfl, rfl⟩
end AbstractAppendSingleton
end AbstractMatrixBall
/-! ### Step 1: Signed Ball Grid, Canonical Coordinates, and Super Tableaux -/
section SignedBallGrid
private theorem zmod2_cases' (c : ZMod 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨_ | _ | n, hn⟩; · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)) (Nat.not_lt_zero _)
/-- Sorted duplicate-free list of distinct elements occurring in `L`. -/
def sortedDistinct {α : Type*} [LinearOrder α] (L : List α) : List α :=
  (L.mergeSort fun a b ↦ decide (a ≤ b)).dedup
private theorem sortedDistinct_eq_of_perm {α : Type*} [LinearOrder α] {L₁ L₂ : List α}
    (hp : L₁.Perm L₂) : sortedDistinct L₁ = sortedDistinct L₂ := by
  have hlt : ∀ L : List α, (sortedDistinct L).SortedLT := fun L ↦
    (sortedLE_iff_pairwise.mpr (((pairwise_mergeSort (le := fun a b ↦ decide (a ≤ b))
      (fun _ _ _ h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun a b ↦ by rcases le_total a b with h | h <;> simp [h]) L).imp
      of_decide_eq_true).sublist (dedup_sublist _))).sortedLT_of_nodup (nodup_dedup _)
  refine Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _))
    (sortedLT_iff_pairwise.mp (hlt L₁)) (sortedLT_iff_pairwise.mp (hlt L₂)) ?_
  rw [sortedDistinct, sortedDistinct, perm_ext_iff_of_nodup (nodup_dedup _) (nodup_dedup _)]
  intro x; simp only [mem_dedup, (mergeSort_perm _ _).mem_iff]; exact hp.mem_iff
/-- Canonical sorted list of axis labels from `L` with parity `ε`: each even letter (`ε x = 0`)
appears once and each odd letter (`ε x = 1`) is repeated per its multiplicity in `L`. -/
def signedAxisLabels {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (L : List α) : List α :=
  (sortedDistinct L).flatMap fun x ↦
    List.replicate (if ε x = 0 then 1 else L.countP fun z ↦ decide (z = x)) x
theorem signedAxisLabels_def {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (L : List α) :
    signedAxisLabels ε L = (sortedDistinct L).flatMap fun x ↦
      List.replicate (if ε x = 0 then 1 else L.countP fun z ↦ decide (z = x)) x := (rfl)
@[simp] theorem signedAxisLabels_nil {α : Type*} [LinearOrder α] (ε : α → ZMod 2) :
    signedAxisLabels ε ([] : List α) = [] := by simp [signedAxisLabels_def, sortedDistinct]
theorem signedAxisLabels_eq_of_perm {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    {L₁ L₂ : List α} (hp : L₁.Perm L₂) : signedAxisLabels ε L₁ = signedAxisLabels ε L₂ := by
  rw [signedAxisLabels_def, signedAxisLabels_def, sortedDistinct_eq_of_perm hp]
  exact flatMap_congr fun _ _ ↦ by rw [hp.countP_eq]
/-- Row axis labels of the signed ball array of `w`. -/
def rowLabels {α₁ α₂ : Type*} [LinearOrder α₁] (ε₁ : α₁ → ZMod 2) (w : List (α₁ × α₂)) :
    List α₁ := signedAxisLabels ε₁ (w.map Prod.fst)
/-- Column axis labels of the signed ball array of `w`. -/
def colLabels {α₁ α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    List α₂ := signedAxisLabels ε₂ (w.map Prod.snd)
theorem rowLabels_def {α₁ α₂ : Type*} [LinearOrder α₁] (ε₁ : α₁ → ZMod 2)
    (w : List (α₁ × α₂)) : rowLabels ε₁ w = signedAxisLabels ε₁ (w.map Prod.fst) := (rfl)
theorem colLabels_def {α₁ α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) : colLabels ε₂ w = signedAxisLabels ε₂ (w.map Prod.snd) := (rfl)
@[simp] theorem rowLabels_nil {α₁ α₂ : Type*} [LinearOrder α₁] (ε₁ : α₁ → ZMod 2) :
    rowLabels (α₂ := α₂) ε₁ [] = [] := signedAxisLabels_nil ε₁
@[simp] theorem colLabels_nil {α₁ α₂ : Type*} [LinearOrder α₂] (ε₂ : α₂ → ZMod 2) :
    colLabels (α₁ := α₁) ε₂ [] = [] := signedAxisLabels_nil ε₂
/-- Row coordinate tag `(x, offset) : α₁ ×ₗ ℤ` (`0` for even `x`, ascending `occ` for odd `x`). -/
def ballRowTag {α₁ : Type*} (ε₁ : α₁ → ZMod 2) (x : α₁) (occ : ℕ) : α₁ ×ₗ ℤ :=
  toLex (x, if ε₁ x = 0 then 0 else (occ : ℤ))
/-- Column coordinate tag `(y, offset) : α₂ ×ₗ ℤ` (`0` for even `y`, descending `-occ` for
odd `y`, corresponding to rightmost unused column first). -/
def ballColTag {α₂ : Type*} (ε₂ : α₂ → ZMod 2) (y : α₂) (occ : ℕ) : α₂ ×ₗ ℤ :=
  toLex (y, if ε₂ y = 0 then 0 else -(occ : ℤ))
theorem ballRowTag_def {α₁ : Type*} (ε₁ : α₁ → ZMod 2) (x : α₁) (occ : ℕ) :
    ballRowTag ε₁ x occ = toLex (x, if ε₁ x = 0 then 0 else (occ : ℤ)) := (rfl)
theorem ballColTag_def {α₂ : Type*} (ε₂ : α₂ → ZMod 2) (y : α₂) (occ : ℕ) :
    ballColTag ε₂ y occ = toLex (y, if ε₂ y = 0 then 0 else -(occ : ℤ)) := (rfl)
@[simp] theorem fst_ofLex_ballRowTag {α₁ : Type*} (ε₁ : α₁ → ZMod 2) (x : α₁) (occ : ℕ) :
    (ofLex (ballRowTag ε₁ x occ)).1 = x := (rfl)
@[simp] theorem fst_ofLex_ballColTag {α₂ : Type*} (ε₂ : α₂ → ZMod 2) (y : α₂) (occ : ℕ) :
    (ofLex (ballColTag ε₂ y occ)).1 = y := (rfl)
variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
/-- **Step 1 of the super matrix-ball construction (`ballCoords`)**: assigns to each couple
`(x_t, y_t)` its tagged `(row, col)` position following the four parity placement rules. -/
def ballCoords (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    List ((α₁ ×ₗ ℤ) × (α₂ ×ₗ ℤ)) :=
  (List.range w.length).attach.map fun ⟨t, ht⟩ ↦ let xy := w[t]'(mem_range.mp ht)
    (ballRowTag ε₁ xy.1 ((w.take t).countP fun p ↦ decide (p.1 = xy.1)),
      ballColTag ε₂ xy.2 ((w.take t).countP fun p ↦ decide (p.2 = xy.2)))
theorem ballCoords_def (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    ballCoords ε₁ ε₂ w = (List.range w.length).attach.map fun ⟨t, ht⟩ ↦
      let xy := w[t]'(mem_range.mp ht)
      (ballRowTag ε₁ xy.1 ((w.take t).countP fun p ↦ decide (p.1 = xy.1)),
        ballColTag ε₂ xy.2 ((w.take t).countP fun p ↦ decide (p.2 = xy.2))) := (rfl)
@[simp] theorem ballCoords_nil (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    ballCoords ε₁ ε₂ ([] : List (α₁ × α₂)) = [] := by simp [ballCoords_def]
@[simp] theorem length_ballCoords (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (ballCoords ε₁ ε₂ w).length = w.length := by simp [ballCoords_def]
theorem getElem_ballCoords (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    {t : ℕ} (ht : t < w.length) : (ballCoords ε₁ ε₂ w)[t]'(by simpa using ht) =
      (ballRowTag ε₁ w[t].1 ((w.take t).countP fun p ↦ decide (p.1 = w[t].1)),
        ballColTag ε₂ w[t].2 ((w.take t).countP fun p ↦ decide (p.2 = w[t].2))) := by
  simp [ballCoords_def]
theorem ballCoords_append_singleton (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w₀ : List (α₁ × α₂)) (xy : α₁ × α₂) : ballCoords ε₁ ε₂ (w₀ ++ [xy]) = ballCoords ε₁ ε₂ w₀ ++
      [(ballRowTag ε₁ xy.1 (w₀.countP fun p ↦ decide (p.1 = xy.1)),
        ballColTag ε₂ xy.2 (w₀.countP fun p ↦ decide (p.2 = xy.2)))] := by
  refine List.ext_getElem (by simp) fun t ht₁ _ ↦ ?_
  rw [getElem_ballCoords _ _ _ (by simpa using ht₁)]; by_cases hlt : t < w₀.length
  · rw [getElem_append_left hlt, getElem_append_left (by simpa using hlt),
      getElem_ballCoords _ _ _ hlt, take_append_of_le_length hlt.le]
  · obtain rfl : t = w₀.length := by simp at ht₁; omega
    rw [getElem_append_right (by simp)]; simp
/-- Explicit `0`-indexed `(rowIdx, colIdx) : ℕ × ℕ` grid realization of Step 1 on `rowLabels ε₁ w`
and `colLabels ε₂ w` (topmost unused row for odd `x`, rightmost unused column for odd `y`). -/
def ballGridStep1 (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    List α₁ × List α₂ × List (ℕ × ℕ) := let rLabs := rowLabels ε₁ w; let cLabs := colLabels ε₂ w
  let pts := (List.range w.length).attach.map fun ⟨t, ht⟩ ↦ let xy := w[t]'(mem_range.mp ht)
    (rLabs.findIdx (fun x ↦ decide (x = xy.1)) +
        (if ε₁ xy.1 = 0 then 0 else (w.take t).countP fun p ↦ decide (p.1 = xy.1)),
      cLabs.findIdx (fun y ↦ decide (y = xy.2)) + (if ε₂ xy.2 = 0 then 0 else
        (w.countP fun p ↦ decide (p.2 = xy.2)) - 1 -
          (w.take t).countP fun p ↦ decide (p.2 = xy.2)))
  (rLabs, cLabs, pts)
@[simp] theorem ballGridStep1_nil (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    ballGridStep1 ε₁ ε₂ ([] : List (α₁ × α₂)) = ([], [], []) := by simp [ballGridStep1]
/-- **Step 2 numbered initial signed ball array (`Ba^1(w)`)**. -/
def matrixBallLayer1 (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    List (((α₁ ×ₗ ℤ) × (α₂ ×ₗ ℤ)) × ℕ) := ballNumbering (ballCoords ε₁ ε₂ w)
/-- **Step 3 full layer sequence (`Ba(w)`)** of `w`. -/
def matrixBallLayers (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    List (List ((α₁ ×ₗ ℤ) × (α₂ ×ₗ ℤ))) := matrixBallSequence (ballCoords ε₁ ε₂ w)
/-- **Insertion tableau rows `T(Ba(w))`** read from leftmost columns of each layer `Ba^k(w)`. -/
def matrixBallTRows (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) : List (List α₂) :=
  (matrixBallLayers ε₁ ε₂ w).map fun B ↦ (ballLayerLeftmostCols B).map fun c ↦ (ofLex c).1
/-- **Recording tableau rows `Q(Ba(w))`** read from topmost rows of each layer `Ba^k(w)`. -/
def matrixBallQRows (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) : List (List α₁) :=
  (matrixBallLayers ε₁ ε₂ w).map fun B ↦ (ballLayerTopmostRows B).map fun r ↦ (ofLex r).1
theorem matrixBallTRows_def (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    matrixBallTRows ε₁ ε₂ w = (matrixBallSequence (ballCoords ε₁ ε₂ w)).map fun B ↦
      (ballLayerLeftmostCols B).map fun c ↦ (ofLex c).1 := (rfl)
theorem matrixBallQRows_def (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    matrixBallQRows ε₁ ε₂ w = (matrixBallSequence (ballCoords ε₁ ε₂ w)).map fun B ↦
      (ballLayerTopmostRows B).map fun r ↦ (ofLex r).1 := (rfl)
@[simp] theorem matrixBallTRows_nil (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    matrixBallTRows ε₁ ε₂ ([] : List (α₁ × α₂)) = [] := by simp [matrixBallTRows_def]
@[simp] theorem matrixBallQRows_nil (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    matrixBallQRows ε₁ ε₂ ([] : List (α₁ × α₂)) = [] := by simp [matrixBallQRows_def]
end SignedBallGrid

/-! ### Equivalence with Forward Super-RSK -/
section MatrixBallEquivalence
variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
private theorem countP_take_lt_of_getElem' {α : Type*} [DecidableEq α] (L : List α) {i : ℕ}
    (hi : i < L.length) :
    (L.take i).countP (fun x ↦ decide (x = L[i])) < L.countP (fun x ↦ decide (x = L[i])) := by
  set p₀ := L[i]; conv_rhs => rw [← take_append_drop (i + 1) L]
  rw [take_add_one, getElem?_eq_getElem hi, Option.toList_some, countP_append, countP_append,
    countP_cons, countP_nil, decide_eq_true rfl]; simp; omega
private theorem ballCoords_br_of_valid {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w₀ : List (α₁ × α₂)} {xy : α₁ × α₂} (hw : IsSignedTwoRowed ε₁ ε₂ (w₀ ++ [xy])) :
    let r := ballRowTag ε₁ xy.1 (w₀.countP fun p ↦ decide (p.1 = xy.1))
    let c := ballColTag ε₂ xy.2 (w₀.countP fun p ↦ decide (p.2 = xy.2))
    (∀ p ∈ ballCoords ε₁ ε₂ w₀, p.1 ≤ r) ∧ (∀ p ∈ ballCoords ε₁ ε₂ w₀, p.1 = r → p.2 ≤ c) := by
  dsimp only; have hrel : ∀ p ∈ w₀, signedProdRowRel ε₁ ε₂ p xy := fun p hp ↦
    (pairwise_append.mp ((isSignedTwoRowed_def _ _ _).mp hw)).2.2 p hp xy mem_cons_self
  refine ⟨fun pt hpt ↦ ?_, fun pt hpt hreq ↦ ?_⟩ <;>
    (obtain ⟨t, ht, rfl⟩ := getElem_of_mem hpt; have htw : t < w₀.length := by simpa using ht)
  · rw [getElem_ballCoords _ _ _ htw, ballRowTag_def, ballRowTag_def, Prod.Lex.toLex_le_toLex]
    rcases (hrel w₀[t] (getElem_mem htw)).fst_le.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩; rw [heq]
      split_ifs; exacts [le_rfl, Int.ofNat_le.mpr (take_sublist t w₀).countP_le]
  · rw [getElem_ballCoords _ _ _ htw] at hreq ⊢; dsimp only at hreq ⊢
    obtain ⟨hx_eq, hoff_eq⟩ := Prod.mk.inj (congrArg ofLex hreq)
    have heven₁ : ε₁ w₀[t].1 = 0 := by
      by_contra hodd; rw [hx_eq] at hodd; simp only [hx_eq, hodd, ite_false] at hoff_eq
      have hcnt := countP_take_lt_of_getElem' (w₀.map Prod.fst) (by simpa using htw)
      simp only [← map_take, countP_map, getElem_map, Function.comp_def, hx_eq] at hcnt; omega
    have hsnd :=
      superRowRel_snd_of_signedProdRowRel_of_eq_zero (hrel w₀[t] (getElem_mem htw)) hx_eq heven₁
    rw [ballColTag_def, ballColTag_def, Prod.Lex.toLex_le_toLex]
    exact hsnd.elim Or.inl fun ⟨hy, h2⟩ ↦ Or.inr ⟨hy, by simp [hy, hy ▸ h2]⟩
private def ColTagTableauInv (ε₂ : α₂ → ZMod 2) (P : List (List (α₂ ×ₗ ℤ))) : Prop :=
  P.IsTableauRows ∧ (∀ c ∈ P.flatten, ε₂ (ofLex c).1 = 0 → (ofLex c).2 = 0) ∧
    (∀ row ∈ P, ∀ a b, (ha : a < row.length) → (hb : b < row.length) → a < b →
      (ofLex row[a]).1 = (ofLex row[b]).1 → ε₂ (ofLex row[a]).1 = 0) ∧
    P.Pairwise fun r₁ r₂ ↦ ∀ c₁ ∈ r₁, ∀ c₂ ∈ r₂,
      (ofLex c₁).1 = (ofLex c₂).1 → ε₂ (ofLex c₁).1 = 1 → (ofLex c₁).2 < (ofLex c₂).2
private theorem colTagTableauInv_rowInsert (ε₂ : α₂ → ZMod 2) {P : List (List (α₂ ×ₗ ℤ))}
    (hinv : ColTagTableauInv ε₂ P) {cx : α₂ ×ₗ ℤ} (hcx : ε₂ (ofLex cx).1 = 0 → (ofLex cx).2 = 0)
    (hfresh : ∀ c ∈ P.flatten, (ofLex c).1 = (ofLex cx).1 → ε₂ (ofLex cx).1 = 1 →
      (ofLex cx).2 < (ofLex c).2) :
    ColTagTableauInv ε₂ (rowInsert cx P) ∧ (rowInsert cx P).map (List.map fun c ↦ (ofLex c).1) =
        superRowInsert ε₂ (ofLex cx).1 (P.map (List.map fun c ↦ (ofLex c).1)) ∧
      rowInsertIndex cx P =
        superRowInsertIndex ε₂ (ofLex cx).1 (P.map (List.map fun c ↦ (ofLex c).1)) := by
  have hlt_iff : ∀ {x y : α₂ ×ₗ ℤ}, (∀ z ∈ [x, y], ε₂ (ofLex z).1 = 0 → (ofLex z).2 = 0) →
      ((ofLex y).1 = (ofLex x).1 → ε₂ (ofLex x).1 = 1 → (ofLex x).2 < (ofLex y).2) →
      (x < y ↔ superColRel ε₂ (ofLex x).1 (ofLex y).1) := fun {x y} hev hodd ↦ by
    rcases lt_trichotomy (ofLex x).1 (ofLex y).1 with hlt | heq | hgt
    · exact ⟨fun _ ↦ superColRel_of_lt hlt, fun _ ↦ Prod.Lex.lt_iff.mpr (Or.inl hlt)⟩
    · rcases zmod2_cases' (ε₂ (ofLex x).1) with h0 | h1
      · obtain rfl : x = y := ofLex.injective (Prod.ext heq
          ((hev x mem_cons_self h0).trans (hev y (by simp) (heq ▸ h0)).symm))
        simp only [lt_self_iff_false, superColRel_refl_iff, h0, false_iff]; decide
      · exact ⟨fun _ ↦ by rw [← heq, superColRel_refl_iff]; exact h1,
          fun _ ↦ Prod.Lex.lt_iff.mpr (Or.inr ⟨heq, hodd heq.symm h1⟩)⟩
    · refine ⟨fun hlt ↦ ?_, fun hcol ↦ absurd hcol.le (not_le.mpr hgt)⟩
      rcases Prod.Lex.lt_iff.mp hlt with hbad | ⟨hbad, _⟩
      exacts [absurd hbad (lt_asymm hgt), absurd hbad hgt.ne']
  have hrb_fst : ∀ {x : α₂ ×ₗ ℤ} {row : List (α₂ ×ₗ ℤ)},
      (ε₂ (ofLex x).1 = 0 → (ofLex x).2 = 0) → (∀ c ∈ row, ε₂ (ofLex c).1 = 0 → (ofLex c).2 = 0) →
      (∀ c ∈ row, (ofLex c).1 = (ofLex x).1 → ε₂ (ofLex x).1 = 1 → (ofLex x).2 < (ofLex c).2) →
      (rowBump x row).1.map (fun c ↦ (ofLex c).1) =
          (superRowBump ε₂ (ofLex x).1 (row.map fun c ↦ (ofLex c).1)).1 ∧
        (rowBump x row).2.map (fun c ↦ (ofLex c).1) =
          (superRowBump ε₂ (ofLex x).1 (row.map fun c ↦ (ofLex c).1)).2 := by
    intro x row hx hr hf; induction row with | nil => simp | cons cy row ihr =>
      have hcmp := hlt_iff (fun z hz ↦ (mem_cons.mp hz).elim (· ▸ hx)
        fun hz' ↦ (mem_singleton.mp hz') ▸ hr cy mem_cons_self) (hf cy mem_cons_self)
      by_cases hlt : x < cy
      · simp [rowBump_cons_of_lt row hlt, superRowBump_cons_of_colRel _ (hcmp.mp hlt)]
      · obtain ⟨ih₁, ih₂⟩ := ihr (fun c hc ↦ hr c (mem_cons_of_mem _ hc))
          (fun c hc ↦ hf c (mem_cons_of_mem _ hc))
        simp [rowBump_cons_of_le row (not_lt.mp hlt), superRowBump_cons_of_rowRel _
          ((not_superColRel_iff ε₂ _ _).mp (hcmp.not.mp hlt)), ih₁, ih₂]
  induction P generalizing cx with
  | nil =>
    refine ⟨⟨hinv.1.rowInsert cx, fun c hc ↦ (by simpa using hc : c = cx) ▸ hcx,
      fun r hr a b ha hb hab ↦ ?_, by simp⟩, by simp, by simp⟩
    obtain rfl : r = [cx] := by simpa using hr
    simp at ha hb; omega
  | cons row rows ih =>
    obtain ⟨hP, hevenP, hrowOddP, hcrossP⟩ := hinv
    obtain ⟨_, hs_row, _, hrows_tab⟩ := isTableauRows_cons.mp hP
    obtain ⟨hcross_top, hcross_rows⟩ := pairwise_cons.mp hcrossP; have hP_ins := hP.rowInsert cx
    have heven_ins : ∀ c ∈ (rowInsert cx (row :: rows)).flatten,
        ε₂ (ofLex c).1 = 0 → (ofLex c).2 = 0 := fun c hc ↦
      (mem_cons.mp ((flatten_rowInsert_perm cx (row :: rows)).subset hc)).elim
        (· ▸ hcx) (hevenP c)
    obtain ⟨hb₁, hb₂⟩ := hrb_fst hcx
      (fun c hc ↦ hevenP c (mem_flatten.mpr ⟨_, mem_cons_self, hc⟩))
      (fun c hc ↦ hfresh c (mem_flatten.mpr ⟨_, mem_cons_self, hc⟩))
    have hrow_sup : (row.map fun c ↦ (ofLex c).1).IsSuperRow ε₂ := by
      rw [isSuperRow_def, pairwise_map, pairwise_iff_getElem]
      have hs_get := pairwise_iff_getElem.mp (sortedLE_iff_pairwise.mp hs_row)
      intro a b ha hb hab
      rcases (Prod.Lex.monotone_fst_ofLex (hs_get a b ha hb hab)).lt_or_eq with hlt | heq
      · exact superRowRel_of_lt hlt
      · dsimp only at heq; rw [← heq, superRowRel_refl_iff]
        exact hrowOddP row mem_cons_self a b ha hb hab heq
    have hrow1_odd : ∀ a b, (ha : a < (rowBump cx row).1.length) →
        (hb : b < (rowBump cx row).1.length) → a < b →
        (ofLex (rowBump cx row).1[a]).1 = (ofLex (rowBump cx row).1[b]).1 →
        ε₂ (ofLex (rowBump cx row).1[a]).1 = 0 := fun a b ha hb hab heq ↦ by
      have hsup1 : ((rowBump cx row).1.map fun c ↦ (ofLex c).1).IsSuperRow ε₂ :=
        hb₁ ▸ isSuperRow_superRowBump ε₂ (ofLex cx).1 hrow_sup
      have hrel := pairwise_iff_getElem.mp
        (pairwise_map.mp ((isSuperRow_def ε₂ _).mp hsup1)) a b ha hb hab
      rwa [← heq, superRowRel_refl_iff] at hrel
    cases hb : (rowBump cx row).2 with
    | none =>
      have hbs : (superRowBump ε₂ (ofLex cx).1 (row.map fun c ↦ (ofLex c).1)).2 = none := by
        simpa [hb] using hb₂.symm
      rw [rowInsert_cons_of_eq_none rows hb] at hP_ins heven_ins ⊢
      rw [rowInsertIndex_cons_of_eq_none rows hb]; simp only [map_cons]
      rw [superRowInsert_cons_of_eq_none _ _ hbs, superRowInsertIndex_cons_of_eq_none _ _ hbs]
      refine ⟨⟨hP_ins, heven_ins, fun r' hr' ↦ (mem_cons.mp hr').elim (· ▸ hrow1_odd)
        (fun h ↦ hrowOddP r' (mem_cons_of_mem _ h)),
        pairwise_cons.mpr ⟨fun r₂ hr₂ c₁ hc₁ c₂ hc₂ ↦ ?_, hcross_rows⟩⟩, by simp [hb₁], rfl⟩
      rcases mem_cons.mp ((rowBump_perm cx row).subset (mem_append_left _ hc₁)) with rfl | hr1
      · exact fun heq ↦ hfresh c₂ (mem_flatten.mpr ⟨r₂, mem_cons_of_mem _ hr₂, hc₂⟩) heq.symm
      · exact hcross_top r₂ hr₂ c₁ hr1 c₂ hc₂
    | some cy =>
      have hbs : (superRowBump ε₂ (ofLex cx).1 (row.map fun c ↦ (ofLex c).1)).2 =
          some (ofLex cy).1 := by simpa [hb] using hb₂.symm
      have hcy_mem := mem_of_rowBump_snd_eq_some hb
      have hcross_flat : ∀ c₁ ∈ row, ∀ c₂ ∈ rows.flatten, (ofLex c₁).1 = (ofLex c₂).1 →
          ε₂ (ofLex c₁).1 = 1 → (ofLex c₁).2 < (ofLex c₂).2 := fun c₁ hc₁ c₂ hc₂ ↦
        let ⟨r', hr', hc₂'⟩ := mem_flatten.mp hc₂; hcross_top r' hr' c₁ hc₁ c₂ hc₂'
      obtain ⟨⟨_, _, ih_odd, ih_cross⟩, ih_ins, ih_idx⟩ := ih ⟨hrows_tab,
        fun c hc ↦ hevenP c (by simp [hc]), fun r' hr' ↦ hrowOddP r' (mem_cons_of_mem _ hr'),
        hcross_rows⟩ (hevenP cy (by simp [hcy_mem]))
        (fun c hc heq h1 ↦ hcross_flat cy hcy_mem c hc heq.symm h1)
      rw [rowInsert_cons_of_eq_some rows hb] at hP_ins heven_ins ⊢
      rw [rowInsertIndex_cons_of_eq_some rows hb]; simp only [map_cons]
      rw [superRowInsert_cons_of_eq_some _ _ hbs, superRowInsertIndex_cons_of_eq_some _ _ hbs]
      refine ⟨⟨hP_ins, heven_ins, fun r' hr' ↦ (mem_cons.mp hr').elim (· ▸ hrow1_odd) (ih_odd r'),
        pairwise_cons.mpr ⟨fun r₂ hr₂ c₁ hc₁ c₂ hc₂ heq h1 ↦ ?_, ih_cross⟩⟩,
        by simp [hb₁, ih_ins], by simp [ih_idx]⟩
      have hc₁' := mem_cons.mp ((rowBump_perm cx row).subset (mem_append_left _ hc₁))
      have hc₂' :=
        mem_cons.mp ((flatten_rowInsert_perm cy rows).subset (mem_flatten.mpr ⟨r₂, hr₂, hc₂⟩))
      rcases hc₁' with rfl | hrow1
      · exact hfresh c₂ (hc₂'.elim (· ▸ mem_flatten.mpr ⟨row, mem_cons_self, hcy_mem⟩)
          fun h ↦ by simp [h]) heq.symm h1
      · rcases hc₂' with rfl | hrows2
        · obtain ⟨before, after, hroweq, hreseq, _, _⟩ :=
            (rowBump_eq_some_iff cx c₂ row (rowBump cx row).1).mp (Prod.ext rfl hb)
          have hba : c₁ ∈ before ∨ c₁ ∈ after := (mem_append.mp (hreseq ▸ hc₁)).imp_right fun h ↦
            (mem_cons.mp h).resolve_left fun e ↦ by
              subst e; exact absurd (hfresh c₁ (by simp [hrow1]) rfl h1) (lt_irrefl _)
          have hsp := hrow_sup
          rw [isSuperRow_def, hroweq, map_append, map_cons, pairwise_append, pairwise_cons] at hsp
          rcases hba with hbef | haft
          · have hrel := hsp.2.2 _ (mem_map_of_mem hbef) _ mem_cons_self
            rw [heq, superRowRel_refl_iff] at hrel; exact absurd (heq ▸ h1) (by rw [hrel]; decide)
          · have hrel := hsp.2.1.1 _ (mem_map_of_mem haft)
            rw [← heq, superRowRel_refl_iff] at hrel; exact absurd h1 (by rw [hrel]; decide)
        · exact hcross_flat c₁ hrow1 c₂ hrows2 heq h1
private theorem map_ofLex_fst_appendToRow {α : Type*} (r₀ : α ×ₗ ℤ) (idx : ℕ)
    (rows : List (List (α ×ₗ ℤ))) :
    (appendToRow r₀ idx rows).map (List.map fun r' ↦ (ofLex r').1) =
      appendToRow (ofLex r₀).1 idx (rows.map (List.map fun r' ↦ (ofLex r').1)) := by
  induction rows generalizing idx with | nil => simp | cons _ _ ihr => cases idx <;> simp [ihr]
private theorem matrixBall_colTag_invariant {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    let P := (matrixBallLayers ε₁ ε₂ w).map ballLayerLeftmostCols
    ColTagTableauInv ε₂ P ∧ P.flatten.Perm ((ballCoords ε₁ ε₂ w).map Prod.snd) ∧
      matrixBallTRows ε₁ ε₂ w = (superRSKRows ε₂ w).1 ∧
      matrixBallQRows ε₁ ε₂ w = (superRSKRows ε₂ w).2 := by induction w using reverseRecOn with
  | nil => refine ⟨⟨by simp [matrixBallLayers], by simp [matrixBallLayers],
      by simp [matrixBallLayers], by simp [matrixBallLayers]⟩,
      by simp [matrixBallLayers], by simp, by simp⟩
  | append_singleton w₀ xy ih =>
    obtain ⟨hinv₀, hperm₀, hT₀, hQ₀⟩ := ih (hw.sublist (sublist_append_left _ _))
    obtain ⟨hr, hc⟩ := ballCoords_br_of_valid hw
    set r := ballRowTag ε₁ xy.1 (w₀.countP fun p ↦ decide (p.1 = xy.1))
    set c := ballColTag ε₂ xy.2 (w₀.countP fun p ↦ decide (p.2 = xy.2))
    obtain ⟨hseqL, hseqT⟩ := matrixBallSequence_append_singleton_of_bottom_right hr hc
    have hb_app := ballCoords_append_singleton ε₁ ε₂ w₀ xy
    set P₀ := (matrixBallLayers ε₁ ε₂ w₀).map ballLayerLeftmostCols
    have hP_eq : (matrixBallLayers ε₁ ε₂ (w₀ ++ [xy])).map ballLayerLeftmostCols =
        rowInsert c P₀ := by rw [matrixBallLayers, hb_app]; exact hseqL
    have hc_even : ε₂ (ofLex c).1 = 0 → (ofLex c).2 = 0 := fun h0 ↦ by
      simp only [c, ballColTag_def, ofLex_toLex] at h0 ⊢
      exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h
    have hfresh : ∀ c' ∈ P₀.flatten, (ofLex c').1 = (ofLex c).1 → ε₂ (ofLex c).1 = 1 →
        (ofLex c).2 < (ofLex c').2 := fun c' hc' heq h1 ↦ by
      obtain ⟨pt, hpt, rfl⟩ := mem_map.mp (hperm₀.subset hc')
      obtain ⟨t, ht, rfl⟩ := getElem_of_mem hpt; have htw : t < w₀.length := by simpa using ht
      rw [getElem_ballCoords _ _ _ htw] at heq ⊢; simp only [c, fst_ofLex_ballColTag] at heq h1
      have hne0 : ε₂ xy.2 ≠ 0 := by rw [h1]; decide
      simp only [c, ballColTag_def, ofLex_toLex, heq, ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
      have hcnt := countP_take_lt_of_getElem' (w₀.map Prod.snd) (by simpa using htw)
      simp only [← map_take, countP_map, getElem_map, Function.comp_def, heq] at hcnt; omega
    obtain ⟨hinv_new, hins_fst, hidx_eq⟩ := colTagTableauInv_rowInsert ε₂ hinv₀ hc_even hfresh
    have hmapT : ∀ L : List (List ((α₁ ×ₗ ℤ) × (α₂ ×ₗ ℤ))),
        (L.map fun B ↦ (ballLayerLeftmostCols B).map fun c' ↦ (ofLex c').1) =
          (L.map ballLayerLeftmostCols).map (List.map fun c' ↦ (ofLex c').1) := fun _ ↦ by
      rw [map_map]; rfl
    have hmapQ : ∀ L : List (List ((α₁ ×ₗ ℤ) × (α₂ ×ₗ ℤ))),
        (L.map fun B ↦ (ballLayerTopmostRows B).map fun r' ↦ (ofLex r').1) =
          (L.map ballLayerTopmostRows).map (List.map fun r' ↦ (ofLex r').1) := fun _ ↦ by
      rw [map_map]; rfl
    rw [hP_eq]; refine ⟨hinv_new, ?_, ?_, ?_⟩
    · rw [hb_app, map_append, map_singleton]; exact (flatten_rowInsert_perm c P₀).trans
        ((hperm₀.cons c).trans (perm_append_singleton _ _).symm)
    · rw [matrixBallTRows_def, ← matrixBallLayers, hmapT, hP_eq, hins_fst,
        show P₀.map (List.map fun c' ↦ (ofLex c').1) = matrixBallTRows ε₁ ε₂ w₀ from
          (hmapT _).symm, hT₀, superRSKRows_append_singleton]; simp [c]
    · rw [matrixBallQRows_def, hb_app, hmapQ, hseqT, map_ofLex_fst_appendToRow, ← hmapQ,
        ← matrixBallQRows_def, hQ₀, ← matrixBallLayers, hidx_eq]
      change appendToRow xy.1 (superRowInsertIndex ε₂ xy.2
        (P₀.map (List.map fun c' ↦ (ofLex c').1))) (superRSKRows ε₂ w₀).2 =
        (superRSKRows ε₂ (w₀ ++ [xy])).2
      rw [show P₀.map (List.map fun c' ↦ (ofLex c').1) = matrixBallTRows ε₁ ε₂ w₀ from
        (hmapT _).symm, hT₀, superRSKRows_append_singleton]
/-- **Property of the super matrix-ball construction (`matrixBall_append_singleton`)**: appending
a valid final couple `(x, y)` to `w₀` row-inserts `y` into `matrixBallTRows ε₁ ε₂ w₀` and appends
`x` to the newly created cell of `matrixBallQRows ε₁ ε₂ w₀`. -/
theorem matrixBall_append_singleton {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w₀ : List (α₁ × α₂)} {x : α₁} {y : α₂} (hw : IsSignedTwoRowed ε₁ ε₂ (w₀ ++ [(x, y)])) :
    matrixBallTRows ε₁ ε₂ (w₀ ++ [(x, y)]) = superRowInsert ε₂ y (matrixBallTRows ε₁ ε₂ w₀) ∧
      matrixBallQRows ε₁ ε₂ (w₀ ++ [(x, y)]) =
        appendToRow x (superRowInsertIndex ε₂ y (matrixBallTRows ε₁ ε₂ w₀))
          (matrixBallQRows ε₁ ε₂ w₀) := by
  obtain ⟨-, -, hT, hQ⟩ := matrixBall_colTag_invariant hw
  obtain ⟨-, -, hT₀, hQ₀⟩ := matrixBall_colTag_invariant (hw.sublist (sublist_append_left _ _))
  rw [hT, hQ, hT₀, hQ₀, superRSKRows_append_singleton]; exact ⟨rfl, rfl⟩
/-- **Equivalence of the super matrix-ball construction and forward super-RSK
(`matrixBallConstruction_eq`)**: `(T(Ba(w)), Q(Ba(w))) = (T(w), Q(w))` for every signed two-rowed
array `w`. -/
theorem matrixBallConstruction_eq {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (matrixBallTRows ε₁ ε₂ w, matrixBallQRows ε₁ ε₂ w) = superRSKRows ε₂ w := by
  obtain ⟨-, -, hT, hQ⟩ := matrixBall_colTag_invariant hw; exact Prod.ext hT hQ
theorem isSuperTableauRows_matrixBallTRows {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (matrixBallTRows ε₁ ε₂ w).IsSuperTableauRows ε₂ :=
  (Prod.mk.inj (matrixBallConstruction_eq hw)).1 ▸ isSuperTableauRows_superRSKRows_fst ε₂ w
theorem isSuperTableauRows_matrixBallQRows {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    (matrixBallQRows ε₁ ε₂ w).IsSuperTableauRows ε₁ :=
  (Prod.mk.inj (matrixBallConstruction_eq hw)).2 ▸ rskAlgo_correctness hw
/-- Diagram-level insertion super tableau `T(Ba(w))`. -/
def matrixBallT (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) : SuperTableau ε₂ (superRSKShape ε₂ w) :=
  SuperTableau.ofRows (isSuperTableauRows_matrixBallTRows hw)
    (by rw [(Prod.mk.inj (matrixBallConstruction_eq hw)).1, rowLens_superRSKShape])
/-- Diagram-level recording super tableau `Q(Ba(w))`. -/
def matrixBallQ (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) : SuperTableau ε₁ (superRSKShape ε₂ w) :=
  SuperTableau.ofRows (isSuperTableauRows_matrixBallQRows hw) (by
    rw [(Prod.mk.inj (matrixBallConstruction_eq hw)).2, rowLens_superRSKShape]
    refine List.ext_getElem (by simp [length_superRSKRows_snd]) fun i hi₁ hi₂ ↦ ?_
    simp only [length_map] at hi₁ hi₂
    rw [getElem_map, getElem_map, ← getD_eq_getElem (superRSKRows ε₂ w).2 [] hi₁,
      ← getD_eq_getElem (superRSKRows ε₂ w).1 [] hi₂, length_getD_superRSKRows_eq])
theorem toRows_matrixBallT (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) : (matrixBallT ε₁ ε₂ w hw).toRows = matrixBallTRows ε₁ ε₂ w :=
  SuperTableau.toRows_ofRows _ _
theorem toRows_matrixBallQ (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂))
    (hw : IsSignedTwoRowed ε₁ ε₂ w) : (matrixBallQ ε₁ ε₂ w hw).toRows = matrixBallQRows ε₁ ε₂ w :=
  SuperTableau.toRows_ofRows _ _
@[simp] theorem matrixBallT_eq_superRSK_T (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    matrixBallT ε₁ ε₂ w hw = superRSK_T ε₂ w := SuperTableau.toRows_injective
  (by rw [toRows_matrixBallT, toRows_superRSK_T, (Prod.mk.inj (matrixBallConstruction_eq hw)).1])
@[simp] theorem matrixBallQ_eq_superRSK_Q (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    matrixBallQ ε₁ ε₂ w hw = superRSK_Q ε₁ ε₂ w hw := SuperTableau.toRows_injective
  (by rw [toRows_matrixBallQ, toRows_superRSK_Q, (Prod.mk.inj (matrixBallConstruction_eq hw)).2])
end MatrixBallEquivalence
/-! ### Transpose Symmetry of Step 1 and the Symmetry Theorem for Super-RSK -/
section SymmetryRSK
variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
/-- Order-preserving shift of odd column tags `(y, -occ) ↦ (y, tot y - 1 - occ)` that keeps
even tags `(y, 0)` fixed and preserves every underlying letter `y`. -/
def shiftTagOrderEmbedding {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (tot : α → ℕ) :
    (α ×ₗ ℤ) ↪o (α ×ₗ ℤ) where
  toFun t := toLex ((ofLex t).1,
    if ε (ofLex t).1 = 0 then (ofLex t).2 else (tot (ofLex t).1 : ℤ) - 1 + (ofLex t).2)
  inj' a b h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg ofLex h); refine ofLex.injective (Prod.ext h1 ?_)
    rw [h1] at h2; split_ifs at h2 <;> [exact h2; omega]
  map_rel_iff' {a b} := by
    obtain ⟨a₁, a₂, ha⟩ : ∃ x y, a = toLex (x, y) := ⟨_, _, (toLex_ofLex a).symm⟩
    obtain ⟨b₁, b₂, hb⟩ : ∃ x y, b = toLex (x, y) := ⟨_, _, (toLex_ofLex b).symm⟩
    subst ha hb; change toLex (a₁, _) ≤ toLex (b₁, _) ↔ toLex (a₁, a₂) ≤ toLex (b₁, b₂)
    rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]; simp only [ofLex_toLex]
    constructor <;> rintro (h | ⟨h1, h2⟩) <;>
      [exact Or.inl h; subst h1; exact Or.inl h; subst h1] <;> refine Or.inr ⟨rfl, ?_⟩ <;>
      by_cases hε : ε a₁ = 0 <;> simp only [hε, ↓reduceIte] at h2 ⊢ <;> omega
@[simp] theorem shiftTagOrderEmbedding_apply {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    (tot : α → ℕ) (t : α ×ₗ ℤ) : shiftTagOrderEmbedding ε tot t = toLex ((ofLex t).1,
      if ε (ofLex t).1 = 0 then (ofLex t).2 else (tot (ofLex t).1 : ℤ) - 1 + (ofLex t).2) := (rfl)
theorem fst_ofLex_shiftTagOrderEmbedding {α : Type*} [LinearOrder α] (ε : α → ZMod 2)
    (tot : α → ℕ) (t : α ×ₗ ℤ) : (ofLex (shiftTagOrderEmbedding ε tot t)).1 = (ofLex t).1 := (rfl)
theorem rowLabels_signedTwoRowInv (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    rowLabels ε₂ (signedTwoRowInv ε₂ w) = colLabels ε₂ w := signedAxisLabels_eq_of_perm ε₂
  (by simpa [map_map, Function.comp_def] using (signedTwoRowInv_perm ε₂ w).map Prod.fst)
theorem colLabels_signedTwoRowInv (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    colLabels ε₁ (signedTwoRowInv ε₂ w) = rowLabels ε₁ w := signedAxisLabels_eq_of_perm ε₁
  (by simpa [map_map, Function.comp_def] using (signedTwoRowInv_perm ε₂ w).map Prod.snd)
private theorem countP_split_disj {α : Type*} (L : List α) (P Q R : α → Bool)
    (h : ∀ x ∈ L, (P x = true ↔ Q x = true ∨ R x = true) ∧ ¬ (Q x = true ∧ R x = true)) :
    L.countP P = L.countP Q + L.countP R := by induction L with | nil => simp | cons x _ ih =>
  rw [countP_cons, countP_cons, countP_cons, ih fun y hy ↦ h y (mem_cons_of_mem _ hy)]
  have := h x mem_cons_self
  cases hP : P x <;> cases hQ : Q x <;> cases hR : R x <;> simp_all <;> omega
private theorem countP_take_split_of_forall {α : Type*} [DecidableEq α] (w : List α) {t : ℕ}
    (ht : t < w.length) (P R : α → Bool)
    (hdrop : ∀ d (hd : t + d < w.length), R (w[t + d]'hd) = false)
    (htake : ∀ i (hi : i < t),
      (P w[i] = true ↔ R w[i] = true ∨ w[i] = w[t]) ∧ ¬ (R w[i] = true ∧ w[i] = w[t])) :
    (w.take t).countP P = w.countP R + (w.take t).countP (fun p ↦ decide (p = w[t])) := by
  have h1 : w.countP R = (w.take t).countP R := by
    conv_lhs => rw [← take_append_drop t w, countP_append]
    have h0 : (w.drop t).countP R = 0 := countP_eq_zero.mpr fun x hx ↦ by
      obtain ⟨d, hd, rfl⟩ := getElem_of_mem hx
      rw [getElem_drop, hdrop d (by simp at hd; omega)]; decide
    omega
  rw [h1]; refine countP_split_disj (w.take t) P R _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx; rw [getElem_take]
  simpa only [decide_eq_true_eq] using htake i (by simpa [ht.le] using hi)
private theorem indexed_perm_flatMap_dedup {γ δ : Type*} [DecidableEq γ] (M : List γ)
    (F : γ → ℕ → δ) : ((List.range M.length).attach.map fun ⟨t, ht⟩ ↦
      let xt := M[t]'(mem_range.mp ht); F xt ((M.take t).countP fun p ↦ decide (p = xt))).Perm
      (M.dedup.flatMap fun a ↦ (List.range (M.countP fun p ↦ decide (p = a))).map (F a)) := by
  suffices hpair : ((List.range M.length).attach.map fun ⟨t, ht⟩ ↦
      let xt := M[t]'(mem_range.mp ht); (xt, (M.take t).countP fun p ↦ decide (p = xt))).Perm
      (M.dedup.flatMap fun a ↦ (List.range (M.countP fun p ↦ decide (p = a))).map (a, ·)) by
    simpa [map_map, map_flatMap, Function.comp_def] using hpair.map (Function.uncurry F)
  have hlt_abs : ∀ {a} b (hb : b < M.length) (hab : a < b), M[a]'(hab.trans hb) = M[b] →
      (M.take a).countP (fun p ↦ decide (p = M[a]'(hab.trans hb))) ≠
        (M.take b).countP (fun p ↦ decide (p = M[b])) := fun b hb hab he ↦ by
    have h := countP_take_lt_of_getElem' (M.take b) (by rwa [length_take_of_le hb.le])
    rw [take_take, Nat.min_eq_left hab.le, getElem_take, he] at h
    exact Nat.ne_of_lt (by simpa [he] using h)
  have hnd₁ : ((List.range M.length).attach.map fun ⟨t, ht⟩ ↦ let xt := M[t]'(mem_range.mp ht)
      (xt, (M.take t).countP fun p ↦ decide (p = xt))).Nodup := by
    rw [nodup_iff_injective_getElem]; rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hiM : i < M.length := by simpa using hi
    have hjM : j < M.length := by simpa using hj
    simp only [getElem_map, getElem_attach, getElem_range, Prod.mk.injEq] at heq; apply Fin.ext
    rcases lt_trichotomy i j with h | rfl | h
    exacts [absurd heq.2 (hlt_abs j hjM h heq.1), rfl,
      absurd heq.2.symm (hlt_abs i hiM h heq.1.symm)]
  have hnd₂ : (M.dedup.flatMap fun a ↦
      (List.range (M.countP fun p ↦ decide (p = a))).map (a, ·)).Nodup :=
    nodup_flatMap.mpr ⟨fun _ _ ↦ nodup_range.map (fun _ _ h ↦ (Prod.mk.inj h).2),
      (nodup_dedup M).imp fun {a b} hne x h₁ h₂ ↦ by
        obtain ⟨_, _, rfl⟩ := mem_map.mp h₁; obtain ⟨_, _, h⟩ := mem_map.mp h₂
        exact hne (Prod.mk.inj h).1.symm⟩
  rw [perm_ext_iff_of_nodup hnd₁ hnd₂]; rintro ⟨a, k⟩; simp only [mem_map, mem_attach, true_and,
    Subtype.exists, mem_range, mem_flatMap, mem_dedup, Prod.mk.injEq]
  refine ⟨by rintro ⟨t, ht, rfl, rfl⟩; exact ⟨M[t], getElem_mem ht, _,
      countP_take_lt_of_getElem' M ht, rfl, rfl⟩, fun ⟨a', _, k', hk', ha', hk''⟩ ↦ ?_⟩
  subst ha' hk''
  have hex : ∀ (L : List γ) k, k < L.countP (fun p ↦ decide (p = a')) → ∃ t, ∃ ht : t < L.length,
      L[t] = a' ∧ (L.take t).countP (fun p ↦ decide (p = a')) = k := fun L ↦ by
    induction L using reverseRecOn with | nil => simp | append_singleton L x ih =>
      intro k hk; rw [countP_append, countP_cons, countP_nil] at hk
      by_cases hlt : k < L.countP (fun p ↦ decide (p = a'))
      · obtain ⟨t, ht, hLt, hct⟩ := ih k hlt; exact ⟨t, by simp; omega,
          by rw [getElem_append_left ht, hLt], by rw [take_append_of_le_length ht.le, hct]⟩
      · have hxa : x = a' := by by_contra hne; simp [hne] at hk; omega
        exact ⟨L.length, by simp, by simp [hxa],
          by simp [show k = L.countP (fun p ↦ decide (p = a')) by simp [hxa] at hk; omega]⟩
  obtain ⟨t, ht, hMt, hct⟩ := hex M k' hk'; exact ⟨t, ht, hMt, by rw [hMt, hct]⟩
private theorem map_shift_ballCoords_eq_canonical {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    let sh₂ := shiftTagOrderEmbedding ε₂ (fun y ↦ w.countP fun p ↦ decide (p.2 = y))
    (ballCoords ε₁ ε₂ w).map (Prod.map (OrderIso.refl (α₁ ×ₗ ℤ)).toOrderEmbedding sh₂) =
      (List.range w.length).attach.map fun ⟨t, ht⟩ ↦ let xy := w[t]'(mem_range.mp ht)
        let k := (w.take t).countP fun p ↦ decide (p = xy)
        let m := w.countP fun p ↦ decide (p = xy)
        let a := w.countP fun p ↦ decide (p.1 = xy.1 ∧ xy.2 < p.2)
        let b := w.countP fun p ↦ decide (p.2 = xy.2 ∧ xy.1 < p.1)
        (toLex (xy.1, if ε₁ xy.1 = 0 then 0 else ((a + k : ℕ) : ℤ)),
          toLex (xy.2, if ε₂ xy.2 = 0 then 0 else ((b + (m - 1 - k) : ℕ) : ℤ))) := by
  have hp := pairwise_iff_getElem.mp hw; dsimp only
  refine List.ext_getElem (by simp) fun t ht₁ _ ↦ ?_
  have htw : t < w.length := by simpa using ht₁
  rw [getElem_map, getElem_ballCoords _ _ _ htw]
  simp only [getElem_map, getElem_attach, getElem_range, Prod.map, OrderIso.coe_toOrderEmbedding,
    OrderIso.refl_apply, shiftTagOrderEmbedding_apply, ballRowTag_def, ballColTag_def]
  refine Prod.ext (ofLex.injective (Prod.ext rfl ?_)) (ofLex.injective (Prod.ext rfl ?_)) <;>
    simp only [ofLex_toLex]
  · rcases zmod2_cases' (ε₁ w[t].1) with h0 | h1; · simp [h0]
    have hne0 : ε₁ w[t].1 ≠ 0 := by rw [h1]; decide
    have hcnt := countP_take_split_of_forall w htw (fun p ↦ decide (p.1 = w[t].1))
      (fun p ↦ decide (p.1 = w[t].1 ∧ w[t].2 < p.2))
      (fun d hd ↦ decide_eq_false fun ⟨hfst, hgt⟩ ↦ by cases d with
        | zero => exact lt_irrefl _ hgt | succ d =>
          exact not_le_of_gt hgt (superColRel_snd_swap_of_signedProdRowRel_of_eq_one
            (hp t (t + (d + 1)) htw hd (by omega)) hfst.symm h1).le)
      fun i hi ↦ by
        simp only [decide_eq_true_eq]
        exact ⟨⟨fun hxf ↦ (superColRel_snd_swap_of_signedProdRowRel_of_eq_one
            (hp i t (hi.trans htw) htw hi) hxf (hxf ▸ h1)).elim
            (fun h ↦ Or.inl ⟨hxf, h⟩) fun ⟨h, _⟩ ↦ Or.inr (Prod.ext hxf h.symm),
          fun h ↦ h.elim And.left (· ▸ rfl)⟩, fun ⟨⟨_, hgt⟩, heq⟩ ↦ lt_irrefl _ (heq ▸ hgt)⟩
    simp only [hne0, ite_false, hcnt]
  · rcases zmod2_cases' (ε₂ w[t].2) with h0 | h1; · simp [h0]
    have hne0 : ε₂ w[t].2 ≠ 0 := by rw [h1]; decide
    simp only [hne0, ite_false]
    have htot := countP_split_disj w (fun p ↦ decide (p.2 = w[t].2))
      (fun p ↦ decide (p.2 = w[t].2 ∧ p.1 ≤ w[t].1))
      (fun p ↦ decide (p.2 = w[t].2 ∧ w[t].1 < p.1)) fun p _ ↦ by
      simp only [decide_eq_true_eq]; exact ⟨⟨fun hy ↦ (le_or_gt p.1 w[t].1).imp
        (And.intro hy) (And.intro hy), fun h ↦ h.elim And.left And.left⟩,
        fun ⟨⟨_, hle⟩, ⟨_, hgt⟩⟩ ↦ not_lt_of_ge hle hgt⟩
    have htot2 := countP_split_disj w (fun p ↦ decide (p.2 = w[t].2 ∧ p.1 ≤ w[t].1))
      (fun p ↦ decide (p.2 = w[t].2 ∧ p.1 < w[t].1)) (fun p ↦ decide (p = w[t])) fun p _ ↦ by
      simp only [decide_eq_true_eq]; exact ⟨⟨fun ⟨hy, hle⟩ ↦ hle.lt_or_eq.imp
        (And.intro hy) fun h1 ↦ Prod.ext h1 hy, fun h ↦ h.elim (fun ⟨hy, hlt⟩ ↦ ⟨hy, hlt.le⟩)
        (· ▸ ⟨rfl, le_rfl⟩)⟩, fun ⟨⟨_, hlt⟩, heq⟩ ↦ lt_irrefl _ (heq ▸ hlt)⟩
    have htake := countP_take_split_of_forall w htw (fun p ↦ decide (p.2 = w[t].2))
      (fun p ↦ decide (p.2 = w[t].2 ∧ p.1 < w[t].1))
      (fun d hd ↦ decide_eq_false fun ⟨_, hlt⟩ ↦ by cases d with
        | zero => exact lt_irrefl _ hlt | succ d =>
          exact not_le_of_gt hlt (hp t (t + (d + 1)) htw hd (by omega)).fst_le)
      fun i hi ↦ by
        simp only [decide_eq_true_eq]
        exact ⟨⟨fun hxs ↦ (hp i t (hi.trans htw) htw hi).fst_le.lt_or_eq.elim
            (fun h ↦ Or.inl ⟨hxs, h⟩) fun h ↦ Or.inr (Prod.ext h hxs),
          fun h ↦ h.elim And.left (· ▸ rfl)⟩, fun ⟨⟨_, hlt⟩, heq⟩ ↦ lt_irrefl _ (heq ▸ hlt)⟩
    have hkm := countP_take_lt_of_getElem' w htw
    set m := w.countP fun p ↦ decide (p = w[t])
    set k := (w.take t).countP fun p ↦ decide (p = w[t])
    set b := w.countP fun p ↦ decide (p.2 = w[t].2 ∧ w[t].1 < p.1)
    exact (by omega : (w.countP fun p ↦ decide (p.2 = w[t].2) : ℤ) - 1 +
      -((w.take t).countP fun p ↦ decide (p.2 = w[t].2) : ℤ) = ((b + (m - 1 - k) : ℕ) : ℤ))
/-- **Transpose symmetry of Step 1 (`ballCoords_signedTwoRowInv_perm`)**: up to order-preserving
column-tag shifts, the Step-1 ball array of `signedTwoRowInv ε₂ w` is a permutation of the
coordinate transpose of the Step-1 ball array of `w`. -/
theorem ballCoords_signedTwoRowInv_perm {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    let u := signedTwoRowInv ε₂ w
    let sh₁ := shiftTagOrderEmbedding ε₁ (fun x ↦ w.countP fun p ↦ decide (p.1 = x))
    let sh₂ := shiftTagOrderEmbedding ε₂ (fun y ↦ w.countP fun p ↦ decide (p.2 = y))
    ((ballCoords ε₂ ε₁ u).map (Prod.map (OrderIso.refl _).toOrderEmbedding sh₁)).Perm
      (((ballCoords ε₁ ε₂ w).map (Prod.map (OrderIso.refl _).toOrderEmbedding sh₂)).map
        Prod.swap) := by
  intro u sh₁ sh₂; have hu := isSignedTwoRowed_signedTwoRowInv hw
  have hperm_uw := signedTwoRowInv_perm ε₂ w
  have hc : ∀ Q : α₂ × α₁ → Bool, u.countP Q = w.countP (fun p ↦ Q p.swap) := fun Q ↦ by
    rw [hperm_uw.countP_eq, countP_map]; rfl
  have hsh₁ : sh₁ = shiftTagOrderEmbedding ε₁ (fun x ↦ u.countP fun q ↦ decide (q.2 = x)) :=
    congrArg (shiftTagOrderEmbedding ε₁) (funext fun x ↦ (hc fun q ↦ decide (q.2 = x)).symm)
  rw [hsh₁, map_shift_ballCoords_eq_canonical hu, map_shift_ballCoords_eq_canonical hw, map_map]
  let mkPt (y : α₂) (x : α₁) (r c : ℕ) : (α₂ ×ₗ ℤ) × (α₁ ×ₗ ℤ) :=
    (toLex (y, if ε₂ y = 0 then 0 else (r : ℤ)), toLex (x, if ε₁ x = 0 then 0 else (c : ℤ)))
  let fU (yx : α₂ × α₁) (k : ℕ) := mkPt yx.1 yx.2
    ((u.countP fun q ↦ decide (q.1 = yx.1 ∧ yx.2 < q.2)) + k)
    ((u.countP fun q ↦ decide (q.2 = yx.2 ∧ yx.1 < q.1)) +
      ((u.countP fun q ↦ decide (q = yx)) - 1 - k))
  let gU (yx : α₂ × α₁) (k : ℕ) := mkPt yx.1 yx.2
    ((u.countP fun q ↦ decide (q.1 = yx.1 ∧ yx.2 < q.2)) +
      ((u.countP fun q ↦ decide (q = yx)) - 1 - k))
    ((u.countP fun q ↦ decide (q.2 = yx.2 ∧ yx.1 < q.1)) + k)
  let fW (xy : α₁ × α₂) (k : ℕ) := mkPt xy.2 xy.1
    ((w.countP fun p ↦ decide (p.2 = xy.2 ∧ xy.1 < p.1)) +
      ((w.countP fun p ↦ decide (p = xy)) - 1 - k))
    ((w.countP fun p ↦ decide (p.1 = xy.1 ∧ xy.2 < p.2)) + k)
  refine (indexed_perm_flatMap_dedup u fU).trans
    (Perm.trans ?_ (indexed_perm_flatMap_dedup w fW).symm)
  have hrev_fg : ∀ yx, ((List.range (u.countP fun q ↦ decide (q = yx))).map (fU yx)).Perm
      ((List.range (u.countP fun q ↦ decide (q = yx))).map (gU yx)) := fun yx ↦ by
    set m := u.countP fun q ↦ decide (q = yx)
    have heq : ((List.range m).map (fU yx)).reverse = (List.range m).map (gU yx) :=
      List.ext_getElem (by simp) fun i _ hi₂ ↦ by
        have him : i < m := by simpa using hi₂
        simp [fU, gU, m, show m - 1 - (m - 1 - i) = i by omega]
    exact heq ▸ (reverse_perm _).symm
  have hdp : u.dedup.Perm (w.dedup.map Prod.swap) := by
    rw [perm_ext_iff_of_nodup (nodup_dedup _) ((nodup_dedup w).map Prod.swap_injective)]
    intro yx; rw [mem_dedup, hperm_uw.mem_iff, mem_map, mem_map]
    exact ⟨fun ⟨xy, h, e⟩ ↦ ⟨xy, mem_dedup.mpr h, e⟩, fun ⟨xy, h, e⟩ ↦ ⟨xy, mem_dedup.mp h, e⟩⟩
  refine ((Perm.flatMap_left _ fun yx _ ↦ hrev_fg yx).trans (hdp.flatMap_right _)).trans ?_
  rw [flatMap_map]; refine Perm.of_eq (flatMap_congr fun xy _ ↦ ?_)
  have hm : u.countP (fun q ↦ decide (q = xy.swap)) = w.countP (fun p ↦ decide (p = xy)) :=
    (hc _).trans (countP_congr fun p _ ↦ by simp [Prod.swap_inj])
  rw [hm]; exact map_congr_left fun _ _ ↦ by
    simp only [gU, fW, Prod.fst_swap, Prod.snd_swap, hc, Prod.swap_inj]
private theorem matrixBallTRows_eq_map_shift {β₁ β₂ : Type*} [LinearOrder β₁] [LinearOrder β₂]
    (ε₁ : β₁ → ZMod 2) (ε₂ : β₂ → ZMod 2) (w : List (β₁ × β₂)) (sh : (β₂ ×ₗ ℤ) ↪o (β₂ ×ₗ ℤ))
    (hsh : ∀ t, (ofLex (sh t)).1 = (ofLex t).1) :
    matrixBallTRows ε₁ ε₂ w = ((matrixBallSequence ((ballCoords ε₁ ε₂ w).map
      (Prod.map (OrderIso.refl (β₁ ×ₗ ℤ)).toOrderEmbedding sh))).map ballLayerLeftmostCols).map
        (List.map fun c ↦ (ofLex c).1) := by
  rw [matrixBallTRows_def, ← map_matrixBallSequence_orderEmbedding
    (OrderIso.refl _).toOrderEmbedding sh, map_map, map_map]
  exact map_congr_left fun B _ ↦ by
    dsimp only [Function.comp_def]; rw [← map_ballLayerLeftmostCols_orderEmbedding
      (OrderIso.refl _).toOrderEmbedding sh, map_map]; simp [Function.comp_def, hsh]
private theorem matrixBallQRows_eq_map_shift {β₁ β₂ : Type*} [LinearOrder β₁] [LinearOrder β₂]
    (ε₁ : β₁ → ZMod 2) (ε₂ : β₂ → ZMod 2) (w : List (β₁ × β₂)) (sh : (β₂ ×ₗ ℤ) ↪o (β₂ ×ₗ ℤ)) :
    matrixBallQRows ε₁ ε₂ w = ((matrixBallSequence ((ballCoords ε₁ ε₂ w).map
      (Prod.map (OrderIso.refl (β₁ ×ₗ ℤ)).toOrderEmbedding sh))).map ballLayerTopmostRows).map
        (List.map fun r ↦ (ofLex r).1) := by
  rw [matrixBallQRows_def, ← map_matrixBallSequence_orderEmbedding
    (OrderIso.refl _).toOrderEmbedding sh, map_map, map_map]
  exact map_congr_left fun B _ ↦ by
    simp only [Function.comp_def, ← map_ballLayerTopmostRows_orderEmbedding
      (OrderIso.refl _).toOrderEmbedding sh, map_map]; rfl
/-- **Matrix-ball transpose symmetry**: applying the super matrix-ball construction to
`signedTwoRowInv ε₂ w` swaps `matrixBallTRows` and `matrixBallQRows`. -/
theorem matrixBallRows_signedTwoRowInv {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    matrixBallTRows ε₂ ε₁ (signedTwoRowInv ε₂ w) = matrixBallQRows ε₁ ε₂ w ∧
      matrixBallQRows ε₂ ε₁ (signedTwoRowInv ε₂ w) = matrixBallTRows ε₁ ε₂ w := by
  set u := signedTwoRowInv ε₂ w
  set sh₁ := shiftTagOrderEmbedding ε₁ (fun x ↦ w.countP fun p ↦ decide (p.1 = x))
  set sh₂ := shiftTagOrderEmbedding ε₂ (fun y ↦ w.countP fun p ↦ decide (p.2 = y))
  have hseq := matrixBallSequence_congr_perm (ballCoords_signedTwoRowInv_perm hw)
  have h1T := matrixBallTRows_eq_map_shift ε₂ ε₁ u sh₁ (fst_ofLex_shiftTagOrderEmbedding _ _)
  have h1Q := matrixBallQRows_eq_map_shift ε₂ ε₁ u sh₁
  have h2T := matrixBallTRows_eq_map_shift ε₁ ε₂ w sh₂ (fst_ofLex_shiftTagOrderEmbedding _ _)
  have h2Q := matrixBallQRows_eq_map_shift ε₁ ε₂ w sh₂
  rw [← map_ballLayerLeftmostCols_matrixBallSequence_swap] at h2Q
  rw [← map_ballLayerTopmostRows_matrixBallSequence_swap] at h2T
  exact ⟨by rw [h1T, hseq, ← h2Q], by rw [h1Q, hseq, ← h2T]⟩
/-- **Symmetry of the super-RSK correspondence (`symmetryRSK`)**: every valid signed two-rowed
array `w` satisfies `HasRSKSymmetry ε₁ ε₂ w`, i.e.,
`superRSKRows ε₁ (signedTwoRowInv ε₂ w) = ((superRSKRows ε₂ w).2, (superRSKRows ε₂ w).1)`. -/
theorem symmetryRSK {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {w : List (α₁ × α₂)}
    (hw : IsSignedTwoRowed ε₁ ε₂ w) : HasRSKSymmetry ε₁ ε₂ w := by
  rw [hasRSKSymmetry_iff, ← matrixBallConstruction_eq (isSignedTwoRowed_signedTwoRowInv hw),
    ← matrixBallConstruction_eq hw]
  exact Prod.ext (matrixBallRows_signedTwoRowInv hw).1 (matrixBallRows_signedTwoRowInv hw).2
/-- Shape invariance under `signedTwoRowInv`. -/
@[simp] theorem superRSKShape_signedTwoRowInv {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    superRSKShape ε₁ (signedTwoRowInv ε₂ w) = superRSKShape ε₂ w := by
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_superRSKShape, rowLen_superRSKShape,
    (Prod.mk.inj ((hasRSKSymmetry_iff _ _ _).mp (symmetryRSK hw))).1, length_getD_superRSKRows_eq]
/-- Diagram-level symmetry of the super-RSK correspondence: `(T(w^inv), Q(w^inv))` coincides with
`(Q(w), T(w))` after identifying their common Young diagram shape. -/
theorem superRSK_symmetry_diagram {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    HEq (superRSK_T ε₁ (signedTwoRowInv ε₂ w),
          superRSK_Q ε₂ ε₁ (signedTwoRowInv ε₂ w) (isSignedTwoRowed_signedTwoRowInv hw))
      (superRSK_Q ε₁ ε₂ w hw, superRSK_T ε₂ w) := by
  have hsym := Prod.mk.inj ((hasRSKSymmetry_iff _ _ _).mp (symmetryRSK hw))
  have hp : ∀ {μ ν : YoungDiagram} (h : μ = ν) {T₁ : SuperTableau ε₁ μ} {Q₁ : SuperTableau ε₂ μ}
      {Q₀ : SuperTableau ε₁ ν} {T₀ : SuperTableau ε₂ ν},
      T₁.toRows = Q₀.toRows → Q₁.toRows = T₀.toRows → HEq (T₁, Q₁) (Q₀, T₀) := by
    intro μ ν h T₁ Q₁ Q₀ T₀ hT hQ; subst h
    rw [SuperTableau.toRows_injective hT, SuperTableau.toRows_injective hQ]
  exact hp (superRSKShape_signedTwoRowInv hw) (by simp [hsym.1]) (by simp [hsym.2])
end SymmetryRSK
/-! ### Worked Examples of the Super Matrix-Ball Construction -/
section MatrixBallWorkedExamples
theorem ex1_matrixBallRows :
    matrixBallTRows ex1Eps ex1Eps ex1W = ex1T ∧ matrixBallQRows ex1Eps ex1Eps ex1W = ex1Q :=
  Prod.mk.inj ((matrixBallConstruction_eq ex1_isSignedTwoRowed).trans ex1_superRSKRows)
theorem ex1_matrixBallRows_inv : matrixBallTRows ex1Eps ex1Eps ex1WInv = ex1Q ∧
    matrixBallQRows ex1Eps ex1Eps ex1WInv = ex1T := by
  rw [← ex1_signedTwoRowInv, (matrixBallRows_signedTwoRowInv ex1_isSignedTwoRowed).1,
    (matrixBallRows_signedTwoRowInv ex1_isSignedTwoRowed).2]
  exact ⟨ex1_matrixBallRows.2, ex1_matrixBallRows.1⟩
theorem ex2_matrixBallRows : matrixBallTRows ex2Eps₁ ex2Eps₂ ex2W = ex2T ∧
    matrixBallQRows ex2Eps₁ ex2Eps₂ ex2W = ex2Q :=
  Prod.mk.inj ((matrixBallConstruction_eq ex2_isSignedTwoRowed).trans ex2_superRSKRows)
theorem ex2_matrixBallRows_inv : matrixBallTRows ex2Eps₂ ex2Eps₁ ex2WInv = ex2Q ∧
    matrixBallQRows ex2Eps₂ ex2Eps₁ ex2WInv = ex2T := by
  rw [← ex2_signedTwoRowInv, (matrixBallRows_signedTwoRowInv ex2_isSignedTwoRowed).1,
    (matrixBallRows_signedTwoRowInv ex2_isSignedTwoRowed).2]
  exact ⟨ex2_matrixBallRows.2, ex2_matrixBallRows.1⟩
end MatrixBallWorkedExamples
end Papers.arxiv_2206_15451
