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
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.StarBijection
public import Papers.arxiv_2205_09686.WordOps
public import Papers.arxiv_2205_09686.TwoStarCriteria

/-!
# Two-Star Dyck Paths with $L(D) = 4$: Type 1 Enumeration

Word-operation helper lemmas and bijective enumeration of the first subfamily of two-star
Dyck paths in $\widehat{\mathcal{D}}_n$: paths with $x_1(D) \notin \{y_2(D), y_2(D) + 1\}$.

## Main declarations

- `deleteAtNth_comm`, `deleteAtNth_swap_lt`, `insertBeforeNth_deleteAtNth_of_followed`,
  `insertAfterNth_deleteAtNth_of_preceded`, `insertAfterNth_insertBeforeNth_comm`: inversion
  and commutation identities for occurrence-indexed insertion and deletion.
- `isStarMotzkinList_insertUpDown`, `isStarMotzkinList_deleteUpDown`,
  `starIndices_insertAt_insertAt_star`: matched `(u, d)` pair preservation and two-star index
  tracking used across the four Type 1–4 bijections in Section 5.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:694–879` (Section 5 word-surgery infrastructure for `Lemma \ref{L4Type1}`,
  `Lemma \ref{L4Type2}`, `Lemma \ref{L4Type3}`, `Lemma \ref{L4Type4}`).

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Shared list, star-index, and insertion/deletion helpers -/

theorem pairwise_lt_eq_of_mem_iff :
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
    subst hxy; congr 1
    refine pairwise_lt_eq_of_mem_iff hxs hys fun z ↦ ?_
    have hz := h z; simp only [List.mem_cons] at hz
    exact ⟨fun hzx ↦ (hz.mp (Or.inr hzx)).resolve_left (ne_of_gt (hx_lt z hzx)),
      fun hzy ↦ (hz.mpr (Or.inr hzy)).resolve_left (ne_of_gt (hy_lt z hzy))⟩

theorem count_star_map_motzkinStepToStar_ft :
    ∀ w : List Combinatorics.MotzkinStep, (w.map motzkinStepToStar).count .star = 0
  | [] => by simp
  | s :: ws => by
    have hne : motzkinStepToStar s ≠ .star := by cases s <;> simp
    simpa [hne] using count_star_map_motzkinStepToStar_ft ws

theorem length_eq_count_starMotzkinStep :
    ∀ w : List StarMotzkinStep,
      w.length = w.count .level + w.count .up + w.count .down + w.count .star
  | [] => by simp
  | c :: cs => by
    have ih := length_eq_count_starMotzkinStep cs
    cases c <;> simp <;> omega

theorem starIndices_nil : starIndices [] = [] :=
  pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices []) (by simp) fun x ↦ by
    rw [mem_starIndices_iff]; simp

theorem starIndices_cons (c : StarMotzkinStep) (cs : List StarMotzkinStep) :
    starIndices (c :: cs) =
      (if c == StarMotzkinStep.star then [0] else []) ++ (starIndices cs).map (· + 1) := by
  have hmap_pw : ((starIndices cs).map (· + 1)).Pairwise (· < ·) :=
    (pairwise_lt_starIndices cs).map (· + 1) (fun _ _ h ↦ by omega)
  have hpw : ((if c == StarMotzkinStep.star then [0] else []) ++
      (starIndices cs).map (· + 1)).Pairwise (· < ·) := by
    split_ifs
    · simp only [List.singleton_append, List.pairwise_cons, List.mem_map]
      exact ⟨fun _ ⟨_, _, heq⟩ ↦ by omega, hmap_pw⟩
    · simpa using hmap_pw
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) hpw fun x ↦ ?_
  rw [mem_starIndices_iff]
  cases x with
  | zero => cases c <;> simp
  | succ k => split_ifs <;> simp [mem_starIndices_iff]

theorem getElem?_insertAt_lt {α : Type*} {w ins : List α} {idx j : ℕ}
    (hidx : idx ≤ w.length) (hj : j < idx) : (insertAt w idx ins)[j]? = w[j]? := by
  rw [insertAt_def, List.append_assoc,
    List.getElem?_append_left (by rw [List.length_take_of_le hidx]; exact hj),
    List.getElem?_take_of_lt hj]

theorem getElem?_insertAt_singleton_eq {α : Type*} {w : List α} {idx : ℕ} {a : α}
    (hidx : idx ≤ w.length) : (insertAt w idx [a])[idx]? = some a := by
  rw [insertAt_def, List.append_assoc,
    List.getElem?_append_right (by rw [List.length_take_of_le hidx]),
    List.length_take_of_le hidx, Nat.sub_self]
  simp

theorem getElem?_insertAt_add {α : Type*} {w ins : List α} {idx j : ℕ}
    (hidx : idx ≤ w.length) : (insertAt w idx ins)[idx + ins.length + j]? = w[idx + j]? := by
  rw [insertAt_def, List.append_assoc,
    List.getElem?_append_right (by rw [List.length_take_of_le hidx]; omega),
    List.length_take_of_le hidx, show idx + ins.length + j - idx = ins.length + j by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_drop]

theorem take_insertAt_le {α : Type*} {w ins : List α} {idx k : ℕ}
    (hidx : idx ≤ w.length) (hk : k ≤ idx) : (insertAt w idx ins).take k = w.take k := by
  rw [insertAt_def, List.append_assoc,
    List.take_append_of_le_length (by rw [List.length_take_of_le hidx]; exact hk),
    List.take_take, min_eq_left hk]

theorem countP_take_insertAt_ge {α : Type*} (p : α → Bool) {w ins : List α} {idx k : ℕ}
    (hidx : idx ≤ w.length) (hk : idx ≤ k) :
    ((insertAt w idx ins).take (k + ins.length)).countP p =
      (w.take k).countP p + ins.countP p := by
  have hlen : (w.take idx).length = idx := List.length_take_of_le hidx
  rw [insertAt_def, List.append_assoc, List.take_append,
    List.take_of_length_le (l := w.take idx) (by rw [hlen]; omega), hlen,
    show k + ins.length - idx = ins.length + (k - idx) by omega,
    List.take_append, List.take_of_length_le (l := ins) (by omega),
    show ins.length + (k - idx) - ins.length = k - idx by omega,
    List.countP_append, List.countP_append]
  have hsp : w.take k = w.take idx ++ (w.drop idx).take (k - idx) := by
    conv_lhs => rw [← List.take_append_drop idx w]
    rw [List.take_append, List.take_of_length_le (l := w.take idx) (by rw [hlen]; exact hk),
      hlen]
  have hcp := congrArg (List.countP p) hsp
  rw [List.countP_append] at hcp; omega

theorem count_take_insertAt_ge {α : Type*} [DecidableEq α] (c : α) {w ins : List α}
    {idx k : ℕ} (hidx : idx ≤ w.length) (hk : idx ≤ k) :
    ((insertAt w idx ins).take (k + ins.length)).count c = (w.take k).count c + ins.count c := by
  simp only [List.count_eq_countP]; exact countP_take_insertAt_ge _ hidx hk

theorem count_take_insertAt_singleton {α : Type*} [DecidableEq α] {c a : α} {w : List α}
    {idx m : ℕ} (hidx : idx ≤ w.length) (hm : idx < m) :
    ((insertAt w idx [a]).take m).count c = (w.take (m - 1)).count c + [a].count c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using count_take_insertAt_ge c (ins := [a]) hidx (show idx ≤ k by omega)

theorem starIndices_insertAt_ne_star {w : List StarMotzkinStep} {idx : ℕ}
    {c : StarMotzkinStep} (hc : c ≠ .star) (hidx : idx ≤ w.length) :
    starIndices (insertAt w idx [c]) =
      (starIndices w).map (fun k ↦ if k < idx then k else k + 1) := by
  let f : ℕ → ℕ := fun k ↦ if k < idx then k else k + 1
  have hf : ∀ a b, a < b → f a < f b := fun a b hab ↦ by
    dsimp only [f]; split_ifs <;> omega
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _)
    ((pairwise_lt_starIndices w).map f hf) fun x ↦ ?_
  rw [mem_starIndices_iff, List.mem_map]
  rcases lt_trichotomy x idx with hxlt | rfl | hxgt
  · rw [getElem?_insertAt_lt hidx hxlt, ← mem_starIndices_iff]
    exact ⟨fun hx ↦ ⟨x, hx, by simp [hxlt]⟩, fun ⟨k, hk, hfk⟩ ↦ by
      change (if k < idx then k else k + 1) = x at hfk
      split_ifs at hfk with hklt; exacts [hfk ▸ hk, by omega]⟩
  · rw [getElem?_insertAt_singleton_eq hidx, Option.some.injEq]
    refine ⟨fun h ↦ absurd h hc, fun ⟨k, _, hfk⟩ ↦ ?_⟩
    change (if k < x then k else k + 1) = x at hfk; split_ifs at hfk <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, x = idx + 1 + j := ⟨x - idx - 1, by omega⟩
    have hget := getElem?_insertAt_add (w := w) (ins := [c]) hidx (j := j)
    simp only [List.length_singleton] at hget
    rw [hget, ← mem_starIndices_iff]
    refine ⟨fun hmem ↦ ⟨idx + j, hmem, ?_⟩, fun ⟨k, hk, hfk⟩ ↦ ?_⟩
    · split_ifs <;> omega
    · change (if k < idx then k else k + 1) = idx + 1 + j at hfk
      split_ifs at hfk <;> [omega; rwa [show idx + j = k by omega]]

theorem nthIndex_insertAt_false {α : Type*} {q : α → Bool} {w : List α} {idx m p : ℕ} {c : α}
    (hc : q c = false) (hidx : idx ≤ w.length) (h : nthIndex q w m = some p) :
    nthIndex q (insertAt w idx [c]) m = some (if p < idx then p else p + 1) := by
  obtain ⟨hlt, hqp, hcnt⟩ := (nthIndex_eq_some_iff q w m p).mp h
  rw [nthIndex_eq_some_iff]
  split_ifs with hp
  · have hlt' : p < (insertAt w idx [c]).length := by
      rw [length_insertAt, List.length_singleton]; omega
    have hget : (insertAt w idx [c])[p]'hlt' = w[p]'hlt := by
      have hg := getElem?_insertAt_lt (ins := [c]) hidx hp
      rwa [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
    exact ⟨hlt', by rwa [hget], by rwa [take_insertAt_le hidx hp.le]⟩
  · have hge : idx ≤ p := Nat.le_of_not_lt hp
    have hlt' : p + 1 < (insertAt w idx [c]).length := by
      rw [length_insertAt, List.length_singleton]; omega
    have hget : (insertAt w idx [c])[p + 1]'hlt' = w[p]'hlt := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
      have hg := getElem?_insertAt_add (w := w) (ins := [c]) hidx (j := j)
      simp only [List.length_singleton] at hg
      rw [show idx + 1 + j = p + 1 by omega, show idx + j = p by omega,
        List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
      exact hg
    have hc' := countP_take_insertAt_ge q hidx hge (ins := [c])
    simp only [List.length_singleton, List.countP_cons, hc, List.countP_nil,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hc'
    exact ⟨hlt', by rwa [hget], by simp [hc', hcnt]⟩

theorem nthIndex_insertAt_true_lt {α : Type*} {q : α → Bool} {w : List α} {idx m p : ℕ}
    {c : α} (hidx : idx ≤ w.length) (hm : m < (w.take idx).countP q)
    (h : nthIndex q w m = some p) :
    p < idx ∧ nthIndex q (insertAt w idx [c]) m = some p := by
  obtain ⟨hlt, hqp, hcnt⟩ := (nthIndex_eq_some_iff q w m p).mp h
  have hp_lt : p < idx := by
    by_contra hge
    have hc := congrArg (List.countP q) (List.take_append_drop idx (w.take p))
    rw [List.take_take, min_eq_left (Nat.le_of_not_lt hge), List.countP_append] at hc; omega
  have hlt' : p < (insertAt w idx [c]).length := by
    rw [length_insertAt, List.length_singleton]; omega
  have hget : (insertAt w idx [c])[p]'hlt' = w[p]'hlt := by
    have hg := getElem?_insertAt_lt (ins := [c]) hidx hp_lt
    rwa [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
  exact ⟨hp_lt, (nthIndex_eq_some_iff q (insertAt w idx [c]) m p).mpr
    ⟨hlt', by rwa [hget], by rwa [take_insertAt_le hidx hp_lt.le]⟩⟩

theorem nthIndex_insertAt_true_ge {α : Type*} {q : α → Bool} {w : List α} {idx m p : ℕ}
    {c : α} (hc : q c = true) (hidx : idx ≤ w.length) (hm : (w.take idx).countP q ≤ m)
    (h : nthIndex q w m = some p) :
    idx ≤ p ∧ nthIndex q (insertAt w idx [c]) (m + 1) = some (p + 1) := by
  obtain ⟨hlt, hqp, hcnt⟩ := (nthIndex_eq_some_iff q w m p).mp h
  have hge : idx ≤ p := by
    by_contra hp_lt
    have hsp : (w.take (p + 1)).countP q ≤ (w.take idx).countP q := by
      have hc' := congrArg (List.countP q) (List.take_append_drop (p + 1) (w.take idx))
      rw [List.take_take, min_eq_left (by omega), List.countP_append] at hc'; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.countP_append,
      List.countP_singleton, hqp] at hsp
    simp only [↓reduceIte] at hsp; omega
  have hlt' : p + 1 < (insertAt w idx [c]).length := by
    rw [length_insertAt, List.length_singleton]; omega
  have hget : (insertAt w idx [c])[p + 1]'hlt' = w[p]'hlt := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
    have hg := getElem?_insertAt_add (w := w) (ins := [c]) hidx (j := j)
    simp only [List.length_singleton] at hg
    rw [show idx + 1 + j = p + 1 by omega, show idx + j = p by omega,
      List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
    exact hg
  have hc' := countP_take_insertAt_ge q hidx hge (ins := [c])
  simp only [List.length_singleton, List.countP_cons, hc, List.countP_nil, ↓reduceIte,
    Nat.zero_add] at hc'
  exact ⟨hge, (nthIndex_eq_some_iff q (insertAt w idx [c]) (m + 1) (p + 1)).mpr
    ⟨hlt', by rwa [hget], by rw [hc', hcnt]⟩⟩

private lemma insertAt_insertAt_comm {α : Type*} {w : List α} {i j : ℕ} {a b : α}
    (hij : i ≤ j) (hj : j ≤ w.length) :
    insertAt (insertAt w j [b]) i [a] = insertAt (insertAt w i [a]) (j + 1) [b] := by
  have hi : i ≤ w.length := le_trans hij hj
  have hj1 : j + 1 ≤ (insertAt w i [a]).length := by rw [length_insertAt]; simp; omega
  have hi1 : i ≤ (insertAt w j [b]).length := by rw [length_insertAt]; simp; omega
  refine List.ext_getElem? fun t ↦ ?_
  rcases lt_trichotomy t i with hti | rfl | hti
  · rw [getElem?_insertAt_lt hi1 hti, getElem?_insertAt_lt hj (lt_of_lt_of_le hti hij),
      getElem?_insertAt_lt hj1 (by omega), getElem?_insertAt_lt hi hti]
  · rw [getElem?_insertAt_singleton_eq hi1, getElem?_insertAt_lt hj1 (by omega),
      getElem?_insertAt_singleton_eq hi]
  · obtain ⟨k, rfl⟩ : ∃ k, t = i + 1 + k := ⟨t - i - 1, by omega⟩
    have hgL := getElem?_insertAt_add (w := insertAt w j [b]) (ins := [a]) hi1 (j := k)
    simp only [List.length_singleton] at hgL; rw [hgL]
    rcases lt_trichotomy (i + k) j with hkj | hkj | hkj
    · rw [getElem?_insertAt_lt hj hkj, getElem?_insertAt_lt hj1 (by omega)]
      have hgR := getElem?_insertAt_add (w := w) (ins := [a]) hi (j := k)
      simp only [List.length_singleton] at hgR; exact hgR.symm
    · rw [hkj, getElem?_insertAt_singleton_eq hj,
        show i + 1 + k = j + 1 by omega, getElem?_insertAt_singleton_eq hj1]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkj)
      rw [show i + k = j + 1 + r by omega, show i + 1 + k = j + 1 + 1 + r by omega]
      have hg1 := getElem?_insertAt_add (w := w) (ins := [b]) hj (j := r)
      have hg2 := getElem?_insertAt_add (w := insertAt w i [a]) (ins := [b]) hj1 (j := r)
      have hg3 := getElem?_insertAt_add (w := w) (ins := [a]) hi (j := j - i + r)
      simp only [List.length_singleton] at hg1 hg2 hg3
      rw [show j + 1 + r = i + 1 + (j - i + r) by omega, hg3,
        show i + (j - i + r) = j + r by omega] at hg2
      rw [hg1, hg2]

theorem insertAfterNth_insertBeforeNth_comm {α : Type*} {p q : α → Bool}
    (hdj : ∀ c, p c = true → q c = false) {w : List α} {r m : ℕ} {a b : α}
    (hpa : p a = true) (hqb : q b = true) (hr : r ≤ w.countP p) :
    insertAfterNth p (insertBeforeNth q w m [b]) r [a] =
      insertBeforeNth q (insertAfterNth p w r [a]) m [b] := by
  have hqa : q a = false := hdj a hpa
  cases r with
  | zero =>
    rw [insertAfterNth_zero, insertAfterNth_zero]
    cases hq : nthIndex q w m with
    | none =>
      have hcnt : w.countP q ≤ m := (nthIndex_eq_none_iff q w m).mp hq
      have hcnt' : ([a] ++ w).countP q ≤ m := by
        rw [List.countP_append, List.countP_singleton, hqa]; simpa using hcnt
      rw [insertBeforeNth_of_none hq,
        insertBeforeNth_of_none ((nthIndex_eq_none_iff _ _ _).mpr hcnt'),
        List.singleton_append, List.singleton_append, List.cons_append]
    | some idx =>
      have hlt := nthIndex_lt_length hq
      have hq' := nthIndex_insertAt_false hqa (Nat.zero_le w.length) hq
      rw [insertAt_zero] at hq'
      simp only [show ¬idx < 0 by omega, ↓reduceIte] at hq'
      rw [insertBeforeNth_of_nthIndex hq, insertBeforeNth_of_nthIndex hq',
        ← insertAt_zero (insertAt w idx [b]) [a], ← insertAt_zero w [a]]
      exact insertAt_insertAt_comm (Nat.zero_le idx) hlt.le
  | succ k =>
    obtain ⟨ip, hip⟩ : ∃ ip, nthIndex p w k = some ip := by
      cases h : nthIndex p w k with
      | some ip => exact ⟨ip, rfl⟩
      | none => exact absurd ((nthIndex_eq_none_iff p w k).mp h) (by omega)
    have hlt_ip := nthIndex_lt_length hip
    have hqb' : p b = false := by
      by_contra hb; have hb' := Bool.eq_true_of_not_eq_false hb
      have := hdj b hb'; simp [hqb] at this
    cases hq : nthIndex q w m with
    | none =>
      have hcnt : w.countP q ≤ m := (nthIndex_eq_none_iff q w m).mp hq
      have hcnt' : (insertAt w (ip + 1) [a]).countP q ≤ m := by
        rw [countP_insertAt, List.countP_singleton, hqa]; simpa using hcnt
      have hip' := nthIndex_insertAt_false hqb' le_rfl hip
      rw [insertBeforeNth_of_none hq, ← insertAt_of_length_le (w := w) (ins := [b]) le_rfl,
        insertAfterNth_succ_of_nthIndex hip',
        show (if ip < w.length then ip else ip + 1) = ip by simp [hlt_ip],
        insertAfterNth_succ_of_nthIndex hip,
        insertBeforeNth_of_none ((nthIndex_eq_none_iff _ _ _).mpr hcnt'),
        ← insertAt_of_length_le (w := insertAt w (ip + 1) [a]) (ins := [b]) le_rfl,
        length_insertAt, List.length_singleton]
      exact insertAt_insertAt_comm (w := w) (i := ip + 1) (j := w.length) hlt_ip le_rfl
    | some iq =>
      have hlt_iq := nthIndex_lt_length hq
      have hne : ip ≠ iq := fun heq ↦ by
        have hp_el := getElem_of_nthIndex hip; have hq_el := getElem_of_nthIndex hq
        subst heq; exact absurd hq_el (by simp [hdj _ hp_el])
      have hip' := nthIndex_insertAt_false hqb' hlt_iq.le hip
      have hq' := nthIndex_insertAt_false hqa hlt_ip hq
      rw [insertBeforeNth_of_nthIndex hq, insertAfterNth_succ_of_nthIndex hip',
        insertAfterNth_succ_of_nthIndex hip, insertBeforeNth_of_nthIndex hq']
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [hlt, ↓reduceIte, show ¬iq < ip + 1 by omega]
        exact insertAt_insertAt_comm (w := w) (i := ip + 1) (j := iq) hlt hlt_iq.le
      · simp only [show ¬ip < iq by omega, ↓reduceIte, show iq < ip + 1 by omega,
          show ip + 1 + 1 = ip + 2 by omega]
        exact (insertAt_insertAt_comm (w := w) (i := iq) (j := ip + 1) (by omega) hlt_ip).symm

private lemma length_delAt {α : Type*} {w : List α} {idx : ℕ} (h : idx < w.length) :
    (w.take idx ++ w.drop (idx + 1)).length + 1 = w.length := by
  have h1 := congrArg List.length (List.take_append_drop idx w)
  rw [List.drop_eq_getElem_cons h] at h1
  simp only [List.length_append, List.length_cons] at h1 ⊢; omega

theorem getElem?_delAt_lt {α : Type*} {w : List α} {idx j : ℕ}
    (h : idx < w.length) (hj : j < idx) :
    (w.take idx ++ w.drop (idx + 1))[j]? = w[j]? := by
  rw [List.getElem?_append_left (by rw [List.length_take_of_le h.le]; exact hj),
    List.getElem?_take_of_lt hj]

theorem getElem?_delAt_ge {α : Type*} {w : List α} {idx j : ℕ}
    (h : idx < w.length) (hj : idx ≤ j) :
    (w.take idx ++ w.drop (idx + 1))[j]? = w[j + 1]? := by
  rw [List.getElem?_append_right (by rw [List.length_take_of_le h.le]; exact hj),
    List.length_take_of_le h.le, List.getElem?_drop, show idx + 1 + (j - idx) = j + 1 by omega]

theorem take_delAt_le {α : Type*} {w : List α} {idx k : ℕ}
    (h : idx < w.length) (hk : k ≤ idx) :
    (w.take idx ++ w.drop (idx + 1)).take k = w.take k := by
  rw [List.take_append_of_le_length (by rw [List.length_take_of_le h.le]; exact hk),
    List.take_take, min_eq_left hk]

theorem countP_take_delAt_ge {α : Type*} (p : α → Bool) {w : List α} {idx k : ℕ}
    (h : idx < w.length) (hk : idx ≤ k) :
    ((w.take idx ++ w.drop (idx + 1)).take k).countP p + (if p (w[idx]'h) then 1 else 0) =
      (w.take (k + 1)).countP p := by
  have hlen : (w.take idx).length = idx := List.length_take_of_le h.le
  have h1 : (w.take idx ++ w.drop (idx + 1)).take k =
      w.take idx ++ (w.drop (idx + 1)).take (k - idx) := by
    rw [List.take_append, List.take_of_length_le (l := w.take idx) (by rw [hlen]; omega), hlen]
  have hsp : w.take (k + 1) =
      w.take idx ++ [w[idx]'h] ++ (w.drop (idx + 1)).take (k - idx) := by
    nth_rw 1 [show w = w.take idx ++ [w[idx]'h] ++ w.drop (idx + 1) from by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons h,
        List.take_append_drop]]
    rw [List.append_assoc, List.take_append,
      List.take_of_length_le (l := w.take idx) (by rw [hlen]; omega), hlen,
      show k + 1 - idx = 1 + (k - idx) by omega, List.take_append,
      List.take_of_length_le (l := [w[idx]'h]) (by simp), List.length_singleton,
      show 1 + (k - idx) - 1 = k - idx by omega, List.append_assoc]
  rw [h1, List.countP_append]; have hc := congrArg (List.countP p) hsp
  simp only [List.countP_append, List.countP_singleton] at hc
  by_cases hp : p (w[idx]'h) = true <;> simp [hp] at hc ⊢ <;> omega

theorem nthIndex_delAt_of_false {α : Type*} {q : α → Bool} {w : List α} {idx m p : ℕ}
    (hidx : idx < w.length) (hq : q (w[idx]'hidx) = false) (h : nthIndex q w m = some p) :
    p ≠ idx ∧ nthIndex q (w.take idx ++ w.drop (idx + 1)) m =
      some (if p < idx then p else p - 1) := by
  obtain ⟨hlt, hqp, hcnt⟩ := (nthIndex_eq_some_iff q w m p).mp h
  have hne : p ≠ idx := by intro heq; subst heq; simp [hq] at hqp
  refine ⟨hne, (nthIndex_eq_some_iff q _ m _).mpr ?_⟩
  split_ifs with hp
  · have hlt' : p < (w.take idx ++ w.drop (idx + 1)).length := by
      have := length_delAt hidx; omega
    have hget : (w.take idx ++ w.drop (idx + 1))[p]'hlt' = w[p]'hlt := by
      have hg := getElem?_delAt_lt hidx hp
      rwa [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
    exact ⟨hlt', by rwa [hget], by rwa [take_delAt_le hidx hp.le]⟩
  · have hgt : idx < p := by omega
    have hlt' : p - 1 < (w.take idx ++ w.drop (idx + 1)).length := by
      have := length_delAt hidx; omega
    have hget : (w.take idx ++ w.drop (idx + 1))[p - 1]'hlt' = w[p]'hlt := by
      have hg := getElem?_delAt_ge hidx (show idx ≤ p - 1 by omega)
      rw [show p - 1 + 1 = p by omega, List.getElem?_eq_getElem hlt',
        List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
      exact hg
    have hc := countP_take_delAt_ge q hidx (show idx ≤ p - 1 by omega)
    rw [show p - 1 + 1 = p by omega, hq] at hc
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc
    exact ⟨hlt', by rwa [hget], by rw [hc, hcnt]⟩

theorem nthIndex_delAt_of_true_lt {α : Type*} {p : α → Bool} {w : List α} {idx m i : ℕ}
    (hidx : idx < w.length) (hm : m < (w.take idx).countP p) (h : nthIndex p w m = some i) :
    i < idx ∧ nthIndex p (w.take idx ++ w.drop (idx + 1)) m = some i := by
  obtain ⟨hlt, hpi, hcnt⟩ := (nthIndex_eq_some_iff p w m i).mp h
  have hi_lt : i < idx := by
    by_contra hge
    have hc := congrArg (List.countP p) (List.take_append_drop idx (w.take i))
    rw [List.take_take, min_eq_left (Nat.le_of_not_lt hge), List.countP_append] at hc; omega
  have hlt' : i < (w.take idx ++ w.drop (idx + 1)).length := by
    have := length_delAt hidx; omega
  have hget : (w.take idx ++ w.drop (idx + 1))[i]'hlt' = w[i]'hlt := by
    have hg := getElem?_delAt_lt hidx hi_lt
    rwa [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
  exact ⟨hi_lt, (nthIndex_eq_some_iff p _ m i).mpr
    ⟨hlt', by rwa [hget], by rwa [take_delAt_le hidx hi_lt.le]⟩⟩

theorem nthIndex_delAt_of_true_gt {α : Type*} {p : α → Bool} {w : List α} {k idx m i : ℕ}
    (hk : nthIndex p w k = some idx) (hkm : k < m) (h : nthIndex p w m = some i) :
    idx < i ∧ nthIndex p (w.take idx ++ w.drop (idx + 1)) (m - 1) = some (i - 1) := by
  have hlt_idx := nthIndex_lt_length hk
  have hp_idx := getElem_of_nthIndex hk
  have hlt_i := nthIndex_lt_of_lt hk h hkm
  obtain ⟨hlt, hpi, hcnt⟩ := (nthIndex_eq_some_iff p w m i).mp h
  have hlt' : i - 1 < (w.take idx ++ w.drop (idx + 1)).length := by
    have := length_delAt hlt_idx; omega
  have hget : (w.take idx ++ w.drop (idx + 1))[i - 1]'hlt' = w[i]'hlt := by
    have hg := getElem?_delAt_ge hlt_idx (show idx ≤ i - 1 by omega)
    rw [show i - 1 + 1 = i by omega, List.getElem?_eq_getElem hlt',
      List.getElem?_eq_getElem hlt, Option.some.injEq] at hg
    exact hg
  have hc := countP_take_delAt_ge p hlt_idx (show idx ≤ i - 1 by omega)
  rw [show i - 1 + 1 = i by omega, hp_idx] at hc
  simp only [↓reduceIte] at hc
  exact ⟨hlt_i, (nthIndex_eq_some_iff p _ (m - 1) (i - 1)).mpr
    ⟨hlt', by rwa [hget], by omega⟩⟩

private lemma delAt_comm_lt {α : Type*} {w : List α} {i j : ℕ} (hij : i < j)
    (hj : j < w.length) :
    (w.take j ++ w.drop (j + 1)).take i ++ (w.take j ++ w.drop (j + 1)).drop (i + 1) =
      (w.take i ++ w.drop (i + 1)).take (j - 1) ++
        (w.take i ++ w.drop (i + 1)).drop (j - 1 + 1) := by
  have hi : i < w.length := lt_trans hij hj
  have hi' : i < (w.take j ++ w.drop (j + 1)).length := by
    have := length_delAt hj; omega
  have hj' : j - 1 < (w.take i ++ w.drop (i + 1)).length := by
    have := length_delAt hi; omega
  refine List.ext_getElem? fun t ↦ ?_
  by_cases hti : t < i
  · rw [getElem?_delAt_lt hi' hti, getElem?_delAt_lt hj (lt_trans hti hij),
      getElem?_delAt_lt hj' (by omega), getElem?_delAt_lt hi hti]
  · have hle : i ≤ t := Nat.le_of_not_lt hti
    rw [getElem?_delAt_ge hi' hle]
    by_cases htj : t + 1 < j
    · rw [getElem?_delAt_lt hj htj, getElem?_delAt_lt hj' (by omega), getElem?_delAt_ge hi hle]
    · rw [getElem?_delAt_ge hj (by omega), getElem?_delAt_ge hj' (by omega),
        getElem?_delAt_ge hi (by omega)]

/-- Deleting disjoint predicates commutes. -/
theorem deleteAtNth_comm {α : Type*} {p q : α → Bool} (hdj : ∀ c, p c = true → q c = false)
    (w : List α) (m₁ m₂ : ℕ) :
    deleteAtNth p (deleteAtNth q w m₂) m₁ = deleteAtNth q (deleteAtNth p w m₁) m₂ := by
  cases hp : nthIndex p w m₁ with
  | none =>
    have hcnt : w.countP p ≤ m₁ := (nthIndex_eq_none_iff p w m₁).mp hp
    rw [deleteAtNth_of_none hp]
    cases hq : nthIndex q w m₂ with
    | none => rw [deleteAtNth_of_none hq, deleteAtNth_of_none hp]
    | some idx₂ =>
      have hcnt2 : (deleteAtNth q w m₂).countP p ≤ m₁ := by
        have := countP_deleteAtNth_of_nthIndex p hq; omega
      rw [deleteAtNth_of_none ((nthIndex_eq_none_iff p _ m₁).mpr hcnt2)]
  | some idx₁ =>
    cases hq : nthIndex q w m₂ with
    | none =>
      have hcnt : w.countP q ≤ m₂ := (nthIndex_eq_none_iff q w m₂).mp hq
      have hcnt1 : (deleteAtNth p w m₁).countP q ≤ m₂ := by
        have := countP_deleteAtNth_of_nthIndex q hp; omega
      rw [deleteAtNth_of_none hq, deleteAtNth_of_none ((nthIndex_eq_none_iff q _ m₂).mpr hcnt1)]
    | some idx₂ =>
      have h1 := nthIndex_delAt_of_false (nthIndex_lt_length hq)
        (by
          by_contra hb; have hb' := Bool.eq_true_of_not_eq_false hb
          have := hdj _ hb'; simp [getElem_of_nthIndex hq] at this) hp
      have h2 := nthIndex_delAt_of_false (nthIndex_lt_length hp)
        (hdj _ (getElem_of_nthIndex hp)) hq
      rw [deleteAtNth_of_nthIndex hq, deleteAtNth_of_nthIndex hp,
        deleteAtNth_of_nthIndex h1.2, deleteAtNth_of_nthIndex h2.2]
      rcases lt_or_gt_of_ne h1.1 with hlt | hgt
      · simp only [hlt, ↓reduceIte, show ¬idx₂ < idx₁ by omega]
        exact delAt_comm_lt hlt (nthIndex_lt_length hq)
      · simp only [show ¬idx₁ < idx₂ by omega, ↓reduceIte, hgt]
        exact (delAt_comm_lt hgt (nthIndex_lt_length hp)).symm

/-- Swapping two deletions of the same predicate when `m₁ < m₂`. -/
theorem deleteAtNth_swap_lt {α : Type*} {p : α → Bool} (w : List α) {m₁ m₂ : ℕ}
    (hm : m₁ < m₂) :
    deleteAtNth p (deleteAtNth p w m₂) m₁ = deleteAtNth p (deleteAtNth p w m₁) (m₂ - 1) := by
  cases hp2 : nthIndex p w m₂ with
  | none =>
    have hcnt2 : w.countP p ≤ m₂ := (nthIndex_eq_none_iff p w m₂).mp hp2
    rw [deleteAtNth_of_none hp2]
    cases hp1 : nthIndex p w m₁ with
    | none =>
      have hcnt1 : w.countP p ≤ m₁ := (nthIndex_eq_none_iff p w m₁).mp hp1
      rw [deleteAtNth_of_none hp1,
        deleteAtNth_of_none ((nthIndex_eq_none_iff p w (m₂ - 1)).mpr (by omega))]
    | some idx₁ =>
      have hcnt' : (deleteAtNth p w m₁).countP p ≤ m₂ - 1 := by
        have h := countP_deleteAtNth_of_nthIndex p hp1
        rw [getElem_of_nthIndex hp1] at h; simp only [↓reduceIte] at h; omega
      rw [deleteAtNth_of_none ((nthIndex_eq_none_iff p _ (m₂ - 1)).mpr hcnt')]
  | some idx₂ =>
    have hlt2 := nthIndex_lt_length hp2
    have hcnt_m1 : m₁ < w.countP p := by
      have hcnt := countP_take_of_nthIndex hp2
      have := congrArg (List.countP p) (List.take_append_drop idx₂ w)
      rw [List.countP_append] at this; omega
    cases hp1 : nthIndex p w m₁ with
    | none => exact absurd hcnt_m1 (not_lt.mpr ((nthIndex_eq_none_iff p w m₁).mp hp1))
    | some idx₁ =>
      have hlt_idx := nthIndex_lt_of_lt hp1 hp2 hm
      have htake1 : m₁ < (w.take idx₂).countP p := by
        rw [countP_take_of_nthIndex hp2]; exact hm
      have h1' := (nthIndex_delAt_of_true_lt hlt2 htake1 hp1).2
      have h2' := (nthIndex_delAt_of_true_gt hp1 hm hp2).2
      rw [deleteAtNth_of_nthIndex hp2, deleteAtNth_of_nthIndex hp1,
        deleteAtNth_of_nthIndex h1', deleteAtNth_of_nthIndex h2']
      exact delAt_comm_lt hlt_idx hlt2

/-- Inserting `a` back before the `m`-th `p` recovers `w` when the deleted `p` was followed by `p`
or was the final element of `w`. -/
theorem insertBeforeNth_deleteAtNth_of_followed {α : Type*} {p : α → Bool} {w : List α}
    {m idx : ℕ} {a : α} (h : nthIndex p w m = some idx)
    (ha : w[idx]'(nthIndex_lt_length h) = a)
    (hfol : (w[idx + 1]?).any p = true ∨ (m + 1 = w.countP p ∧ idx + 1 = w.length)) :
    insertBeforeNth p (deleteAtNth p w m) m [a] = w := by
  have hlt := nthIndex_lt_length h
  have hpw : p (w[idx]'hlt) = true := getElem_of_nthIndex h
  have hcnt := countP_take_of_nthIndex h
  rcases hfol with hany | ⟨hlast_m, hlast_len⟩
  · cases hc : w[idx + 1]? with
    | none => simp [hc] at hany
    | some b =>
      have hpb : p b = true := by simpa [hc] using hany
      have hlt' : idx < (w.take idx ++ w.drop (idx + 1)).length := by
        have := length_delAt hlt; have := (List.getElem?_eq_some_iff.mp hc).1; omega
      have hnth' : nthIndex p (deleteAtNth p w m) m = some idx := by
        rw [deleteAtNth_of_nthIndex h, nthIndex_eq_some_iff]
        refine ⟨hlt', ?_, ?_⟩
        · have hg := getElem?_delAt_ge hlt (idx := idx) (j := idx) le_rfl
          rw [hc, List.getElem?_eq_getElem hlt', Option.some.injEq] at hg
          rw [hg]; exact hpb
        · rwa [take_delAt_le hlt le_rfl]
      rw [insertBeforeNth_of_nthIndex hnth', ← ha]
      exact insertAt_deleteAtNth h
  · have hnone : nthIndex p (deleteAtNth p w m) m = none := by
      have hc := countP_deleteAtNth_of_nthIndex p h
      rw [hpw] at hc; simp only [↓reduceIte] at hc
      rw [nthIndex_eq_none_iff]; omega
    rw [insertBeforeNth_of_none hnone, deleteAtNth_of_nthIndex h,
      show idx + 1 = w.length from hlast_len, List.drop_length, List.append_nil, ← ha]
    have hsp := List.take_append_drop idx w
    rw [List.drop_eq_getElem_cons hlt, show w.drop (idx + 1) = [] by
      rw [List.drop_eq_nil_iff]; omega] at hsp
    exact hsp

/-- Inserting `a` back after the `m`-th `p` recovers `w` when the deleted `p` was at index `0`
(for `m = 0`) or immediately preceded by another `p`. -/
theorem insertAfterNth_deleteAtNth_of_preceded {α : Type*} {p : α → Bool} {w : List α}
    {m idx : ℕ} {a : α} (h : nthIndex p w m = some idx)
    (ha : w[idx]'(nthIndex_lt_length h) = a)
    (hpre : (m = 0 ∧ idx = 0) ∨ (0 < m ∧ 0 < idx ∧ (w[idx - 1]?).any p = true)) :
    insertAfterNth p (deleteAtNth p w m) m [a] = w := by
  have hlt := nthIndex_lt_length h
  have hcnt := countP_take_of_nthIndex h
  rcases hpre with ⟨rfl, rfl⟩ | ⟨hmpos, hidxpos, hany⟩
  · rw [deleteAtNth_of_nthIndex h, insertAfterNth_zero, List.take_zero, List.nil_append,
      ← ha, List.singleton_append, ← List.drop_eq_getElem_cons hlt, List.drop_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    have hlt1 : idx - 1 < w.length := by omega
    have hpm1 : p (w[idx - 1]'hlt1) = true := by
      rwa [List.getElem?_eq_getElem hlt1, Option.any_some] at hany
    have hcnt1 : (w.take (idx - 1)).countP p = k := by
      have hsp := congrArg (List.countP p) (List.take_add_one (i := idx - 1) (l := w))
      rw [show idx - 1 + 1 = idx by omega, List.getElem?_eq_getElem hlt1, Option.toList_some,
        List.countP_append, List.countP_singleton, hpm1, hcnt] at hsp
      simp only [↓reduceIte] at hsp; omega
    have hlt' : idx - 1 < (w.take idx ++ w.drop (idx + 1)).length := by
      have := length_delAt hlt; omega
    have hnth' : nthIndex p (deleteAtNth p w (k + 1)) k = some (idx - 1) := by
      rw [deleteAtNth_of_nthIndex h, nthIndex_eq_some_iff]
      refine ⟨hlt', ?_, ?_⟩
      · have hg := getElem?_delAt_lt hlt (show idx - 1 < idx by omega)
        rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt1, Option.some.injEq] at hg
        rwa [hg]
      · rwa [take_delAt_le hlt (by omega)]
    rw [insertAfterNth_succ_of_nthIndex hnth', show idx - 1 + 1 = idx by omega, ← ha]
    exact insertAt_deleteAtNth h

/-- Erasing both stars from a two-star word and re-inserting them at `starIndices w` recovers
`w`. -/
theorem insertAt_insertAt_eraseStars_eq {w : List StarMotzkinStep} {k₁ k₂ : ℕ}
    (hstar : w.count .star = 2) (hsi : starIndices w = [k₁, k₂]) :
    insertAt (insertAt ((eraseStars w).map motzkinStepToStar) k₁ [.star]) k₂ [.star] = w := by
  have hpw := pairwise_lt_starIndices w; rw [hsi] at hpw
  have hk12 : k₁ < k₂ := by simpa using (List.pairwise_cons.mp hpw).1
  have hm2 : w[k₂]? = some .star := (mem_starIndices_iff w k₂).mp (by simp [hsi])
  have hk2 : k₂ < w.length := (List.getElem?_eq_some_iff.mp hm2).1
  have hn0 : nthIndex (· == .star) w 0 = some k₁ := by
    rw [nthIndex_star_eq_starIndices, hsi]; rfl
  have hn1 : nthIndex (· == .star) w 1 = some k₂ := by
    rw [nthIndex_star_eq_starIndices, hsi]; rfl
  let w₁ := deleteAtNth (· == .star) w 1
  let w₂ := deleteAtNth (· == .star) w₁ 0
  have hn0' : nthIndex (· == .star) w₁ 0 = some k₁ := by
    dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hn1]
    exact (nthIndex_delAt_of_true_lt hk2 (by rw [countP_take_of_nthIndex hn1]; omega) hn0).2
  have hst1 : w₁[k₁]'(nthIndex_lt_length hn0') = .star := by
    simpa using getElem_of_nthIndex hn0'
  have hst2 : w[k₂]'(nthIndex_lt_length hn1) = .star := by
    simpa using getElem_of_nthIndex hn1
  have hc : w₂.count .star = 0 := by
    have h1 := count_deleteAtNth_of_nthIndex .star hn1
    have h0 := count_deleteAtNth_of_nthIndex .star hn0'
    change w₁.count .star + _ = w.count .star at h1
    change w₂.count .star + _ = w₁.count .star at h0
    rw [hst1] at h0; rw [hst2] at h1
    simp only [beq_self_eq_true, ↓reduceIte] at h0 h1; omega
  have hw2_eq : w₂ = (eraseStars w).map motzkinStepToStar := by
    have he := (map_motzkinStepToStar_eraseStars_of_count_star_zero hc).1
    have hes : eraseStars w₂ = eraseStars w := by
      dsimp only [w₂, w₁]; rw [eraseStars_deleteAtNth_star, eraseStars_deleteAtNth_star]
    rw [hes] at he; exact he.symm
  rw [← hw2_eq, show insertAt w₂ k₁ [.star] = w₁ from by
    rw [← hst1]; exact insertAt_deleteAtNth hn0', ← hst2]
  exact insertAt_deleteAtNth hn1

/-! ###Insertion/deletion positions and matched `(u, d)` pairs -/

/-- Insertion index used by `insertBeforeNth p w m`. -/
def posBeforeNth {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) : ℕ :=
  match nthIndex p w m with | some idx => idx | none => w.length

theorem posBeforeNth_def {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) :
    posBeforeNth p w m = match nthIndex p w m with | some idx => idx | none => w.length := by
  unfold posBeforeNth; rfl

theorem insertBeforeNth_eq_insertAt {α : Type*} (p : α → Bool) (w : List α) (m : ℕ)
    (ins : List α) : insertBeforeNth p w m ins = insertAt w (posBeforeNth p w m) ins := by
  unfold posBeforeNth; cases h : nthIndex p w m <;> dsimp only
  · rw [insertBeforeNth_of_none h, insertAt_of_length_le le_rfl]
  · exact insertBeforeNth_of_nthIndex h

theorem posBeforeNth_le_length {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) :
    posBeforeNth p w m ≤ w.length := by
  unfold posBeforeNth; cases h : nthIndex p w m <;> dsimp only
  · exact le_rfl
  · exact (nthIndex_lt_length h).le

theorem countP_take_posBeforeNth {α : Type*} {p : α → Bool} {w : List α} {m : ℕ}
    (hm : m ≤ w.countP p) : (w.take (posBeforeNth p w m)).countP p = m := by
  unfold posBeforeNth; cases h : nthIndex p w m <;> dsimp only
  · have := (nthIndex_eq_none_iff p w m).mp h; rw [List.take_length]; omega
  · exact countP_take_of_nthIndex h

theorem le_posBeforeNth {α : Type*} {p : α → Bool} {w : List α} {k m : ℕ}
    (hk : k ≤ w.length) (hcnt : (w.take k).countP p ≤ m) : k ≤ posBeforeNth p w m := by
  unfold posBeforeNth; cases h : nthIndex p w m <;> dsimp only
  · exact hk
  · rename_i idx
    by_contra hlt
    have h1 := countP_take_mono p w (show idx + 1 ≤ k by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length h), Option.toList_some,
      List.countP_append, List.countP_singleton, countP_take_of_nthIndex h,
      getElem_of_nthIndex h] at h1
    simp only [↓reduceIte] at h1; omega

theorem posBeforeNth_lt {α : Type*} {p : α → Bool} {w : List α} {k m : ℕ}
    (hm : m < (w.take k).countP p) : posBeforeNth p w m < k := by
  unfold posBeforeNth; cases h : nthIndex p w m <;> dsimp only
  · have h1 := (nthIndex_eq_none_iff p w m).mp h
    have h2 := congrArg (List.countP p) (List.take_append_drop k w)
    rw [List.countP_append] at h2; omega
  · rename_i idx
    by_contra hge
    have h1 := countP_take_mono p w (Nat.le_of_not_lt hge)
    rw [countP_take_of_nthIndex h] at h1; omega

theorem posBeforeNth_followed_or_last {α : Type*} {p : α → Bool} {w : List α} {m : ℕ} (a : α)
    (hm : m ≤ w.countP p) :
    let idx := posBeforeNth p w m
    let w' := insertAt w idx [a]
    idx < w'.length ∧ w'[idx]? = some a ∧
      (w'[idx + 1]? = w[idx]? ∧ ((w[idx]?).any p = true ∨ (m = w.countP p ∧ idx = w.length))) := by
  dsimp only
  have hle := posBeforeNth_le_length p w m
  have hlt : posBeforeNth p w m < (insertAt w (posBeforeNth p w m) [a]).length := by
    rw [length_insertAt]; simp; omega
  have h0 := getElem?_insertAt_singleton_eq (a := a) hle
  have h1 := getElem?_insertAt_add (w := w) (ins := [a]) hle (j := 0)
  simp only [List.length_singleton, add_zero] at h1
  refine ⟨hlt, h0, h1, ?_⟩
  unfold posBeforeNth; cases h : nthIndex p w m <;> dsimp only
  · have := (nthIndex_eq_none_iff p w m).mp h
    exact Or.inr ⟨by omega, rfl⟩
  · exact Or.inl (by rw [List.getElem?_eq_getElem (nthIndex_lt_length h)]; simpa using
      getElem_of_nthIndex h)

/-- Insertion index used by `insertAfterNth p w m`. -/
def posAfterNth {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | k + 1 => match nthIndex p w k with | some idx => idx + 1 | none => w.length

theorem posAfterNth_def {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) :
    posAfterNth p w m =
      match m with
      | 0 => 0
      | k + 1 => match nthIndex p w k with | some idx => idx + 1 | none => w.length := by
  unfold posAfterNth; rfl

theorem insertAfterNth_eq_insertAt {α : Type*} (p : α → Bool) (w : List α) (m : ℕ)
    (ins : List α) : insertAfterNth p w m ins = insertAt w (posAfterNth p w m) ins := by
  unfold posAfterNth; cases m with
  | zero => dsimp only; rw [insertAfterNth_zero, insertAt_zero]
  | succ k =>
    dsimp only; cases h : nthIndex p w k with
    | none => dsimp only; rw [insertAfterNth_succ_of_none h, insertAt_of_length_le le_rfl]
    | some idx => dsimp only; exact insertAfterNth_succ_of_nthIndex h

theorem posAfterNth_le_length {α : Type*} (p : α → Bool) (w : List α) (m : ℕ) :
    posAfterNth p w m ≤ w.length := by
  unfold posAfterNth; cases m with
  | zero => exact Nat.zero_le _
  | succ k =>
    dsimp only; cases h : nthIndex p w k with
    | none => dsimp only; exact le_rfl
    | some idx => dsimp only; exact nthIndex_lt_length h

theorem countP_take_posAfterNth {α : Type*} {p : α → Bool} {w : List α} {m : ℕ}
    (hm : m ≤ w.countP p) : (w.take (posAfterNth p w m)).countP p = m := by
  unfold posAfterNth; cases m with
  | zero => simp
  | succ k =>
    dsimp only; cases h : nthIndex p w k with
    | none => exact absurd ((nthIndex_eq_none_iff p w k).mp h) (by omega)
    | some idx =>
      dsimp only
      rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length h),
        Option.toList_some, List.countP_append, List.countP_singleton,
        countP_take_of_nthIndex h, getElem_of_nthIndex h]; simp

theorem posAfterNth_le {α : Type*} {p : α → Bool} {w : List α} {k m : ℕ}
    (hcnt : m ≤ (w.take k).countP p) : posAfterNth p w m ≤ k := by
  unfold posAfterNth; cases m with
  | zero => exact Nat.zero_le _
  | succ r =>
    dsimp only; cases h : nthIndex p w r with
    | none =>
      dsimp only
      have h1 := (nthIndex_eq_none_iff p w r).mp h
      have h2 := congrArg (List.countP p) (List.take_append_drop k w)
      rw [List.countP_append] at h2; omega
    | some idx =>
      dsimp only
      by_contra hgt
      have h1 := countP_take_mono p w (show k ≤ idx by omega)
      rw [countP_take_of_nthIndex h] at h1; omega

theorem lt_posAfterNth {α : Type*} {p : α → Bool} {w : List α} {k m : ℕ}
    (hm : m ≤ w.countP p) (hcnt : (w.take k).countP p < m) : k < posAfterNth p w m := by
  unfold posAfterNth; cases m with
  | zero => omega
  | succ r =>
    dsimp only; cases h : nthIndex p w r with
    | none => exact absurd ((nthIndex_eq_none_iff p w r).mp h) (by omega)
    | some idx =>
      dsimp only
      by_contra hle
      have h1 := countP_take_mono p w (show idx + 1 ≤ k by omega)
      rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length h),
        Option.toList_some, List.countP_append, List.countP_singleton,
        countP_take_of_nthIndex h, getElem_of_nthIndex h] at h1
      simp only [↓reduceIte] at h1; omega

theorem posAfterNth_preceded_or_zero {α : Type*} {p : α → Bool} {w : List α} {m : ℕ} (a : α)
    (hm : m ≤ w.countP p) :
    let idx := posAfterNth p w m
    let w' := insertAt w idx [a]
    idx < w'.length ∧ w'[idx]? = some a ∧
      ((m = 0 ∧ idx = 0) ∨ (0 < m ∧ 0 < idx ∧ (w'[idx - 1]?).any p = true)) := by
  dsimp only
  have hle := posAfterNth_le_length p w m
  have hlt : posAfterNth p w m < (insertAt w (posAfterNth p w m) [a]).length := by
    rw [length_insertAt]; simp; omega
  refine ⟨hlt, getElem?_insertAt_singleton_eq hle, ?_⟩
  unfold posAfterNth; cases m with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ k =>
    dsimp only; cases h : nthIndex p w k with
    | none => exact absurd ((nthIndex_eq_none_iff p w k).mp h) (by omega)
    | some idx =>
      dsimp only
      refine Or.inr ⟨Nat.succ_pos _, Nat.succ_pos _, ?_⟩
      rw [Nat.add_sub_cancel, getElem?_insertAt_lt (nthIndex_lt_length h) (Nat.lt_succ_self _),
        List.getElem?_eq_getElem (nthIndex_lt_length h)]
      simpa using getElem_of_nthIndex h

theorem isStarMotzkinList_insertAt_up_down {u : List StarMotzkinStep} {pu pd : ℕ}
    (hu : IsStarMotzkinList u) (hp : pu ≤ pd) (hpd : pd ≤ u.length) :
    IsStarMotzkinList (insertAt (insertAt u pd [.down]) pu [.up]) := by
  let a := u.take pu
  let b := (u.drop pu).take (pd - pu)
  let c := u.drop pd
  have hu_eq : u = a ++ b ++ c := by
    dsimp only [a, b, c]
    rw [List.append_assoc,
      show u.drop pd = (u.drop pu).drop (pd - pu) by
        rw [List.drop_drop, show pu + (pd - pu) = pd by omega],
      List.take_append_drop, List.take_append_drop]
  have ha_len : a.length = pu := List.length_take_of_le (le_trans hp hpd)
  have hab_len : (a ++ b).length = pd := by
    rw [List.length_append, ha_len, List.length_take_of_le (by rw [List.length_drop]; omega)]
    omega
  have h1 : insertAt u pd [.down] = a ++ b ++ [.down] ++ c := by
    conv_lhs => rw [hu_eq]
    rw [insertAt_def, List.take_left' hab_len, List.drop_left' hab_len]
  have h2 : insertAt (insertAt u pd [.down]) pu [.up] =
      a ++ [.up] ++ b ++ [.down] ++ c := by
    rw [h1, show a ++ b ++ [StarMotzkinStep.down] ++ c =
      a ++ (b ++ [.down] ++ c) by simp [List.append_assoc],
      insertAt_def, List.take_left' ha_len, List.drop_left' ha_len]
    simp [List.append_assoc]
  rw [h2]; exact isStarMotzkinList_insert_up_down (hu_eq ▸ hu)

theorem isStarMotzkinList_insertUpDown {u : List StarMotzkinStep} {k xb yb : ℕ}
    (hu : IsStarMotzkinList u) (hk : k ≤ u.length)
    (hyb : yb ≤ (u.take k).count .up) (hxb : (u.take k).count .down ≤ xb) :
    IsStarMotzkinList
      (insertAfterNth (· == .up) (insertBeforeNth (· == .down) u xb [.down]) yb [.up]) := by
  rw [insertBeforeNth_eq_insertAt, insertAfterNth_eq_insertAt]
  set pd := posBeforeNth (· == .down) u xb
  have hpd_le : pd ≤ u.length := posBeforeNth_le_length _ u xb
  have hk_pd : k ≤ pd := le_posBeforeNth hk (by rwa [← List.count_eq_countP])
  let w₁ := insertAt u pd [.down]
  have hw1_u : yb ≤ (w₁.take k).countP (· == .up) := by
    rw [← List.count_eq_countP, take_insertAt_le hpd_le hk_pd]; exact hyb
  have hpu_k : posAfterNth (· == .up) w₁ yb ≤ k := posAfterNth_le hw1_u
  exact isStarMotzkinList_insertAt_up_down hu (le_trans hpu_k hk_pd) hpd_le

theorem isStarMotzkinList_deleteUpDown {w : List StarMotzkinStep} {mu md iu id : ℕ}
    (hw : IsStarMotzkinList w)
    (hu : nthIndex (· == .up) w mu = some iu)
    (hd : nthIndex (· == .down) w md = some id)
    (hlt : iu < id)
    (hpos : ∀ k, iu < k → k ≤ id → (w.take k).count .down < (w.take k).count .up) :
    IsStarMotzkinList (deleteAtNth (· == .down) (deleteAtNth (· == .up) w mu) md) := by
  have hlt_u := nthIndex_lt_length hu
  have hlt_d := nthIndex_lt_length hd
  have hel_u : w[iu]'hlt_u = .up := by simpa using getElem_of_nthIndex hu
  have hel_d : w[id]'hlt_d = .down := by simpa using getElem_of_nthIndex hd
  let a := w.take iu
  let b := (w.drop (iu + 1)).take (id - iu - 1)
  let c := w.drop (id + 1)
  have ha_len : a.length = iu := List.length_take_of_le hlt_u.le
  have hdrop_len : id - iu - 1 < (w.drop (iu + 1)).length := by rw [List.length_drop]; omega
  have hb_len : b.length = id - iu - 1 := List.length_take_of_le hdrop_len.le
  have hdrop_u : w.drop (iu + 1) = b ++ [.down] ++ c := by
    have hsp := List.take_append_drop (id - iu - 1) (w.drop (iu + 1))
    have hget? : (w.drop (iu + 1))[id - iu - 1]? = some .down := by
      rw [List.getElem?_drop, show iu + 1 + (id - iu - 1) = id by omega,
        List.getElem?_eq_getElem hlt_d, hel_d]
    have hget : (w.drop (iu + 1))[id - iu - 1]'hdrop_len = .down :=
      Option.some.inj ((List.getElem?_eq_getElem hdrop_len).symm.trans hget?)
    rw [List.drop_eq_getElem_cons hdrop_len, hget, List.drop_drop,
      show iu + 1 + (id - iu - 1 + 1) = id + 1 by omega] at hsp
    simpa [b, c, List.append_assoc] using hsp.symm
  have hw_eq : w = a ++ [.up] ++ b ++ [.down] ++ c := by
    calc w = a ++ [w[iu]'hlt_u] ++ w.drop (iu + 1) := eq_take_getElem_drop_of_nthIndex hu
      _ = a ++ [.up] ++ b ++ [.down] ++ c := by
        rw [hel_u, hdrop_u]; simp [List.append_assoc]
  have hdel_u : deleteAtNth (· == .up) w mu = a ++ b ++ [.down] ++ c := by
    rw [deleteAtNth_of_nthIndex hu, hdrop_u]; simp [a, List.append_assoc]
  have hd' : nthIndex (· == .down) (deleteAtNth (· == .up) w mu) md = some (id - 1) := by
    rw [deleteAtNth_of_nthIndex hu]
    have h := (nthIndex_delAt_of_false hlt_u (by simp [hel_u]) hd).2
    simpa [show ¬id < iu by omega] using h
  have hdel_ud : deleteAtNth (· == .down) (deleteAtNth (· == .up) w mu) md = a ++ b ++ c := by
    have hab_len : (a ++ b).length = id - 1 := by rw [List.length_append, ha_len, hb_len]; omega
    have hgrp : a ++ b ++ [StarMotzkinStep.down] ++ c = (a ++ b) ++ ([.down] ++ c) := by
      simp [List.append_assoc]
    rw [deleteAtNth_of_nthIndex hd', hdel_u, hgrp, ← hab_len, List.take_left, List.drop_append,
      List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    simp
  rw [hdel_ud]
  refine isStarMotzkinList_remove_up_down (hw_eq ▸ hw) fun k hk ↦ ?_
  have htk : w.take (iu + 1 + k) = a ++ [.up] ++ b.take k := by
    conv_lhs => rw [hw_eq]
    rw [show a ++ [StarMotzkinStep.up] ++ b ++ [StarMotzkinStep.down] ++ c =
      (a ++ [.up]) ++ (b ++ ([.down] ++ c)) by simp [List.append_assoc],
      List.take_append, List.take_of_length_le (by simp [ha_len]),
      show iu + 1 + k - (a ++ [StarMotzkinStep.up]).length = k by
        simp only [List.length_append, List.length_singleton, ha_len]; omega,
      List.take_append_of_le_length hk]
  have hstrict := hpos (iu + 1 + k) (by omega) (by omega)
  rw [htk, List.count_append, List.count_append, List.count_append, List.count_append] at hstrict
  have hu1 : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
  have hd0 : ([StarMotzkinStep.up] : List StarMotzkinStep).count .down = 0 := by decide
  rw [hu1, hd0] at hstrict; omega

theorem starIndices_insertAt_insertAt_star {m : List StarMotzkinStep} {j₁ j₂ : ℕ}
    (hm : m.count .star = 0) (hj12 : j₁ < j₂) (hj2 : j₂ ≤ m.length + 1) :
    starIndices (insertAt (insertAt m j₁ [.star]) j₂ [.star]) = [j₁, j₂] := by
  have hj1 : j₁ ≤ m.length := by omega
  let u₀ := insertAt m j₁ [.star]
  have hu0_len : u₀.length = m.length + 1 := by simp [u₀]
  have hj2' : j₂ ≤ u₀.length := hu0_len ▸ hj2
  have hu0_si : starIndices u₀ = [j₁] := by
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp) fun x ↦ ?_
    rw [mem_starIndices_iff, List.mem_singleton]
    rcases lt_trichotomy x j₁ with hlt | rfl | hgt
    · rw [getElem?_insertAt_lt hj1 hlt]
      exact ⟨fun hx ↦ absurd (List.count_pos_iff.mpr (List.mem_of_getElem? hx)) (by omega),
        fun h ↦ by omega⟩
    · simp [u₀, getElem?_insertAt_singleton_eq hj1]
    · obtain ⟨r, rfl⟩ : ∃ r, x = j₁ + 1 + r := ⟨x - j₁ - 1, by omega⟩
      have hg := getElem?_insertAt_add (w := m) (ins := [.star]) hj1 (j := r)
      simp only [List.length_singleton] at hg; rw [hg]
      exact ⟨fun hx ↦ absurd (List.count_pos_iff.mpr (List.mem_of_getElem? hx)) (by omega),
        fun h ↦ by omega⟩
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp [hj12]) fun x ↦ ?_
  rw [mem_starIndices_iff]
  rcases lt_trichotomy x j₂ with hlt | rfl | hgt
  · rw [getElem?_insertAt_lt hj2' hlt, ← mem_starIndices_iff, hu0_si]
    simp [show x ≠ j₂ by omega]
  · simp [u₀, getElem?_insertAt_singleton_eq hj2']
  · obtain ⟨r, rfl⟩ : ∃ r, x = j₂ + 1 + r := ⟨x - j₂ - 1, by omega⟩
    have hg := getElem?_insertAt_add (w := u₀) (ins := [.star]) hj2' (j := r)
    simp only [List.length_singleton] at hg
    rw [hg, ← mem_starIndices_iff, hu0_si]; simp; omega

theorem followed_or_last_insertAt_le {α : Type*} {u : List α} {idx p : ℕ} {a c : α}
    (hp : p ≤ idx) (hlt : idx < u.length) (hget : u[idx]? = some a)
    (hfol : u[idx + 1]? = some a ∨ idx + 1 = u.length) :
    idx + 1 < (insertAt u p [c]).length ∧
      (insertAt u p [c])[idx + 1]? = some a ∧
      ((insertAt u p [c])[idx + 2]? = some a ∨ idx + 2 = (insertAt u p [c]).length) := by
  have hp_le : p ≤ u.length := le_trans hp hlt.le
  have hlen : (insertAt u p [c]).length = u.length + 1 := by simp
  have hg1 := getElem?_insertAt_add (w := u) (ins := [c]) hp_le (j := idx - p)
  simp only [List.length_singleton, show p + 1 + (idx - p) = idx + 1 by omega,
    show p + (idx - p) = idx by omega] at hg1
  refine ⟨by omega, hg1.trans hget, ?_⟩
  rcases hfol with hnext | hlast
  · have hg2 := getElem?_insertAt_add (w := u) (ins := [c]) hp_le (j := idx + 1 - p)
    simp only [List.length_singleton, show p + 1 + (idx + 1 - p) = idx + 2 by omega,
      show p + (idx + 1 - p) = idx + 1 by omega] at hg2
    exact Or.inl (hg2.trans hnext)
  · exact Or.inr (by omega)

theorem preceded_or_zero_insertAt_le {α : Type*} {u : List α} {idx p : ℕ} {a : α}
    (hp : p ≤ idx) (hlt : idx < u.length) (hget : u[idx]? = some a)
    (hpre : idx = 0 ∨ (0 < idx ∧ u[idx - 1]? = some a))
    (hnot_mid : ∀ c : α, c ≠ a → p = idx → False) (c : α) :
    idx + 1 < (insertAt u p [c]).length ∧
      (insertAt u p [c])[idx + 1]? = some a ∧
      (insertAt u p [c])[idx]? = some a := by
  have hp_le : p ≤ u.length := le_trans hp hlt.le
  have hlen : (insertAt u p [c]).length = u.length + 1 := by simp
  have hg1 := getElem?_insertAt_add (w := u) (ins := [c]) hp_le (j := idx - p)
  simp only [List.length_singleton, show p + 1 + (idx - p) = idx + 1 by omega,
    show p + (idx - p) = idx by omega] at hg1
  refine ⟨by omega, hg1.trans hget, ?_⟩
  by_cases hpeq : p = idx
  · subst hpeq
    by_cases hca : c = a
    · subst hca; exact getElem?_insertAt_singleton_eq hp_le
    · exact False.elim (hnot_mid c hca rfl)
  · have hplt : p < idx := by omega
    rcases hpre with rfl | ⟨_, hprev⟩
    · omega
    · have hg0 := getElem?_insertAt_add (w := u) (ins := [c]) hp_le (j := idx - 1 - p)
      simp only [List.length_singleton, show p + 1 + (idx - 1 - p) = idx by omega,
        show p + (idx - 1 - p) = idx - 1 by omega] at hg0
      exact hg0.trans hprev

end Papers.arxiv_2205_09686
