module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony V. Petyuk, "On
   word-representability of simplified de Bruijn graphs", arXiv:2210.14762,
   https://arxiv.org/abs/2210.14762. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14762.Defs
public import Papers.arxiv_2210_14762.SemiTransitive

/-!
# Section 2: Word-Representability of Binary Simplified de Bruijn Graphs `S(n, 2)`

This module formalizes Section 2 of Petyuk, *On word-representability of simplified de Bruijn
graphs* (arXiv:2210.14762). Every binary vertex `u ∈ DeBruijnVertex (Fin 2) n` (`n ≥ 1`) is
colored Red (`0`), Blue (`1`), or Green (`2`) according to the parity of its maximal trailing
constant run and its final letter:

- Red (`0`): even trailing run length (words ending in $\bar{x} x^{2k}$ or $x^{2k}$);
- Blue (`1`): odd trailing run length ending in `0` (words ending in $1 0^{2k+1}$ or $0^{2k+1}$);
- Green (`2`): odd trailing run length ending in `1` (words ending in $0 1^{2k+1}$ or $1^{2k+1}$).

This yields a proper 3-coloring of `S(n, 2)`, and hence word-representability of `S(n, 2)` for
every `n ≥ 1` by Theorem 2 (`theorem_threeColorable_wordRepresentable`).
-/

namespace Papers.arxiv_2210_14762

public section

/-- The length of the maximal suffix of identical letters in a nonempty binary word. -/
def trailingRunLength (w : List (Fin 2)) (hw : w ≠ []) : ℕ :=
  (w.reverse.takeWhile (fun c ↦ c == w.getLast hw)).length

/-- The paper's Red/Blue/Green coloring of nonempty binary words (`0` = Red, `1` = Blue,
`2` = Green). -/
def binaryWordColor (w : List (Fin 2)) (hw : w ≠ []) : Fin 3 :=
  if trailingRunLength w hw % 2 = 0 then
    0
  else if w.getLast hw = 0 then
    1
  else
    2

/-- Helper: if `l` contains an element failing `p`, then `takeWhile p (l ++ r) = takeWhile p l`. -/
private lemma takeWhile_append_of_exists_false {α : Type*} (p : α → Bool) (l r : List α)
    (h : ∃ c ∈ l, p c = false) :
    (l ++ r).takeWhile p = l.takeWhile p := by
  induction l with
  | nil =>
    obtain ⟨_, hc, _⟩ := h
    simp at hc
  | cons a xs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    cases hpa : p a with
    | false => rfl
    | true =>
      obtain ⟨c, hc, hpc⟩ := h
      rcases List.mem_cons.mp hc with rfl | hxs
      · rw [hpa] at hpc
        cases hpc
      · rw [ih ⟨c, hxs, hpc⟩]

/-- Helper: if every element of `l` satisfies `p` and `p a = false`, then
`(l ++ [a]).takeWhile p = l`. -/
private lemma takeWhile_append_singleton_of_all_true {α : Type*} (p : α → Bool) (l : List α)
    (a : α) (hall : ∀ c ∈ l, p c = true) (ha : p a = false) :
    (l ++ [a]).takeWhile p = l := by
  induction l with
  | nil => simp [ha]
  | cons x xs ih =>
    have hx : p x = true := hall x (List.mem_cons_self ..)
    simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
    rw [ih (fun c hc ↦ hall c (List.mem_cons_of_mem _ hc))]

/-- Helper: if every element of `l` equals `b`, then `l.takeWhile (· == b) = l`. -/
private lemma takeWhile_beq_of_all_eq {α : Type*} [DecidableEq α] (l : List α) (b : α)
    (hall : ∀ c ∈ l, c = b) :
    l.takeWhile (fun c ↦ c == b) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = b := hall x (List.mem_cons_self ..)
    simp only [List.takeWhile_cons, hx, beq_self_eq_true, ↓reduceIte]
    rw [ih (fun c hc ↦ hall c (List.mem_cons_of_mem _ hc))]

/-- Helper: if every element of `x` equals `b`, then `b :: x = x ++ [b]`. -/
private lemma cons_eq_append_singleton_of_all_eq {α : Type*} (x : List α) (b : α)
    (hall : ∀ c ∈ x, c = b) :
    b :: x = x ++ [b] := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    have ha : a = b := hall a (List.mem_cons_self ..)
    subst ha
    simp only [List.cons_append, List.cons.injEq, true_and]
    exact ih (fun c hc ↦ hall c (List.mem_cons_of_mem _ hc))

/-- Along any non-loop directed edge `u → v` in the binary de Bruijn digraph `B(n, 2)` (`n ≥ 1`),
`u` and `v` receive distinct colors under `binaryWordColor`. -/
private lemma binaryWordColor_ne_of_deBruijnAdj {n : ℕ} (hn : 1 ≤ n)
    {u v : DeBruijnVertex (Fin 2) n} (hne : u ≠ v) (hadj : DeBruijnAdj u v) :
    binaryWordColor u.val
      (by intro h; have := u.length_val; rw [h] at this; simp at this; omega) ≠
    binaryWordColor v.val
      (by intro h; have := v.length_val; rw [h] at this; simp at this; omega) := by
  have hu_ne : u.val ≠ [] := by
    intro h; have := u.length_val; rw [h] at this; simp at this; omega
  have hv_ne : v.val ≠ [] := by
    intro h; have := v.length_val; rw [h] at this; simp at this; omega
  rw [deBruijnAdj_iff] at hadj
  obtain ⟨x, a, b, hu, hv⟩ := hadj
  have hlast_v : v.val.getLast hv_ne = b := by
    simp [hv]
  by_cases hsame : u.val.getLast hu_ne = b
  · -- Case 1: u and v end in the same letter b.
    -- Then trailingRunLength v = trailingRunLength u + 1, so parities differ.
    have hx_ne : x ≠ [] := by
      intro hx
      subst hx
      have hab : a = b := by simpa [hu] using hsame
      apply hne
      apply DeBruijnVertex.ext
      rw [hu, hv, hab]
      rfl
    have hrun : trailingRunLength v.val hv_ne = trailingRunLength u.val hu_ne + 1 := by
      unfold trailingRunLength
      rw [hlast_v, hsame, hu, hv]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      by_cases hall : ∀ c ∈ x.reverse, c = b
      · have hab : a ≠ b := by
          intro hab
          subst hab
          apply hne
          apply DeBruijnVertex.ext
          rw [hu, hv]
          exact cons_eq_append_singleton_of_all_eq x a fun c hc ↦
            hall c (List.mem_reverse.mpr hc)
        rw [takeWhile_beq_of_all_eq x.reverse b hall,
          takeWhile_append_singleton_of_all_true (fun c ↦ c == b) x.reverse a
            (fun c hc ↦ by simp [hall c hc]) (beq_false_of_ne hab)]
      · push Not at hall
        obtain ⟨c, hc, hcb⟩ := hall
        rw [takeWhile_append_of_exists_false (fun c ↦ c == b) x.reverse [a]
          ⟨c, hc, beq_false_of_ne hcb⟩]
    unfold binaryWordColor
    by_cases hpar : trailingRunLength u.val hu_ne % 2 = 0
    · have hpar' : trailingRunLength v.val hv_ne % 2 ≠ 0 := by omega
      simp only [hpar, hpar', ↓reduceIte]
      split_ifs <;> decide
    · have hpar' : trailingRunLength v.val hv_ne % 2 = 0 := by omega
      simp only [hpar, hpar', ↓reduceIte]
      split_ifs <;> decide
  · -- Case 2: u and v end in different letters.
    -- Then v ends in a single copy of b (or n = 1), so trailingRunLength v = 1 (odd).
    have hrun_v : trailingRunLength v.val hv_ne = 1 := by
      unfold trailingRunLength
      rw [hlast_v, hv]
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.takeWhile_cons, beq_self_eq_true, ↓reduceIte]
      cases hx : x.reverse with
      | nil => rfl
      | cons y ys =>
        have hy : y = u.val.getLast hu_ne := by
          have hx_ne : x ≠ [] := by
            intro h; rw [h] at hx; simp at hx
          have hlast_u : u.val.getLast hu_ne = x.getLast hx_ne := by
            simp [hu, List.getLast_cons hx_ne]
          rw [hlast_u]
          have hrev_ne : x.reverse ≠ [] := by simp [hx]
          have hhead : x.reverse.head hrev_ne = x.getLast hx_ne := List.head_reverse hrev_ne
          simpa [hx] using hhead
        have hyb : (y == b) = false := beq_false_of_ne (hy ▸ hsame)
        simp [hyb]
    unfold binaryWordColor
    rw [hrun_v, hlast_v]
    by_cases hpar : trailingRunLength u.val hu_ne % 2 = 0
    · simp only [hpar, ↓reduceIte, Nat.one_mod, one_ne_zero]
      split_ifs <;> decide
    · simp only [hpar, ↓reduceIte, Nat.one_mod, one_ne_zero]
      fin_cases b
      · have hu1 : u.val.getLast hu_ne = 1 := by
          have hlt := (u.val.getLast hu_ne).2
          have hne0 : u.val.getLast hu_ne ≠ 0 := hsame
          omega
        simp [hu1]
      · have hu0 : u.val.getLast hu_ne = 0 := by
          have hlt := (u.val.getLast hu_ne).2
          have hne1 : u.val.getLast hu_ne ≠ 1 := hsame
          omega
        simp [hu0]

/-- Explicit proper 3-coloring of the binary simplified de Bruijn graph $S(n, 2)$ for `n ≥ 1`
(Section 2). -/
def binaryColoring (n : ℕ) (hn : 1 ≤ n) :
    (simplifiedDeBruijnGraph n 2).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun u ↦ binaryWordColor u.val (by
      intro h; have := u.length_val; rw [h] at this; simp at this; omega))
    (by
      intro u v huv
      rw [deBruijnGraph_adj] at huv
      rcases huv with ⟨hne, hadj | hadj⟩
      · exact binaryWordColor_ne_of_deBruijnAdj hn hne hadj
      · exact (binaryWordColor_ne_of_deBruijnAdj hn hne.symm hadj).symm)

/-- The binary simplified de Bruijn graph $S(n, 2)$ is 3-colorable for every `n ≥ 1`
(Section 2). -/
theorem theorem_binary_threeColorable {n : ℕ} (hn : 1 ≤ n) :
    (simplifiedDeBruijnGraph n 2).Colorable 3 :=
  ⟨binaryColoring n hn⟩

/-- **Theorem 3** (Section 2): the binary simplified de Bruijn graph $S(n, 2)$ is
word-representable for any `n ≥ 1`. -/
theorem theorem_binary_wordRepresentable {n : ℕ} (hn : 1 ≤ n) :
    (simplifiedDeBruijnGraph n 2).IsWordRepresentable :=
  theorem_threeColorable_wordRepresentable (theorem_binary_threeColorable hn)

end

end Papers.arxiv_2210_14762
