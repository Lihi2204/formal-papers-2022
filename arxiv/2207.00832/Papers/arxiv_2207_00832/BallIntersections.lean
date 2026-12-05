module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.Defs
public import Papers.arxiv_2207_00832.SubstitutionAndBalls

import Mathlib.Tactic.FinCases

/-!
# Error-Ball Structural Helpers and Confusability Examples

Formalizes the Section 2.2 Type-A and Type-B confusability examples (`main.tex:304-308`),
symmetry and Hamming-distance characterizations of confusable pairs, and the sharp structural
characterizations of single-deletion and single-insertion intersections
(`mem_ballD_inter_eq_pair`, `mem_ballI_inter_eq_pair`) of Wu and Zhang (`arXiv:2207.00832v1`).

## Main declarations

- `Papers.arxiv_2207_00832.example_typeAConfusable`,
  `Papers.arxiv_2207_00832.example_typeBConfusable`: concrete Type-A and Type-B confusable
  balanced word pairs (`main.tex:304-308`).
- `Papers.arxiv_2207_00832.typeAConfusable_symm`,
  `Papers.arxiv_2207_00832.typeBConfusable_symm`,
  `Papers.arxiv_2207_00832.hammingDist_eq_of_typeAConfusable`,
  `Papers.arxiv_2207_00832.hammingDist_eq_two_of_typeBConfusable`: symmetry and Hamming
  distance of Type-A and Type-B confusable balanced words.
- `Papers.arxiv_2207_00832.mem_ballD_inter_eq_pair`,
  `Papers.arxiv_2207_00832.mem_ballI_inter_eq_pair`: sharp first-difference pair
  characterizations of $B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})$ and
  $B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})$.

## Source correspondence

- `main.tex:304-308`: Type-A and Type-B confusable word examples.
- `main.tex:313-324`: structural first-difference step for deletion
  and insertion ball intersections.

## Formalization Notes

- `main.tex:305`: in the Type-B confusable example $\mathbf{x}' = 111000$ and
  $\mathbf{y}' = 101100$, the paper prints the common suffix as $\mathbf{v} = 0$, whereas the
  actual common suffix in $U_6$ is $\mathbf{v} = 00$ (with $\mathbf{u} = 1$,
  $\mathbf{c} = 110 = 1^2 0$, and $\mathbf{c}' = 011 = 0 1^2$).
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### 1. Confusability examples (`main.tex:304-308`) -/

/-- First Type-A confusable example word $\mathbf{x} = 11101000 \in U_8$ (`main.tex:305`). -/
def exampleTypeAX : Fin 8 → ZMod 2 := ![1, 1, 1, 0, 1, 0, 0, 0]

/-- Second Type-A confusable example word $\mathbf{y} = 11010100 \in U_8$ (`main.tex:305`). -/
def exampleTypeAY : Fin 8 → ZMod 2 := ![1, 1, 0, 1, 0, 1, 0, 0]

theorem exampleTypeAX_def : exampleTypeAX = ![1, 1, 1, 0, 1, 0, 0, 0] := by
  rw [show exampleTypeAX = ![1, 1, 1, 0, 1, 0, 0, 0] from rfl]

theorem exampleTypeAY_def : exampleTypeAY = ![1, 1, 0, 1, 0, 1, 0, 0] := by
  rw [show exampleTypeAY = ![1, 1, 0, 1, 0, 1, 0, 0] from rfl]

/-- The words $11101000$ and $11010100$ in $U_8$ are Type-A-confusable with $m = 2$,
$\mathbf{u} = 11$, and $\mathbf{v} = 00$ (`main.tex:305`). -/
theorem example_typeAConfusable : TypeAConfusable exampleTypeAX exampleTypeAY 2 := by
  rw [typeAConfusable_iff, mem_balancedWords, mem_balancedWords, exampleTypeAX_def,
    exampleTypeAY_def]
  refine ⟨?_, ?_, ?_, by decide, [1, 1], [0, 0], Or.inl ⟨?_, ?_⟩⟩
  · simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_eight]
    decide
  · simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_eight]
    decide
  · intro h
    have h2 := congrFun h 2
    revert h2
    decide
  · simp only [List.ofFn_succ, List.ofFn_zero, altList10_succ, altList10_zero]
    decide
  · simp only [List.ofFn_succ, List.ofFn_zero, altList01_succ, altList01_zero]
    decide

/-- First Type-B confusable example word $\mathbf{x}' = 111000 \in U_6$ (`main.tex:305`). -/
def exampleTypeBX : Fin 6 → ZMod 2 := ![1, 1, 1, 0, 0, 0]

/-- Second Type-B confusable example word $\mathbf{y}' = 101100 \in U_6$ (`main.tex:305`). -/
def exampleTypeBY : Fin 6 → ZMod 2 := ![1, 0, 1, 1, 0, 0]

theorem exampleTypeBX_def : exampleTypeBX = ![1, 1, 1, 0, 0, 0] := by
  rw [show exampleTypeBX = ![1, 1, 1, 0, 0, 0] from rfl]

theorem exampleTypeBY_def : exampleTypeBY = ![1, 0, 1, 1, 0, 0] := by
  rw [show exampleTypeBY = ![1, 0, 1, 1, 0, 0] from rfl]

/-- The words $111000$ and $101100$ in $U_6$ are Type-B-confusable with $m = 2$, $\mathbf{u} = 1$,
and common suffix $\mathbf{v} = 00$ (printed as $\mathbf{v} = 0$ in `main.tex:305`). -/
theorem example_typeBConfusable : TypeBConfusable exampleTypeBX exampleTypeBY 2 := by
  rw [typeBConfusable_iff, mem_balancedWords, mem_balancedWords, exampleTypeBX_def,
    exampleTypeBY_def]
  refine ⟨?_, ?_, ?_, by decide, [1], [0, 0], Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_six]
    decide
  · simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_six]
    decide
  · intro h
    have h1 := congrFun h 1
    revert h1
    decide
  · simp only [List.ofFn_succ, List.ofFn_zero]
    decide
  · simp only [List.ofFn_succ, List.ofFn_zero]
    decide

/-- Literal disproof of the common suffix $\mathbf{v} = 0$ printed in `main.tex:305` for
$\mathbf{x}' = 111000$: with $\mathbf{u} = 1$ and any Type-B length-$3$ block
$\mathbf{c} \in \{01^2, 1^2 0, 10^2, 0^2 1\}$, concatenation with $\mathbf{v} = 0$ has length
$5 \ne 6$. -/
theorem example_typeBConfusable_suffix_zero_false :
    ¬ ∃ c : List (ZMod 2),
      (c = 0 :: List.replicate 2 1 ∨ c = List.replicate 2 1 ++ [0] ∨
       c = 1 :: List.replicate 2 0 ∨ c = List.replicate 2 0 ++ [1]) ∧
      List.ofFn exampleTypeBX = [1] ++ c ++ [0] := by
  rintro ⟨c, hc, hx⟩
  have hlen := congrArg List.length hx
  rcases hc with rfl | rfl | rfl | rfl <;> simp at hlen

/-! ### 2. Structural lemmas for binary words and confusability -/

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hcast : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hcast, h1]
    norm_num

/-- Indexing into the alternating block `(10)^m`. -/
theorem altList10_getElem {m t : ℕ} (ht : t < (altList10 m).length) :
    (altList10 m)[t] = if t % 2 = 0 then (1 : ZMod 2) else 0 := by
  induction m generalizing t with
  | zero =>
    rw [length_altList10] at ht
    omega
  | succ m ih =>
    rcases t with _ | _ | t
    · simp [altList10_succ]
    · simp [altList10_succ]
    · simp only [altList10_succ, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [ih (by rw [length_altList10] at ht ⊢; omega)]
      have hmod : (t + 1 + 1) % 2 = t % 2 := by omega
      simp only [hmod]

/-- Indexing into the alternating block `(01)^m`. -/
theorem altList01_getElem {m t : ℕ} (ht : t < (altList01 m).length) :
    (altList01 m)[t] = if t % 2 = 0 then (0 : ZMod 2) else 1 := by
  induction m generalizing t with
  | zero =>
    rw [length_altList01] at ht
    omega
  | succ m ih =>
    rcases t with _ | _ | t
    · simp [altList01_succ]
    · simp [altList01_succ]
    · simp only [altList01_succ, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [ih (by rw [length_altList01] at ht ⊢; omega)]
      have hmod : (t + 1 + 1) % 2 = t % 2 := by omega
      simp only [hmod]

/-- Decompose `List.ofFn x` around a contiguous slice `c` of length `L` starting at `a`. -/
theorem list_ofFn_eq_append_take_drop {n a L : ℕ} (haL : a + L ≤ n)
    (x : Fin n → ZMod 2) (c : List (ZMod 2)) (hc_len : c.length = L)
    (hc : ∀ (t : ℕ) (ht : t < L), x ⟨a + t, by omega⟩ = c[t]'(by omega)) :
    List.ofFn x = (List.ofFn x).take a ++ c ++ (List.ofFn x).drop (a + L) := by
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · simp [hc_len]; omega
  · have hkn : k < n := by simpa using hk₁
    rw [List.getElem_ofFn]
    simp only [List.append_assoc]
    by_cases hk_a : k < a
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
    · have ha_le : a ≤ k := Nat.le_of_not_lt hk_a
      have hlen_take : ((List.ofFn x).take a).length = a := by simp; omega
      rw [List.getElem_append_right (by rw [hlen_take]; exact ha_le)]
      simp only [hlen_take]
      by_cases hk_L : k - a < c.length
      · rw [List.getElem_append_left hk_L]
        have ht : k - a < L := by omega
        rw [← hc (k - a) ht]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_ofFn]
        exact congrArg x (Fin.ext (by dsimp; rw [hc_len]; omega))

/-- If `x` and `y` agree below `a` and from `a + L` onward, their prefix/suffix slices match. -/
theorem list_ofFn_take_drop_eq {n : ℕ} (a L : ℕ)
    (x y : Fin n → ZMod 2)
    (hlo : ∀ i : Fin n, i.val < a → x i = y i)
    (hhi : ∀ i : Fin n, a + L ≤ i.val → x i = y i) :
    (List.ofFn x).take a = (List.ofFn y).take a ∧
      (List.ofFn x).drop (a + L) = (List.ofFn y).drop (a + L) := by
  constructor
  · refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hka : k < a := by simp at hk₁; omega
    have hkn : k < n := by simp at hk₁; omega
    exact hlo ⟨k, hkn⟩ hka
  · refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    exact hhi ⟨a + L + k, by simp at hk₁; omega⟩ (by simp)

/-- Extract prefix/suffix agreement and middle coordinates from `u ++ c ++ v` decompositions. -/
theorem list_ofFn_eq_append_elim {n L : ℕ} {x y : Fin n → ZMod 2}
    {u v c c' : List (ZMod 2)} (hc : c.length = L) (hc' : c'.length = L)
    (hx : List.ofFn x = u ++ c ++ v) (hy : List.ofFn y = u ++ c' ++ v) :
    u.length + L ≤ n ∧
      (∀ i : Fin n, i.val < u.length → x i = y i) ∧
      (∀ i : Fin n, u.length + L ≤ i.val → x i = y i) ∧
      (∀ (t : ℕ) (ht : t < L) (hnt : u.length + t < n),
        x ⟨u.length + t, hnt⟩ = c[t]'(by omega) ∧
        y ⟨u.length + t, hnt⟩ = c'[t]'(by omega)) := by
  have hlenx : n = u.length + L + v.length := by
    have h := congrArg List.length hx
    simpa [hc, add_assoc] using h
  refine ⟨by omega, fun i hi ↦ ?_, fun i hi ↦ ?_, fun t ht hnt ↦ ?_⟩
  · have hxi : (List.ofFn x)[i.val]'(by simp) = x i := by rw [List.getElem_ofFn]
    have hyi : (List.ofFn y)[i.val]'(by simp) = y i := by rw [List.getElem_ofFn]
    have hx_opt := congrArg (fun l : List (ZMod 2) ↦ l[i.val]?) hx
    have hy_opt := congrArg (fun l : List (ZMod 2) ↦ l[i.val]?) hy
    rw [List.getElem?_eq_getElem (by simp), hxi, List.append_assoc,
      List.getElem?_append_left (by omega)] at hx_opt
    rw [List.getElem?_eq_getElem (by simp), hyi, List.append_assoc,
      List.getElem?_append_left (by omega)] at hy_opt
    exact Option.some.inj (hx_opt.trans hy_opt.symm)
  · have hxi : (List.ofFn x)[i.val]'(by simp) = x i := by rw [List.getElem_ofFn]
    have hyi : (List.ofFn y)[i.val]'(by simp) = y i := by rw [List.getElem_ofFn]
    have hx_opt := congrArg (fun l : List (ZMod 2) ↦ l[i.val]?) hx
    have hy_opt := congrArg (fun l : List (ZMod 2) ↦ l[i.val]?) hy
    rw [List.getElem?_eq_getElem (by simp), hxi,
      List.getElem?_append_right (by simp [hc]; omega)] at hx_opt
    rw [List.getElem?_eq_getElem (by simp), hyi,
      List.getElem?_append_right (by simp [hc']; omega)] at hy_opt
    simp only [List.length_append, hc, hc'] at hx_opt hy_opt
    exact Option.some.inj (hx_opt.trans hy_opt.symm)
  · have hxi : (List.ofFn x)[u.length + t]'(by rw [List.length_ofFn]; exact hnt) =
        x ⟨u.length + t, hnt⟩ := by rw [List.getElem_ofFn]
    have hyi : (List.ofFn y)[u.length + t]'(by rw [List.length_ofFn]; exact hnt) =
        y ⟨u.length + t, hnt⟩ := by rw [List.getElem_ofFn]
    have hx_opt := congrArg (fun l : List (ZMod 2) ↦ l[u.length + t]?) hx
    have hy_opt := congrArg (fun l : List (ZMod 2) ↦ l[u.length + t]?) hy
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hnt), hxi, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hx_opt
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hnt), hyi, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hy_opt
    exact ⟨Option.some.inj hx_opt, Option.some.inj hy_opt⟩

/-- Type-A confusability is symmetric. -/
theorem typeAConfusable_symm {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeAConfusable x y m) : TypeAConfusable y x m := by
  rw [typeAConfusable_iff] at h ⊢
  rcases h with ⟨hx, hy, hxy, hm, u, v, h | h⟩
  · exact ⟨hy, hx, hxy.symm, hm, u, v, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨hy, hx, hxy.symm, hm, u, v, Or.inl ⟨h.2, h.1⟩⟩

/-- Type-B confusability is symmetric. -/
theorem typeBConfusable_symm {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeBConfusable x y m) : TypeBConfusable y x m := by
  rw [typeBConfusable_iff] at h ⊢
  rcases h with ⟨hx, hy, hxy, hm, u, v, h | h | h | h⟩
  · exact ⟨hy, hx, hxy.symm, hm, u, v, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
  · exact ⟨hy, hx, hxy.symm, hm, u, v, Or.inl ⟨h.2, h.1⟩⟩
  · exact ⟨hy, hx, hxy.symm, hm, u, v, Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))⟩
  · exact ⟨hy, hx, hxy.symm, hm, u, v, Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))⟩

/-- If $\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable with parameter $m$, then
$d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2m$. -/
theorem hammingDist_eq_of_typeAConfusable {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeAConfusable x y m) : hammingDist x y = 2 * m := by
  rw [typeAConfusable_iff] at h
  rcases h with ⟨_, _, _, _, u, v, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · obtain ⟨hlen, hlo, hhi, hmid⟩ :=
      list_ofFn_eq_append_elim (length_altList10 m) (length_altList01 m) hx hy
    have hfilter : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        (Finset.univ : Finset (Fin (2 * m))).image fun t ↦ ⟨u.length + t.val, by omega⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hne
        have h1 : u.length ≤ i.val := by
          by_contra hlt
          exact hne (hlo i (by omega))
        have h2 : i.val < u.length + 2 * m := by
          by_contra hge
          exact hne (hhi i (by omega))
        exact ⟨⟨i.val - u.length, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨t, rfl⟩
        obtain ⟨hx_eq, hy_eq⟩ := hmid t.val t.isLt (by omega)
        rw [hx_eq, hy_eq, altList10_getElem (by rw [length_altList10]; exact t.isLt),
          altList01_getElem (by rw [length_altList01]; exact t.isLt)]
        split_ifs <;> decide
    rw [hammingDist, hfilter, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      have := congrArg Fin.val hab
      simp only at this
      omega
  · obtain ⟨hlen, hlo, hhi, hmid⟩ :=
      list_ofFn_eq_append_elim (length_altList01 m) (length_altList10 m) hx hy
    have hfilter : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        (Finset.univ : Finset (Fin (2 * m))).image fun t ↦ ⟨u.length + t.val, by omega⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hne
        have h1 : u.length ≤ i.val := by
          by_contra hlt
          exact hne (hlo i (by omega))
        have h2 : i.val < u.length + 2 * m := by
          by_contra hge
          exact hne (hhi i (by omega))
        exact ⟨⟨i.val - u.length, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨t, rfl⟩
        obtain ⟨hx_eq, hy_eq⟩ := hmid t.val t.isLt (by omega)
        rw [hx_eq, hy_eq, altList01_getElem (by rw [length_altList01]; exact t.isLt),
          altList10_getElem (by rw [length_altList10]; exact t.isLt)]
        split_ifs <;> decide
    rw [hammingDist, hfilter, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      have := congrArg Fin.val hab
      simp only at this
      omega

private theorem hammingDist_eq_two_of_typeB_case {n m : ℕ} {x y : Fin n → ZMod 2} (hm : 2 ≤ m)
    {u v : List (ZMod 2)} (a b : ZMod 2) (hab : a ≠ b)
    (hx : List.ofFn x = u ++ (a :: List.replicate m b) ++ v)
    (hy : List.ofFn y = u ++ (List.replicate m b ++ [a]) ++ v) :
    hammingDist x y = 2 := by
  have hc : (a :: List.replicate m b).length = m + 1 := by simp
  have hc' : (List.replicate m b ++ [a]).length = m + 1 := by simp
  obtain ⟨hlen, hlo, hhi, hmid⟩ := list_ofFn_eq_append_elim hc hc' hx hy
  let p₀ : Fin n := ⟨u.length, by omega⟩
  let p₁ : Fin n := ⟨u.length + m, by omega⟩
  have hpne : p₀ ≠ p₁ := by
    intro h
    have := congrArg Fin.val h
    simp [p₀, p₁] at this
    omega
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) = {p₀, p₁} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hne
      have h1 : u.length ≤ i.val := by
        by_contra hlt
        exact hne (hlo i (by omega))
      have h2 : i.val < u.length + (m + 1) := by
        by_contra hge
        exact hne (hhi i (by omega))
      obtain ⟨t, ht_lt, ht_eq⟩ : ∃ t < m + 1, i.val = u.length + t :=
        ⟨i.val - u.length, by omega, by omega⟩
      have hnt : u.length + t < n := by omega
      obtain ⟨hxt, hyt⟩ := hmid t ht_lt hnt
      have hxi : x i = x ⟨u.length + t, hnt⟩ := congrArg x (Fin.ext ht_eq)
      have hyi : y i = y ⟨u.length + t, hnt⟩ := congrArg y (Fin.ext ht_eq)
      by_cases ht0 : t = 0
      · left; exact Fin.ext (by simp [p₀, ht_eq, ht0])
      · by_cases htm : t = m
        · right; exact Fin.ext (by simp [p₁, ht_eq, htm])
        · exfalso
          have htm_lt : t < m := by omega
          rw [hxi, hyi, hxt, hyt] at hne
          have hget1 : (a :: List.replicate m b)[t]'(by simp; omega) = b := by
            rcases t with _ | k
            · omega
            · simp
          have hget2 : (List.replicate m b ++ [a])[t]'(by simp; omega) = b := by
            rw [List.getElem_append_left (by simp; omega)]
            simp
          rw [hget1, hget2] at hne
          exact hne rfl
    · rintro (rfl | rfl)
      · obtain ⟨hx0, hy0⟩ := hmid 0 (by omega) (by omega)
        simp only [add_zero] at hx0 hy0
        rw [hx0, hy0, List.getElem_cons_zero, List.getElem_append_left (by simp; omega)]
        simp [hab]
      · obtain ⟨hxm, hym⟩ := hmid m (by omega) (by omega)
        rw [hxm, hym]
        have hget1 : (a :: List.replicate m b)[m]'(by simp) = b := by
          rcases m with _ | k
          · omega
          · simp
        have hget2 : (List.replicate m b ++ [a])[m]'(by simp) = a := by
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hget1, hget2]
        exact hab.symm
  rw [hammingDist, hfilter, Finset.card_pair hpne]

/-- If $\mathbf{x}$ and $\mathbf{y}$ are Type-B-confusable with parameter $m$, then
$d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$. -/
theorem hammingDist_eq_two_of_typeBConfusable {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeBConfusable x y m) : hammingDist x y = 2 := by
  have h' := h
  rw [typeBConfusable_iff] at h'
  rcases h' with ⟨_, _, _, hm, u, v, h1 | h2 | h3 | h4⟩
  · exact hammingDist_eq_two_of_typeB_case hm 0 1 (by decide) h1.1 h1.2
  · rw [hammingDist_comm]
    exact hammingDist_eq_two_of_typeB_case hm 0 1 (by decide) h2.2 h2.1
  · exact hammingDist_eq_two_of_typeB_case hm 1 0 (by decide) h3.1 h3.2
  · rw [hammingDist_comm]
    exact hammingDist_eq_two_of_typeB_case hm 1 0 (by decide) h4.2 h4.1

/-! ### 3. Deletion and insertion pair characterizations -/

/-- Coordinate evaluation of `insertAt` strictly above the insertion index. -/
theorem insertAt_apply_above {n : ℕ} {A : Type*} (x : Fin n → A) (i : Fin (n + 1))
    (b : A) {j : Fin n} (hj : i ≤ j.castSucc) : insertAt x i b j.succ = x j := by
  rw [← Fin.succAbove_of_le_castSucc i j hj, insertAt_apply_succAbove]

/-- Coordinate evaluation of `TauCeti.deleteAt` strictly below the deletion index. -/
theorem deleteAt_apply_lt {m : ℕ} {A : Type*} (x : Fin (m + 1) → A)
    {d : Fin (m + 1)} {k : Fin m} (hk : k.val < d.val) :
    TauCeti.deleteAt x d k = x ⟨k.val, by omega⟩ := by
  rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
    Fin.succAbove_of_castSucc_lt d k (Fin.lt_def.mpr hk)]
  rfl

/-- Coordinate evaluation of `TauCeti.deleteAt` at or above the deletion index. -/
theorem deleteAt_apply_ge {m : ℕ} {A : Type*} (x : Fin (m + 1) → A)
    {d : Fin (m + 1)} {k : Fin m} (hk : d.val ≤ k.val) :
    TauCeti.deleteAt x d k = x ⟨k.val + 1, by omega⟩ := by
  rw [TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
    Fin.succAbove_of_le_castSucc d k (Fin.le_def.mpr hk)]
  rfl

/-- Coordinate evaluation of `insertAt` below the insertion index. -/
theorem insertAt_apply_lt {n : ℕ} {A : Type*} (x : Fin n → A) {i m : Fin (n + 1)}
    (b : A) (hm : m.val < i.val) :
    insertAt x i b m = x ⟨m.val, by have := i.isLt; omega⟩ := by
  let k : Fin n := ⟨m.val, by have := i.isLt; omega⟩
  have hkc : k.castSucc = m := Fin.ext rfl
  have h := insertAt_apply_below x i b (Fin.lt_def.mpr (show k.castSucc.val < i.val from hm))
  rwa [hkc] at h

/-- Coordinate evaluation of `insertAt` strictly after the insertion index. -/
theorem insertAt_apply_gt {n : ℕ} {A : Type*} (x : Fin n → A) {i m : Fin (n + 1)}
    (b : A) (hm : i.val < m.val) :
    insertAt x i b m = x ⟨m.val - 1, by omega⟩ := by
  let k : Fin n := ⟨m.val - 1, by omega⟩
  have hk_val : k.val = m.val - 1 := rfl
  have hks : k.succ = m := Fin.ext (by rw [Fin.val_succ, hk_val]; omega)
  have h := insertAt_apply_above x i b (Fin.le_def.mpr (by rw [Fin.val_castSucc, hk_val]; omega))
  rwa [hks] at h

/-- Two deletions in a constant interval yield the same word. -/
theorem deleteAt_eq_of_eq_range {m : ℕ} {A : Type*} (x : Fin (m + 1) → A)
    {a b : Fin (m + 1)} (hab : a ≤ b)
    (hconst : ∀ k : Fin m, a.val ≤ k.val → k.val < b.val → x k.castSucc = x k.succ) :
    TauCeti.deleteAt x a = TauCeti.deleteAt x b := by
  ext i
  simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
  rcases lt_or_ge i.castSucc a with hia | hai
  · rw [Fin.succAbove_of_castSucc_lt a i hia,
      Fin.succAbove_of_castSucc_lt b i (lt_of_lt_of_le hia hab)]
  · rcases lt_or_ge i.castSucc b with hib | hbi
    · rw [Fin.succAbove_of_le_castSucc a i hai, Fin.succAbove_of_castSucc_lt b i hib]
      exact (hconst i (Fin.le_def.mp hai) (Fin.lt_def.mp hib)).symm
    · rw [Fin.succAbove_of_le_castSucc a i (le_trans hab hbi),
        Fin.succAbove_of_le_castSucc b i hbi]

/-- Two insertions of `c` bounding a constant `c`-interval yield the same word. -/
theorem insertAt_eq_of_eq_range {n : ℕ} {A : Type*} (x : Fin n → A)
    {a b : Fin (n + 1)} (hab : a ≤ b) (c : A)
    (hconst : ∀ k : Fin n, a.val ≤ k.val → k.val < b.val → x k = c) :
    insertAt x a c = insertAt x b c := by
  funext m
  have hab' : a.val ≤ b.val := Fin.le_def.mp hab
  rcases lt_or_ge m.val a.val with hma | ham
  · rw [insertAt_apply_lt x c hma, insertAt_apply_lt x c (lt_of_lt_of_le hma hab')]
  · rcases lt_or_ge b.val m.val with hbm | hmb
    · rw [insertAt_apply_gt x c (lt_of_le_of_lt hab' hbm), insertAt_apply_gt x c hbm]
    · have hl : insertAt x a c m = c := by
        rcases eq_or_lt_of_le ham with ha | ha
        · rw [Fin.ext ha, insertAt_apply_self]
        · rw [insertAt_apply_gt x c ha]; exact hconst _ (by simp; omega) (by simp; omega)
      have hr : insertAt x b c m = c := by
        rcases eq_or_lt_of_le hmb with hb | hb
        · rw [Fin.ext hb.symm, insertAt_apply_self]
        · rw [insertAt_apply_lt x c hb]; exact hconst _ (by simp; omega) (by simp; omega)
      exact hl.trans hr.symm

/-- Hamming weight relation for single deletion. -/
theorem hammingNorm_deleteAt {n : ℕ} (x : Fin n → ZMod 2) (d : Fin n) :
    hammingNorm (TauCeti.deleteAt x d) + (if x d ≠ 0 then 1 else 0) = hammingNorm x := by
  simp only [hammingNorm, Finset.card_filter]
  simp only [TauCeti.deleteAt_apply]
  exact Fin.sum_univ_deleteIdx (fun i ↦ if x i ≠ 0 then 1 else 0) d

/-- Hamming weight relation for single insertion. -/
theorem hammingNorm_insertAt {n : ℕ} (x : Fin n → ZMod 2) (i : Fin (n + 1)) (b : ZMod 2) :
    hammingNorm (insertAt x i b) = hammingNorm x + (if b ≠ 0 then 1 else 0) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ i, insertAt_apply_self, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [insertAt_apply_succAbove]

/-- Deleting position `i₀` from equal-weight words differing at `i₀` produces distinct words. -/
theorem deleteAt_firstDiff_ne {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) {i₀ : Fin n} (hne : x i₀ ≠ y i₀) :
    TauCeti.deleteAt x i₀ ≠ TauCeti.deleteAt y i₀ := by
  intro h
  have h1 := hammingNorm_deleteAt x i₀
  have h2 := hammingNorm_deleteAt y i₀
  rw [mem_balancedWords.mp hx, h] at h1
  rw [mem_balancedWords.mp hy] at h2
  rcases zmod2_eq_zero_or_one (x i₀) with hxi | hxi <;>
    rcases zmod2_eq_zero_or_one (y i₀) with hyi | hyi <;>
    simp_all

/-- Inserting complementary bits at `i₀` in equal-weight words differing at `i₀` yields
distinct words. -/
theorem insertAt_firstDiff_ne {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) {i₀ : Fin n} (hne : x i₀ ≠ y i₀) :
    insertAt x i₀.castSucc (y i₀) ≠ insertAt y i₀.castSucc (x i₀) := by
  intro h
  have h1 := hammingNorm_insertAt x i₀.castSucc (y i₀)
  have h2 := hammingNorm_insertAt y i₀.castSucc (x i₀)
  rw [mem_balancedWords.mp hx, h] at h1
  rw [mem_balancedWords.mp hy] at h2
  rcases zmod2_eq_zero_or_one (x i₀) with hxi | hxi <;>
    rcases zmod2_eq_zero_or_one (y i₀) with hyi | hyi <;>
    simp_all

/-- Existence of first and last indices where distinct words `x` and `y` differ. -/
theorem exists_first_last_diff {n : ℕ} {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    ∃ i₀ i₁ : Fin n, i₀ ≤ i₁ ∧
      x i₀ ≠ y i₀ ∧ (∀ j : Fin n, j < i₀ → x j = y j) ∧
      x i₁ ≠ y i₁ ∧ (∀ j : Fin n, i₁ < j → x j = y j) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hxy
    ext i
    have hi : i ∉ S := h ▸ Finset.notMem_empty i
    simp only [S, mem_filter, mem_univ, true_and, not_not] at hi
    exact hi
  let i₀ := S.min' hSne
  let i₁ := S.max' hSne
  have hi₀_mem := Finset.min'_mem S hSne
  have hi₁_mem := Finset.max'_mem S hSne
  simp only [S, mem_filter, mem_univ, true_and] at hi₀_mem hi₁_mem
  refine ⟨i₀, i₁, Finset.min'_le S i₁ (Finset.max'_mem S hSne), hi₀_mem, ?_, hi₁_mem, ?_⟩
  · intro j hj
    by_contra hne
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)
  · intro j hj
    by_contra hne
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact absurd (Finset.le_max' S j hjS) (not_le_of_gt hj)

/-- Distinct balanced words differ in at least two distinct coordinates. -/
theorem first_lt_last_of_balanced {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y)
    {i₀ i₁ : Fin n} (hle : i₀ ≤ i₁)
    (hmin : ∀ j : Fin n, j < i₀ → x j = y j) (hmax : ∀ j : Fin n, i₁ < j → x j = y j) :
    i₀ < i₁ := by
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  have hdist := two_le_hammingDist_of_mem_balancedWords hx hy hxy
  have hsub : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j) ⊆ {i₀} := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_singleton]
    rcases lt_trichotomy j i₀ with h1 | h2 | h3
    · exact absurd (hmin j h1) hj
    · exact h2
    · exact absurd (hmax j h3) hj
  have hcard : (Finset.univ.filter fun j : Fin n ↦ x j ≠ y j).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  rw [hammingDist] at hdist
  omega

private theorem deleteAt_eq_of_deleteAt_inter {m : ℕ} {x y : Fin (m + 1) → ZMod 2}
    {i₀ a b : Fin (m + 1)} (hmin : ∀ j : Fin (m + 1), j < i₀ → x j = y j)
    (hai : a ≤ i₀) (hib : i₀ < b) (hdel : TauCeti.deleteAt x a = TauCeti.deleteAt y b) :
    TauCeti.deleteAt x a = TauCeti.deleteAt x i₀ := by
  refine deleteAt_eq_of_eq_range x hai fun k hka hki ↦ ?_
  have hk_val : TauCeti.deleteAt x a k = TauCeti.deleteAt y b k := congrFun hdel k
  simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hk_val
  have h1 : a ≤ k.castSucc := Fin.le_def.mpr hka
  have h2 : k.castSucc < i₀ := Fin.lt_def.mpr hki
  have h3 : k.castSucc < b := lt_trans h2 hib
  rw [Fin.succAbove_of_le_castSucc a k h1, Fin.succAbove_of_castSucc_lt b k h3] at hk_val
  exact (hmin k.castSucc h2).trans hk_val.symm

/-- Sharp structural characterization of single-deletion intersections: if $i_0$ is the first
index where distinct words $\mathbf{x}, \mathbf{y}$ differ, then every word in
$B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})$ equals either $\mathbf{x}$ with
position $i_0$ deleted or $\mathbf{y}$ with position $i_0$ deleted. -/
theorem mem_ballD_inter_eq_pair {n : ℕ} {x y : Fin n → ZMod 2} {i₀ : Fin n}
    (hne : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    {z : Fin (n - 1) → ZMod 2} (hz : z ∈ ballD x ∩ ballD y) :
    z = TauCeti.deleteAt x i₀ ∨ z = TauCeti.deleteAt y i₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
  rw [mem_inter, mem_ballD, mem_ballD] at hz
  obtain ⟨⟨a, rfl⟩, ⟨b, hby⟩⟩ := hz
  have hdel : TauCeti.deleteAt x a = TauCeti.deleteAt y b := hby.symm
  rcases lt_trichotomy a i₀ with hai | hai_eq | hia <;>
    rcases lt_trichotomy b i₀ with hbi | hbi_eq | hib
  · have hi₀_pos : 0 < i₀.val := by have := Fin.lt_def.mp hai; omega
    let k : Fin m := ⟨i₀.val - 1, by omega⟩
    have hak : a ≤ k.castSucc := Fin.le_def.mpr (by simp [k]; have := Fin.lt_def.mp hai; omega)
    have hbk : b ≤ k.castSucc := Fin.le_def.mpr (by simp [k]; have := Fin.lt_def.mp hbi; omega)
    have hks : k.succ = i₀ := Fin.ext (by simp [k]; omega)
    have hk_eq := congrFun hdel k
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
      Fin.succAbove_of_le_castSucc a k hak, Fin.succAbove_of_le_castSucc b k hbk, hks] at hk_eq
    exact absurd hk_eq hne
  · rw [← hbi_eq]; exact Or.inr hdel
  · exact Or.inl (deleteAt_eq_of_deleteAt_inter hmin hai.le hib hdel)
  · rw [hai_eq]; exact Or.inl rfl
  · rw [hai_eq]; exact Or.inl rfl
  · rw [hai_eq]; exact Or.inl rfl
  · refine Or.inr (hdel.trans ?_)
    exact deleteAt_eq_of_deleteAt_inter (fun j hj ↦ (hmin j hj).symm)
      hbi.le hia hdel.symm
  · rw [← hbi_eq]; exact Or.inr hdel
  · have hi₀_lt : i₀.val < m := by
      have h1 : i₀.val < a.val := Fin.lt_def.mp hia
      omega
    let k : Fin m := ⟨i₀.val, hi₀_lt⟩
    have hkc : k.castSucc = i₀ := Fin.ext rfl
    have hka : k.castSucc < a := hkc.symm ▸ hia
    have hkb : k.castSucc < b := hkc.symm ▸ hib
    have hk_eq := congrFun hdel k
    simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ,
      Fin.succAbove_of_castSucc_lt a k hka, Fin.succAbove_of_castSucc_lt b k hkb, hkc] at hk_eq
    exact absurd hk_eq hne

private theorem insertAt_eq_of_insertAt_inter {n : ℕ} {x y : Fin n → ZMod 2}
    {i₀ : Fin n} {a b : Fin (n + 1)} {α β : ZMod 2}
    (hmin : ∀ j : Fin n, j < i₀ → x j = y j) (hai : a ≤ i₀.castSucc) (hib : i₀.castSucc < b)
    (hins : insertAt x a α = insertAt y b β) :
    insertAt x a α = insertAt x i₀.castSucc (y i₀) := by
  have hib' : i₀.val < b.val := Fin.lt_def.mp hib
  have hstep : ∀ d : ℕ, d ≤ i₀.val → a.val ≤ i₀.val - d → i₀.val - d < i₀.val →
      x ⟨i₀.val - d, by omega⟩ = y i₀ := by
    intro d
    induction d with
    | zero => intro _ _ hlt; omega
    | succ d ih =>
      intro _ had _
      have hpos : 0 < i₀.val - d := by omega
      have hj_lt : i₀.val - (d + 1) < n := by omega
      let j : Fin n := ⟨i₀.val - (d + 1), hj_lt⟩
      have hj_val : j.val = i₀.val - (d + 1) := rfl
      have hval := congrFun hins j.succ
      rw [insertAt_apply_above x a α (Fin.le_def.mpr (by rw [Fin.val_castSucc, hj_val]; omega)),
        insertAt_apply_lt y β (by rw [Fin.val_succ, hj_val]; omega)] at hval
      rcases eq_or_lt_of_le (by rw [hj_val]; omega : j.val + 1 ≤ i₀.val) with heq | hlt
      · exact hval.trans (congrArg y (Fin.ext (by rw [Fin.val_succ, hj_val]; omega)))
      · have hidx : (⟨(j.succ : Fin (n + 1)).val, by rw [Fin.val_succ, hj_val]; omega⟩ : Fin n) =
            ⟨i₀.val - d, by omega⟩ := Fin.ext (by dsimp only; rw [Fin.val_succ, hj_val]; omega)
        rw [hidx, ← hmin _ (Fin.lt_def.mpr (by simp; omega))] at hval
        exact hval.trans (ih (by omega) (by omega) (by omega))
  have hconst : ∀ k : Fin n, a.val ≤ k.val → k.val < i₀.val → x k = y i₀ := fun k hk1 hk2 ↦ by
    have heq := hstep (i₀.val - k.val) (by omega) (by omega) (by omega)
    exact (congrArg x (Fin.ext (by simp; omega))).trans heq
  rcases eq_or_lt_of_le hai with ha_eq | ha_lt
  · rw [ha_eq]
    have hval := congrFun hins i₀.castSucc
    rw [← ha_eq, insertAt_apply_self, ha_eq,
      insertAt_apply_below y b β (Fin.lt_def.mpr hib')] at hval
    rw [hval]
  · have ha_lt_n : a.val < n := lt_trans (Fin.lt_def.mp ha_lt) i₀.isLt
    have hval := congrFun hins a
    rw [insertAt_apply_self, insertAt_apply_lt y β (lt_trans (Fin.lt_def.mp ha_lt) hib'),
      ← hmin ⟨a.val, ha_lt_n⟩ (Fin.lt_def.mpr (Fin.lt_def.mp ha_lt))] at hval
    rw [hval.trans (hconst ⟨a.val, ha_lt_n⟩ le_rfl (Fin.lt_def.mp ha_lt))]
    exact insertAt_eq_of_eq_range x hai (y i₀) hconst

/-- Sharp structural characterization of single-insertion intersections: if $i_0$ is the first
index where distinct words $\mathbf{x}, \mathbf{y}$ differ, then every word in
$B^{\mathrm{I}}(\mathbf{x}) \cap B^{\mathrm{I}}(\mathbf{y})$ equals either $\mathbf{x}$ with
$y_{i_0}$ inserted at position $i_0$ or $\mathbf{y}$ with $x_{i_0}$ inserted at position $i_0$. -/
theorem mem_ballI_inter_eq_pair {n : ℕ} {x y : Fin n → ZMod 2} {i₀ : Fin n}
    (hne : x i₀ ≠ y i₀) (hmin : ∀ j : Fin n, j < i₀ → x j = y j)
    {w : Fin (n + 1) → ZMod 2} (hw : w ∈ ballI x ∩ ballI y) :
    w = insertAt x i₀.castSucc (y i₀) ∨ w = insertAt y i₀.castSucc (x i₀) := by
  rw [mem_inter, mem_ballI, mem_ballI] at hw
  obtain ⟨⟨a, α, rfl⟩, ⟨b, β, hby⟩⟩ := hw
  have hins : insertAt x a α = insertAt y b β := hby.symm
  rcases le_or_gt a i₀.castSucc with hai | hia <;>
    rcases le_or_gt b i₀.castSucc with hbi | hib
  · have hval := congrFun hins i₀.succ
    rw [insertAt_apply_above x a α hai, insertAt_apply_above y b β hbi] at hval
    exact absurd hval hne
  · exact Or.inl (insertAt_eq_of_insertAt_inter hmin hai hib hins)
  · refine Or.inr (hins.trans ?_)
    exact insertAt_eq_of_insertAt_inter (fun j hj ↦ (hmin j hj).symm) hbi hia hins.symm
  · have hval := congrFun hins i₀.castSucc
    rw [insertAt_apply_below x a α hia, insertAt_apply_below y b β hib] at hval
    exact absurd hval hne

end Papers.arxiv_2207_00832

