module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauri Hella, Miikka Vilander, "Defining
   long words succinctly in FO and MSO", arXiv:2202.10180 (v1),
   https://arxiv.org/abs/2202.10180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.ModelTheory.Syntax
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Alphabet, Finite Nonempty Words, Shortlex Order, and Relational Word Models

This module formalizes the two-letter alphabet $\Sigma = \{l, r\}$, nonempty words
$w \in \Sigma^+$, concatenation, prefixes and suffixes, the well-founded shortlex order on
$\Sigma^+$, and the relational vocabulary $\tau_\Sigma = \{<, P_l, P_r\}$ with canonical word
structures (`Word.toStructure`) from Section 2 of Lauri Hella and Miikka Vilander, *Defining
long words succinctly in FO and MSO* (`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».Letter`: the two-letter alphabet $\Sigma = \{l, r\}$.
- `Papers.«arxiv-2202.10180».Word`: nonempty finite words $w \in \Sigma^+$, with `len`, `charAt`,
  `single`, `append`, `repeatSucc`, `takePrefix`, and `dropSuffix`.
- `Papers.«arxiv-2202.10180».Word.LexLt`, `Papers.«arxiv-2202.10180».Word.wellFounded_lexLt`:
  strict shortlex order on $\Sigma^+$ and its well-foundedness.
- `Papers.«arxiv-2202.10180».wordLanguage`, `Papers.«arxiv-2202.10180».Word.toStructure`:
  the relational signature $\{<, P_l, P_r\}$ and canonical `FirstOrder.Language.Structure` on
  `Fin w.len`.

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 2: alphabet $\Sigma = \{l, r\}$, nonempty words $\Sigma^+$, word models over
    $\{<, P_l, P_r\}$, and shortlex order on words (Section 5).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_10180

/-! ### Two-Letter Alphabet and Nonempty Words -/

/-- The two-letter alphabet $\Sigma = \{l, r\}$ representing left and right parentheses. -/
inductive Letter : Type
  /-- The left brace symbol $l$. -/
  | l
  /-- The right brace symbol $r$. -/
  | r
  deriving DecidableEq, Repr

namespace Letter

/-- Finite enumeration of $\Sigma = \{l, r\}$. -/
instance instFintype : Fintype Letter where
  elems := {.l, .r}
  complete x := by cases x <;> simp

/-- The alphabet $\Sigma = \{l, r\}$ has cardinality `2`. -/
@[simp, grind =] theorem card_eq : Fintype.card Letter = 2 := rfl

/-- Any letter unequal to `.l` equals `.r`. -/
theorem eq_r_of_ne_l {a : Letter} (h : a ≠ .l) : a = .r := by
  cases a with | l => exact absurd rfl h | r => rfl

/-- Any letter unequal to `.r` equals `.l`. -/
theorem eq_l_of_ne_r {a : Letter} (h : a ≠ .r) : a = .l := by
  cases a with | l => rfl | r => exact absurd rfl h

end Letter

/-- A nonempty finite word $w \in \Sigma^+$ over $\Sigma = \{l, r\}$. -/
@[ext]
structure Word : Type where
  /-- The underlying nonempty list of letters. -/
  letters : List Letter
  /-- Witness that the word is nonempty (`|w| ≥ 1`). -/
  nonempty : letters ≠ []
  deriving DecidableEq

namespace Word

/-- The length $|w|$ of a nonempty word $w \in \Sigma^+$. -/
def len (w : Word) : ℕ := w.letters.length

/-- Every word in $\Sigma^+$ has strictly positive length. -/
theorem len_pos (w : Word) : 0 < w.len :=
  List.length_pos_of_ne_nil w.nonempty

/-- Every word in $\Sigma^+$ has length at least `1`. -/
theorem one_le_len (w : Word) : 1 ≤ w.len := w.len_pos

/-- `Fin w.len` is nonempty for every word $w \in \Sigma^+$. -/
instance instNonemptyFinLen (w : Word) : Nonempty (Fin w.len) := ⟨⟨0, w.len_pos⟩⟩

/-- The letter of $w$ at position $i \in \{0, \dots, |w|-1\}$. -/
def charAt (w : Word) (i : Fin w.len) : Letter := w.letters[i]

/-- Construct a word from a nonempty list of letters. -/
def ofList (xs : List Letter) (h : xs ≠ []) : Word := ⟨xs, h⟩

@[simp, grind =] theorem letters_ofList (xs : List Letter) (h : xs ≠ []) :
    (ofList xs h).letters = xs := rfl

@[simp, grind =] theorem len_ofList (xs : List Letter) (h : xs ≠ []) :
    (ofList xs h).len = xs.length := rfl

/-- A single-letter word $a \in \Sigma^+$. -/
def single (a : Letter) : Word := ⟨[a], List.cons_ne_nil a []⟩

@[simp, grind =] theorem letters_single (a : Letter) : (single a).letters = [a] := rfl

@[simp, grind =] theorem len_single (a : Letter) : (single a).len = 1 := rfl

@[simp, grind =] theorem charAt_single (a : Letter) (i : Fin (single a).len) :
    (single a).charAt i = a := by
  have hi : i = ⟨0, Nat.zero_lt_one⟩ :=
    Fin.ext (by have := i.isLt; simp [len_single] at this; omega)
  subst hi
  rfl

/-- Concatenation $vw$ of two nonempty words $v, w \in \Sigma^+$. -/
def append (v w : Word) : Word :=
  ⟨v.letters ++ w.letters, List.append_ne_nil_of_left_ne_nil v.nonempty w.letters⟩

@[simp, grind =] theorem letters_append (v w : Word) :
    (v.append w).letters = v.letters ++ w.letters := rfl

@[simp, grind =] theorem len_append (v w : Word) :
    (v.append w).len = v.len + w.len :=
  List.length_append

/-- Associativity of word concatenation. -/
theorem append_assoc (u v w : Word) : (u.append v).append w = u.append (v.append w) := by
  ext1
  exact List.append_assoc u.letters v.letters w.letters

/-- Character lookup on the left segment of a concatenation $vw$. -/
theorem charAt_append_left (v w : Word) (i : Fin v.len) :
    (v.append w).charAt ⟨i.val, by rw [len_append]; exact Nat.lt_add_right w.len i.isLt⟩ =
      v.charAt i :=
  List.getElem_append_left i.isLt

/-- Character lookup on the right segment of a concatenation $vw$. -/
theorem charAt_append_right (v w : Word) (j : Fin w.len) :
    (v.append w).charAt ⟨v.len + j.val, by rw [len_append]; omega⟩ = w.charAt j := by
  change (v.letters ++ w.letters)[v.len + j.val]'(by
    rw [List.length_append]; exact Nat.add_lt_add_left j.isLt v.len) = w.letters[j.val]'j.isLt
  rw [List.getElem_append_right (Nat.le_add_right v.len j.val)]
  congr 1
  exact Nat.add_sub_cancel_left v.len j.val

/-- Iterated concatenation $w^{m+1}$ of a nonempty word. -/
def repeatSucc (w : Word) : ℕ → Word
  | 0 => w
  | m + 1 => (w.repeatSucc m).append w

@[simp, grind =] theorem repeatSucc_zero (w : Word) : w.repeatSucc 0 = w := rfl

@[simp, grind =] theorem repeatSucc_succ (w : Word) (m : ℕ) :
    w.repeatSucc (m + 1) = (w.repeatSucc m).append w := rfl

@[simp, grind =] theorem len_repeatSucc (w : Word) :
    ∀ m : ℕ, (w.repeatSucc m).len = (m + 1) * w.len
  | 0 => by simp
  | m + 1 => by
    rw [repeatSucc_succ, len_append, len_repeatSucc w m]
    exact (Nat.succ_mul (m + 1) w.len).symm

/-- The nonempty initial segment of $w$ of length $k$ ($1 \le k \le |w|$). -/
def takePrefix (w : Word) (k : ℕ) (hk0 : 0 < k) (hkl : k ≤ w.len) : Word :=
  ⟨w.letters.take k, by
    intro hnil
    have hlen : (w.letters.take k).length = 0 := by rw [hnil]; rfl
    rw [List.length_take] at hlen
    change min k w.len = 0 at hlen
    rw [Nat.min_eq_left hkl] at hlen
    omega⟩

@[simp, grind =] theorem len_takePrefix (w : Word) (k : ℕ) (hk0 : 0 < k) (hkl : k ≤ w.len) :
    (w.takePrefix k hk0 hkl).len = k := by
  change (w.letters.take k).length = k
  rw [List.length_take]
  exact Nat.min_eq_left hkl

/-- The nonempty suffix of $w$ obtained by dropping the first $k$ letters ($k < |w|$). -/
def dropSuffix (w : Word) (k : ℕ) (hkl : k < w.len) : Word :=
  ⟨w.letters.drop k, by
    intro hnil
    have hlen : (w.letters.drop k).length = 0 := by rw [hnil]; rfl
    rw [List.length_drop] at hlen
    change w.len - k = 0 at hlen
    omega⟩

@[simp, grind =] theorem len_dropSuffix (w : Word) (k : ℕ) (hkl : k < w.len) :
    (w.dropSuffix k hkl).len = w.len - k :=
  List.length_drop

/-- Splitting $w$ at position $k$ ($0 < k < |w|$) decomposes $w$ into prefix and suffix. -/
theorem takePrefix_append_dropSuffix (w : Word) (k : ℕ) (hk0 : 0 < k) (hkl : k < w.len) :
    (w.takePrefix k hk0 hkl.le).append (w.dropSuffix k hkl) = w := by
  ext1
  exact List.take_append_drop k w.letters

/-- Equality of words with equal lengths follows from pointwise character agreement. -/
theorem ext_of_len_eq {v w : Word} (hlen : v.len = w.len)
    (hchar : ∀ i : Fin v.len, v.charAt i = w.charAt (i.cast hlen)) : v = w := by
  ext1
  exact List.ext_getElem hlen fun i hi₁ hi₂ ↦ hchar ⟨i, hi₁⟩

/-- Equivalence between `{w : Word // w.len = n + 1}` and `Fin (n + 1) → Letter`. -/
def equivFunOfLen (n : ℕ) : {w : Word // w.len = n + 1} ≃ (Fin (n + 1) → Letter) where
  toFun w i := w.1.charAt (i.cast w.2.symm)
  invFun f :=
    ⟨⟨List.ofFn f, by
      intro hnil
      have hlen : (List.ofFn f).length = 0 := by rw [hnil]; rfl
      simp at hlen⟩, by change (List.ofFn f).length = n + 1; simp⟩
  left_inv w := by
    ext : 1
    apply ext_of_len_eq (by change (List.ofFn _).length = w.1.len; simp [w.2])
    intro i
    change (List.ofFn (fun k : Fin (n + 1) ↦ w.1.charAt (k.cast w.2.symm)))[i.val] =
      w.1.charAt (i.cast (by change (List.ofFn _).length = w.1.len; simp [w.2]))
    rw [List.getElem_ofFn]
    rfl
  right_inv f := by
    ext i
    change (List.ofFn f)[i.val] = f i
    exact List.getElem_ofFn _

/-- There are finitely many words of any fixed positive length `n + 1`. -/
instance instFiniteSubtypeLen (n : ℕ) : Finite {w : Word // w.len = n + 1} :=
  Finite.of_equiv (Fin (n + 1) → Letter) (equivFunOfLen n).symm

/-- Shortlex (length-first lexicographic with $l < r$) strict order on $\Sigma^+$. -/
def LexLt (v w : Word) : Prop :=
  v.len < w.len ∨
    ∃ (hlen : v.len = w.len) (i : Fin v.len),
      (∀ j : Fin v.len, j < i → v.charAt j = w.charAt (j.cast hlen)) ∧
        v.charAt i = .l ∧ w.charAt (i.cast hlen) = .r

/-- Shortlex order is irreflexive. -/
theorem lexLt_irrefl (w : Word) : ¬ LexLt w w := by
  rintro (hlt | ⟨hlen, i, _, hl, hr⟩)
  · exact Nat.lt_irrefl _ hlt
  · have hi : i.cast hlen = i := Fin.ext rfl
    rw [hi] at hr
    rw [hl] at hr
    cases hr

/-- Shortlex order is transitive. -/
theorem lexLt_trans {u v w : Word} (huv : LexLt u v) (hvw : LexLt v w) : LexLt u w := by
  rcases huv with huv_len | ⟨huv_len, i, hi_eq, hui, hvi⟩
  · rcases hvw with hvw_len | ⟨hvw_len, _⟩
    · exact Or.inl (Nat.lt_trans huv_len hvw_len)
    · exact Or.inl (hvw_len ▸ huv_len)
  · rcases hvw with hvw_len | ⟨hvw_len, j, hj_eq, hvj, hwj⟩
    · exact Or.inl (huv_len ▸ hvw_len)
    · right
      refine ⟨huv_len.trans hvw_len, ?_⟩
      by_cases hij : i.val ≤ j.val
      · refine ⟨i, fun k hk ↦ ?_, hui, ?_⟩
        · have hk_lt_j : k.cast huv_len < j := Nat.lt_of_lt_of_le hk hij
          exact (hi_eq k hk).trans (hj_eq (k.cast huv_len) hk_lt_j)
        · by_cases heq : i.val = j.val
          · have hij' : i.cast huv_len = j := Fin.ext heq
            rw [← hij'] at hwj
            exact hwj
          · have hlt : i.cast huv_len < j := Nat.lt_of_le_of_ne hij heq
            exact (hj_eq (i.cast huv_len) hlt).symm.trans hvi
      · have hji : j.val < i.val := Nat.not_le.mp hij
        let j' : Fin u.len := ⟨j.val, by omega⟩
        refine ⟨j', fun k hk ↦ ?_, ?_, hwj⟩
        · have hk' : k < i := hk.trans hji
          exact (hi_eq k hk').trans (hj_eq (k.cast huv_len) hk)
        · have hj'_eq : j'.cast huv_len = j := Fin.ext rfl
          have h := hi_eq j' hji
          rw [hj'_eq, hvj] at h
          exact h

/-- Shortlex order satisfies trichotomy on $\Sigma^+$. -/
theorem lexLt_trichotomy (v w : Word) : LexLt v w ∨ v = w ∨ LexLt w v := by
  by_cases hlt : v.len < w.len
  · exact Or.inl (Or.inl hlt)
  by_cases hgt : w.len < v.len
  · exact Or.inr (Or.inr (Or.inl hgt))
  have hlen : v.len = w.len := Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
  by_cases hall : ∀ i : Fin v.len, v.charAt i = w.charAt (i.cast hlen)
  · exact Or.inr (Or.inl (ext_of_len_eq hlen hall))
  · push Not at hall
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < v.len, v.charAt ⟨k, hk⟩ ≠ w.charAt ⟨k, hlen ▸ hk⟩
    have hex : ∃ k, P k := by
      obtain ⟨i, hi⟩ := hall
      exact ⟨i.val, i.isLt, hi⟩
    classical
    let k := Nat.find hex
    obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex
    let i : Fin v.len := ⟨k, hk_lt⟩
    have hprev : ∀ j : Fin v.len, j < i → v.charAt j = w.charAt (j.cast hlen) := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj ⟨j.isLt, hne⟩
    cases hvi : v.charAt i <;> cases hwi : w.charAt (i.cast hlen)
    · exact absurd (hvi.trans hwi.symm) hk_ne
    · exact Or.inl (Or.inr ⟨hlen, i, hprev, hvi, hwi⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hlen.symm, i.cast hlen, fun j hj ↦
        (hprev (j.cast hlen.symm) hj).symm, hwi, hvi⟩))
    · exact absurd (hvi.trans hwi.symm) hk_ne

/-- Shortlex order on $\Sigma^+$ is well-founded (every nonempty set of words has a least
element). -/
theorem wellFounded_lexLt : WellFounded LexLt := by
  refine ⟨fun w ↦ ?_⟩
  have hlen : ∀ m : ℕ, ∀ u : Word, u.len = m → Acc LexLt u := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · intro u hu
        exact absurd hu u.len_pos.ne'
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        let R : {u : Word // u.len = n + 1} → {u : Word // u.len = n + 1} → Prop :=
          fun u₁ u₂ ↦ LexLt u₁.1 u₂.1
        have hirr : Std.Irrefl R := ⟨fun u h ↦ lexLt_irrefl u.1 h⟩
        have htr : IsTrans {u : Word // u.len = n + 1} R :=
          ⟨fun _ _ _ hab hbc ↦ lexLt_trans hab hbc⟩
        have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
        suffices ∀ z : {u : Word // u.len = n + 1}, Acc R z → Acc LexLt z.1 from
          fun u hu ↦ this ⟨u, hu⟩ (hwf.apply ⟨u, hu⟩)
        intro z hz
        induction hz with
        | intro z _ ihR =>
          refine Acc.intro z.1 fun y hy ↦ ?_
          rcases hy with hlt | ⟨hlen_eq, rest⟩
          · exact ih y.len (z.2 ▸ hlt) y rfl
          · exact ihR ⟨y, hlen_eq.trans z.2⟩ (Or.inr ⟨hlen_eq, rest⟩)
  exact hlen w.len w rfl

end Word

/-! ### Relational Word Vocabulary and Canonical `FirstOrder.Language` Structure -/

/-- The relational signature $\tau_\Sigma = \{<, P_l, P_r\}$ of finite $\Sigma$-words:
unary predicates indexed by `Letter` ($P_l, P_r$) and one binary strict-order relation $<$. -/
def wordLanguage : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Letter
    | 2 => Unit
    | 0 => PEmpty
    | _ + 3 => PEmpty

namespace wordLanguage

/-- `wordLanguage` has no function symbols and is therefore relational. -/
instance instIsRelational : FirstOrder.Language.IsRelational wordLanguage :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- `Σ l, wordLanguage.Relations l` is finite (cardinality `3`). -/
instance instFiniteRelations : Finite (Σ l, wordLanguage.Relations l) := by
  refine Finite.of_equiv (Letter ⊕ Unit)
    { toFun := fun
        | .inl a => ⟨1, a⟩
        | .inr () => ⟨2, ()⟩
      invFun := fun
        | ⟨0, r⟩ => r.elim
        | ⟨1, a⟩ => .inl a
        | ⟨2, ()⟩ => .inr ()
        | ⟨_ + 3, r⟩ => r.elim
      left_inv := fun
        | .inl _ => rfl
        | .inr () => rfl
      right_inv := fun
        | ⟨0, r⟩ => r.elim
        | ⟨1, _⟩ => rfl
        | ⟨2, ()⟩ => rfl
        | ⟨_ + 3, r⟩ => r.elim }

end wordLanguage

/-- Canonical `wordLanguage`-structure associated to a nonempty word $w \in \Sigma^+$ on the
position set `Fin w.len`. -/
@[instance_reducible]
def Word.toStructure (w : Word) : wordLanguage.Structure (Fin w.len) where
  funMap f := f.elim
  RelMap {n} r x :=
    match n, r with
    | 1, a => w.charAt (x 0) = a
    | 2, () => x 0 < x 1
    | 0, r => r.elim
    | _ + 3, r => r.elim

end Papers.arxiv_2202_10180
