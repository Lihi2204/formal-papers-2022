module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.BasicRelations

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists

/-!
# Defining Kleene stars of fixed-length languages (Section 3, Step I)

This module formalizes Step I of Section 3 of Baumann–Ganardi–Thinniyam–Zetzsche:

* Separator-delimited block concatenation `joinSep` and its injectivity and subword decomposition.
* The introductory example (`abba-example-1`, `abba-example-2`) characterizing `{ab, ba}` and
  `{ab#, ba#}*`.
* **Lemma `lem:x-rep`**: representing any nonempty fixed-length set `X ⊆ A^{=ℓ}` as
  `A^{≥ ℓ} ∩ ⋂_{p ∈ P} p↓`.
* **Lemma `lem:x-star`**: `Σ₁`-definability of `(X # Y #)*` and `X*` over `basicConsts B`
  (and hence over `B`) when `# ∈ B \ A`.
-/

public section

namespace Papers.arxiv_2210_15642

/-! ### Separator-delimited blocks -/

section JoinSep

variable {A : Type*}

/-- Concatenate blocks separated (and terminated) by a delimiter `sep`:
`joinSep sep [b₁, ..., bₙ] = b₁ ++ [sep] ++ ... ++ bₙ ++ [sep]`. -/
def joinSep (sep : A) (bs : List (List A)) : List A :=
  (bs.map (· ++ [sep])).flatten

@[simp]
theorem joinSep_nil (sep : A) : joinSep sep [] = [] := by
  simp [joinSep]

@[simp]
theorem joinSep_cons (sep : A) (b : List A) (bs : List (List A)) :
    joinSep sep (b :: bs) = b ++ [sep] ++ joinSep sep bs := by
  simp [joinSep]

theorem joinSep_append (sep : A) (bs₁ bs₂ : List (List A)) :
    joinSep sep (bs₁ ++ bs₂) = joinSep sep bs₁ ++ joinSep sep bs₂ := by
  simp [joinSep, List.map_append, List.flatten_append]

theorem joinSep_length (sep : A) (bs : List (List A)) :
    (joinSep sep bs).length = (bs.map List.length).sum + bs.length := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    simp only [joinSep_cons, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.sum_cons, ih]
    omega

theorem count_joinSep [DecidableEq A] (sep : A) {bs : List (List A)}
    (hbs : ∀ b ∈ bs, sep ∉ b) :
    (joinSep sep bs).count sep = bs.length := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    have hb : sep ∉ b := hbs b List.mem_cons_self
    have ht : ∀ x ∈ t, sep ∉ x := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    simp [joinSep_cons, List.count_append, List.count_eq_zero.mpr hb, ih ht]

theorem joinSep_mem_subalphabet {B : Set A} {sep : A} (hsep : sep ∈ B) {bs : List (List A)}
    (hbs : ∀ b ∈ bs, b ∈ Subalphabet B) :
    joinSep sep bs ∈ Subalphabet B := by
  induction bs with
  | nil => simp [nil_mem_subalphabet]
  | cons b t ih =>
    rw [joinSep_cons]
    exact append_mem_subalphabet.mpr
      ⟨append_mem_subalphabet.mpr
        ⟨hbs b List.mem_cons_self, singleton_mem_subalphabet.mpr hsep⟩,
       ih fun x hx => hbs x (List.mem_cons_of_mem _ hx)⟩

private theorem append_sep_inj {sep : A} {u₁ u₂ s₁ s₂ : List A}
    (hu₁ : sep ∉ u₁) (hu₂ : sep ∉ u₂)
    (heq : u₁ ++ [sep] ++ s₁ = u₂ ++ [sep] ++ s₂) :
    u₁ = u₂ ∧ s₁ = s₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) hu₂
  | cons a as ih =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) hu₁
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htl⟩
      obtain ⟨h1, h2⟩ := ih (fun h => hu₁ (List.mem_cons_of_mem _ h))
        (fun h => hu₂ (List.mem_cons_of_mem _ h)) htl
      exact ⟨congrArg (a :: ·) h1, h2⟩

theorem joinSep_injective {sep : A} {bs₁ bs₂ : List (List A)}
    (h₁ : ∀ b ∈ bs₁, sep ∉ b) (h₂ : ∀ b ∈ bs₂, sep ∉ b)
    (heq : joinSep sep bs₁ = joinSep sep bs₂) : bs₁ = bs₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => rfl
    | cons b t =>
      simp only [joinSep_nil, joinSep_cons] at heq
      have hlen := congrArg List.length heq
      simp at hlen
  | cons b₁ t₁ ih =>
    cases bs₂ with
    | nil =>
      simp only [joinSep_nil, joinSep_cons] at heq
      have hlen := congrArg List.length heq
      simp at hlen
    | cons b₂ t₂ =>
      simp only [joinSep_cons] at heq
      obtain ⟨hb, ht⟩ := append_sep_inj (h₁ b₁ List.mem_cons_self) (h₂ b₂ List.mem_cons_self) heq
      subst hb
      congr 1
      exact ih (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) ht

theorem sublist_joinSep_of_forall₂ {sep : A} {us vs : List (List A)}
    (h : List.Forall₂ List.Sublist us vs) :
    (joinSep sep us).Sublist (joinSep sep vs) := by
  induction h with
  | nil => simp
  | cons hhead _ ih =>
    simp only [joinSep_cons]
    exact (hhead.append (List.Sublist.refl [sep])).append ih

/-- Any subword `w ≼ joinSep sep vs` with the same number of `sep`-occurrences decomposes as
`w = joinSep sep us` with blockwise subword relations `us[i] ≼ vs[i]`. -/
theorem exists_joinSep_of_sublist_of_count_eq [DecidableEq A] {sep : A}
    {w : List A} {vs : List (List A)}
    (hvs : ∀ v ∈ vs, sep ∉ v) (hsub : w.Sublist (joinSep sep vs))
    (hcnt : w.count sep = vs.length) :
    ∃ us : List (List A), w = joinSep sep us ∧ (∀ u ∈ us, sep ∉ u) ∧
      List.Forall₂ List.Sublist us vs := by
  induction vs generalizing w with
  | nil =>
    simp only [joinSep_nil, List.sublist_nil] at hsub
    exact ⟨[], by simp [hsub], by simp, List.Forall₂.nil⟩
  | cons v vs' ih =>
    have hv : sep ∉ v := hvs v List.mem_cons_self
    have hvs' : ∀ x ∈ vs', sep ∉ x := fun x hx => hvs x (List.mem_cons_of_mem _ hx)
    rw [joinSep_cons, List.append_assoc, List.singleton_append] at hsub
    obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.sublist_append_iff.mp hsub
    have hw₁_no : sep ∉ w₁ := fun h => hv (hw₁.subset h)
    have hw₂_cnt : w₂.count sep = vs'.length + 1 := by
      rw [List.count_append, List.count_eq_zero.mpr hw₁_no, Nat.zero_add] at hcnt
      simpa using hcnt
    cases hw₂ with
    | cons _ hskip =>
      have hle : w₂.count sep ≤ (joinSep sep vs').count sep := hskip.count_le sep
      rw [count_joinSep sep hvs'] at hle
      omega
    | cons_cons _ htail =>
      rename_i w₃
      have hw₃_cnt : w₃.count sep = vs'.length := by
        simpa [List.count_cons] using hw₂_cnt
      obtain ⟨us', rfl, hus'_no, hfa⟩ := ih hvs' htail hw₃_cnt
      refine ⟨w₁ :: us', by simp [joinSep_cons], ?_, List.Forall₂.cons hw₁ hfa⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hw₁_no
      · exact hus'_no u hu'

theorem joinSep_wordPow_pair (sep : A) (p q : List A) (n : ℕ) :
    wordPow (p ++ [sep] ++ q ++ [sep]) n = joinSep sep (wordPow [p, q] n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordPow_succ, wordPow_succ, joinSep_append, ih]
    simp [joinSep_cons, List.append_assoc]

theorem joinSep_replicate (sep : A) (p : List A) (n : ℕ) :
    wordPow (p ++ [sep]) n = joinSep sep (List.replicate n p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordPow_succ, List.replicate_succ, joinSep_cons, ih]

theorem proj_joinSep_of_not_mem {B : Set A} [DecidablePred (· ∈ B)] {sep : A}
    (hsep : sep ∉ B) {bs : List (List A)} (hbs : ∀ b ∈ bs, b ∈ Subalphabet B) :
    proj B (joinSep sep bs) = bs.flatten := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    rw [joinSep_cons, proj_append, proj_append,
      proj_eq_self_of_mem_subalphabet (hbs b List.mem_cons_self),
      proj_singleton_of_not_mem hsep, List.append_nil,
      ih fun x hx => hbs x (List.mem_cons_of_mem _ hx), List.flatten_cons]

private theorem sum_le_mul_of_forall_le {α : Type*} (f : α → ℕ) (c : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ c * l.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := sum_le_mul_of_forall_le f c xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem forall_eq_of_sum_eq_mul {α : Type*} (f : α → ℕ) (c : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ c) → (l.map f).sum = c * l.length → ∀ x ∈ l, f x = c
  | [], _, _, _, hx => by simp at hx
  | x :: xs, hle, hsum, y, hy => by
    have hx := hle x List.mem_cons_self
    have hxs_le := fun z hz => hle z (List.mem_cons_of_mem _ hz)
    have hxs_sum := sum_le_mul_of_forall_le f c xs hxs_le
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at hsum
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact forall_eq_of_sum_eq_mul f c xs hxs_le (by omega) y hy'

private theorem forall₂_replicate_iff {α : Type*} {R : α → α → Prop} {v : α} :
    ∀ {n : ℕ} {us : List α},
      List.Forall₂ R us (List.replicate n v) ↔ us.length = n ∧ ∀ u ∈ us, R u v
  | 0, [] => by simp
  | 0, _ :: _ => by simp
  | n + 1, [] => by simp
  | n + 1, u :: us => by
    simp only [List.replicate_succ, List.forall₂_cons, List.length_cons, Nat.add_right_cancel_iff,
      List.mem_cons, forall_eq_or_imp]
    rw [forall₂_replicate_iff]
    tauto

end JoinSep

/-! ### Introductory example (`abba-example-1` and `abba-example-2`) -/

section AbbaExample

variable {A : Type*}

/-- Equation `abba-example-1` (Section 3, Step I):
`u ∈ {ab, ba} ↔ u ≼ bab ∧ u ≼ aba ∧ |u| ≥ 2`. -/
theorem mem_ab_ba_iff {a b : A} (hab : a ≠ b) (u : List A) :
    u ∈ ({[a, b], [b, a]} : Set (List A)) ↔
      u.Sublist [b, a, b] ∧ u.Sublist [a, b, a] ∧ 2 ≤ u.length := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨List.Sublist.cons b (List.Sublist.refl [a, b]),
        List.Sublist.cons_cons a (List.Sublist.cons_cons b (List.nil_sublist [a])), by simp⟩
    · exact ⟨List.Sublist.cons_cons b (List.Sublist.cons_cons a (List.nil_sublist [b])),
        List.Sublist.cons a (List.Sublist.refl [b, a]), by simp⟩
  · rintro ⟨h1, h2, hlen⟩
    have hle : u.length ≤ 3 := h1.length_le
    have hne3 : u.length ≠ 3 := by
      intro h3
      have hu1 : u = [b, a, b] := h1.eq_of_length h3
      have hu2 : u = [a, b, a] := h2.eq_of_length h3
      exact hab ((List.cons.inj (hu2.symm.trans hu1)).1)
    have hlen2 : u.length = 2 := by omega
    rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
    · simp at hlen2
    · simp at hlen2
    · have hsub1 : [x, y].Sublist [b, a, b] := h1
      have hsub2 : [x, y].Sublist [a, b, a] := h2
      have hxy1 : (x = b ∧ y = a) ∨ (x = b ∧ y = b) ∨ (x = a ∧ y = b) := by
        cases hsub1 with
        | cons _ h =>
          have heq := h.eq_of_length rfl
          exact Or.inr (Or.inr (by simpa using heq))
        | cons_cons _ h =>
          cases h with
          | cons _ h' =>
            have heq := h'.eq_of_length rfl
            exact Or.inr (Or.inl ⟨rfl, by simpa using heq⟩)
          | cons_cons _ _ => exact Or.inl ⟨rfl, rfl⟩
      have hxy2 : (x = a ∧ y = b) ∨ (x = a ∧ y = a) ∨ (x = b ∧ y = a) := by
        cases hsub2 with
        | cons _ h =>
          have heq := h.eq_of_length rfl
          exact Or.inr (Or.inr (by simpa using heq))
        | cons_cons _ h =>
          cases h with
          | cons _ h' =>
            have heq := h'.eq_of_length rfl
            exact Or.inr (Or.inl ⟨rfl, by simpa using heq⟩)
          | cons_cons _ _ => exact Or.inl ⟨rfl, rfl⟩
      rcases hxy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr rfl
      · rcases hxy2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h.symm hab
        · exact absurd h.symm hab
        · exact absurd h.symm hab
      · exact Or.inl rfl
    · simp at hlen2

/-- Equation `abba-example-2` (Section 3, Step I):
`w ∈ {ab#, ba#}* ↔ ∃ n, w ≼ (aba#)^n ∧ w ≼ (bab#)^n ∧ |w|_# = n ∧ |w| = 3n`. -/
theorem mem_ab_ba_sep_kstar_iff [DecidableEq A] {a b sep : A}
    (hab : a ≠ b) (has : a ≠ sep) (hbs : b ≠ sep) (w : List A) :
    w ∈ KStar.kstar ({[a, b, sep], [b, a, sep]} : Language A) ↔
      ∃ n : ℕ, w.Sublist (wordPow [a, b, a, sep] n) ∧ w.Sublist (wordPow [b, a, b, sep] n) ∧
        w.count sep = n ∧ w.length = 3 * n := by
  constructor
  · intro hw
    rw [Language.mem_kstar] at hw
    obtain ⟨L, rfl, hL⟩ := hw
    refine ⟨L.length, ?_, ?_, ?_, ?_⟩
    · induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatten_cons, List.length_cons, wordPow_succ]
        refine List.Sublist.append ?_ (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))
        rcases hL x List.mem_cons_self with rfl | rfl
        · exact List.Sublist.cons_cons a (List.Sublist.cons_cons b
            (List.Sublist.cons a (List.Sublist.refl [sep])))
        · exact List.Sublist.cons a (List.Sublist.refl [b, a, sep])
    · induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatten_cons, List.length_cons, wordPow_succ]
        refine List.Sublist.append ?_ (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))
        rcases hL x List.mem_cons_self with rfl | rfl
        · exact List.Sublist.cons b (List.Sublist.refl [a, b, sep])
        · exact List.Sublist.cons_cons b (List.Sublist.cons_cons a
            (List.Sublist.cons b (List.Sublist.refl [sep])))
    · induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatten_cons, List.count_append, List.length_cons,
          ih fun y hy => hL y (List.mem_cons_of_mem _ hy)]
        rcases hL x List.mem_cons_self with rfl | rfl <;> simp [has, hbs] <;> omega
    · induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatten_cons, List.length_append, List.length_cons,
          ih fun y hy => hL y (List.mem_cons_of_mem _ hy)]
        rcases hL x List.mem_cons_self with rfl | rfl <;> simp <;> omega
  · rintro ⟨n, haba, hbab, hcnt, hlen⟩
    rw [show [a, b, a, sep] = [a, b, a] ++ [sep] from rfl, joinSep_replicate] at haba
    rw [show [b, a, b, sep] = [b, a, b] ++ [sep] from rfl, joinSep_replicate] at hbab
    have hno1 : ∀ v ∈ List.replicate n [a, b, a], sep ∉ v := fun v hv => by
      rw [(List.mem_replicate.mp hv).2]; simp [has.symm, hbs.symm]
    have hno2 : ∀ v ∈ List.replicate n [b, a, b], sep ∉ v := fun v hv => by
      rw [(List.mem_replicate.mp hv).2]; simp [has.symm, hbs.symm]
    obtain ⟨us, rfl, hus_no, hfa1⟩ :=
      exists_joinSep_of_sublist_of_count_eq hno1 haba (by simpa using hcnt)
    obtain ⟨us', heq', hus'_no, hfa2⟩ :=
      exists_joinSep_of_sublist_of_count_eq hno2 hbab (by simpa using hcnt)
    have hus_eq : us = us' := joinSep_injective hus_no hus'_no heq'
    subst hus_eq
    obtain ⟨hus_len, hsub1⟩ := forall₂_replicate_iff.mp hfa1
    obtain ⟨_, hsub2⟩ := forall₂_replicate_iff.mp hfa2
    have hle2 : ∀ u ∈ us, u.length ≤ 2 := by
      intro u hu
      by_contra hgt
      rcases (mem_ab_ba_iff hab u).mpr ⟨hsub2 u hu, hsub1 u hu, by omega⟩ with rfl | rfl <;>
        simp at hgt
    have hsum_eq : (us.map List.length).sum = 2 * us.length := by
      have := joinSep_length sep us
      omega
    have hall2 : ∀ u ∈ us, u.length = 2 := forall_eq_of_sum_eq_mul List.length 2 us hle2 hsum_eq
    rw [Language.mem_kstar]
    refine ⟨us.map (· ++ [sep]), rfl, ?_⟩
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rcases (mem_ab_ba_iff hab u).mpr ⟨hsub2 u hu, hsub1 u hu, by rw [hall2 u hu]⟩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end AbbaExample

/-! ### Step I: Lemma `lem:x-rep` and Lemma `lem:x-star` -/

section StepOne

variable {A : Type*}

private theorem snoc_zero1 (v : Fin 1 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 0 = v 0 :=
  Fin.snoc_castSucc (α := fun _ => List A) w v 0

private theorem snoc_last1 (v : Fin 1 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 1 = w :=
  Fin.snoc_last (α := fun _ => List A) w v

/-- The excluding word `p_u` from the proof of Lemma `lem:x-rep`:
for `u = a₁ ⋯ a_k` (`k ≥ 1`) and a list `wA` containing every letter of `A`,
`p_u` avoids `u` as a subword while containing every `v ∈ A^{≤ k} \ {u}`. -/
private def excludeWord [DecidableEq A] (wA : List A) : List A → List A
  | [] => []
  | [a] => wA.filter (· ≠ a) ++ wA.filter (· ≠ a)
  | a :: b :: t =>
      wA.filter (· ≠ a) ++ wA.filter (· ≠ a) ++ [a] ++ excludeWord wA (b :: t)

private theorem excludeWord_mem_subalphabet [DecidableEq A] {B : Set A} {wA : List A}
    (hwA : wA ∈ Subalphabet B) {u : List A} (hu : u ∈ Subalphabet B) :
    excludeWord wA u ∈ Subalphabet B := by
  induction u with
  | nil => simp [excludeWord, nil_mem_subalphabet]
  | cons a t ih =>
    have ha : a ∈ B := (cons_mem_subalphabet.mp hu).1
    have ht : t ∈ Subalphabet B := (cons_mem_subalphabet.mp hu).2
    have hfilt : wA.filter (· ≠ a) ∈ Subalphabet B :=
      sublist_mem_subalphabet List.filter_sublist hwA
    cases t with
    | nil => exact append_mem_subalphabet.mpr ⟨hfilt, hfilt⟩
    | cons b bs =>
      simp only [excludeWord]
      exact append_mem_subalphabet.mpr
        ⟨append_mem_subalphabet.mpr
          ⟨append_mem_subalphabet.mpr ⟨hfilt, hfilt⟩, singleton_mem_subalphabet.mpr ha⟩,
         ih ht⟩

private theorem not_sublist_excludeWord [DecidableEq A] (wA : List A) :
    ∀ u : List A, u ≠ [] → ¬ u.Sublist (excludeWord wA u)
  | [], h => absurd rfl h
  | [a], _ => by
    intro hsub
    have ha : a ∈ wA.filter (· ≠ a) ++ wA.filter (· ≠ a) := hsub.subset (by simp)
    simp at ha
  | a :: b :: t, _ => by
    intro hsub
    simp only [excludeWord] at hsub
    have hno : a ∉ wA.filter (· ≠ a) ++ wA.filter (· ≠ a) := by simp
    rw [List.append_assoc, List.singleton_append] at hsub
    obtain ⟨u₁, u₂, heq, hu₁, hu₂⟩ := List.sublist_append_iff.mp hsub
    cases u₁ with
    | nil =>
      simp only [List.nil_append] at heq
      subst heq
      cases hu₂ with
      | cons _ hskip =>
        exact not_sublist_excludeWord wA (b :: t) (by simp)
          ((List.sublist_cons_self a (b :: t)).trans hskip)
      | cons_cons _ htail =>
        exact not_sublist_excludeWord wA (b :: t) (by simp) htail
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact hno (hu₁.subset List.mem_cons_self)

private theorem sublist_univBlocks_excludeWord [DecidableEq A] {B : Set A} {wA : List A}
    (hwA : ∀ c ∈ B, c ∈ wA) :
    ∀ (a : A) (u : List A), u ≠ [] → ∀ v : List A,
      v ∈ Subalphabet B → v.length ≤ u.length →
      v.Sublist (wA.filter (· ≠ a) ++ [a] ++ excludeWord wA u) := by
  intro a u hu
  induction u generalizing a with
  | nil => exact absurd rfl hu
  | cons a' t ih =>
    intro v hv hlen
    cases v with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hx : x ∈ B := (cons_mem_subalphabet.mp hv).1
      have hxs : xs ∈ Subalphabet B := (cons_mem_subalphabet.mp hv).2
      have hx_in : [x].Sublist (wA.filter (· ≠ a) ++ [a]) := by
        rw [List.singleton_sublist, List.mem_append]
        by_cases hxa : x = a
        · exact Or.inr (by simp [hxa])
        · exact Or.inl (List.mem_filter.mpr ⟨hwA x hx, decide_eq_true hxa⟩)
      cases t with
      | nil =>
        cases xs with
        | nil => exact hx_in.trans (List.sublist_append_left _ _)
        | cons _ _ => simp at hlen
      | cons b bs =>
        simp only [excludeWord]
        have htail : xs.Sublist (wA.filter (· ≠ a') ++ [a'] ++ excludeWord wA (b :: bs)) :=
          ih a' (by simp) xs hxs (by simp at hlen; omega)
        have hstep : (wA.filter (· ≠ a') ++ [a'] ++ excludeWord wA (b :: bs)).Sublist
            (wA.filter (· ≠ a') ++ wA.filter (· ≠ a') ++ [a'] ++ excludeWord wA (b :: bs)) := by
          rw [List.append_assoc, List.append_assoc]
          exact (List.sublist_append_right _ _).append (List.Sublist.refl _)
        rw [show x :: xs = [x] ++ xs from rfl]
        exact hx_in.append (htail.trans hstep)

private theorem sublist_excludeWord_of_ne [DecidableEq A] {B : Set A} {wA : List A}
    (hwA : ∀ c ∈ B, c ∈ wA) :
    ∀ (u v : List A), u ≠ [] → v ∈ Subalphabet B → v.length ≤ u.length → v ≠ u →
      v.Sublist (excludeWord wA u) := by
  intro u
  induction u with
  | nil => intro _ h; exact absurd rfl h
  | cons a t ih =>
    intro v _ hv hlen hne
    cases v with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hx : x ∈ B := (cons_mem_subalphabet.mp hv).1
      have hxs : xs ∈ Subalphabet B := (cons_mem_subalphabet.mp hv).2
      cases t with
      | nil =>
        cases xs with
        | nil =>
          have hxa : x ≠ a := fun h => hne (by rw [h])
          simp only [excludeWord]
          exact (List.singleton_sublist.mpr
            (List.mem_filter.mpr ⟨hwA x hx, decide_eq_true hxa⟩)).trans
            (List.sublist_append_left _ _)
        | cons _ _ => simp at hlen
      | cons b bs =>
        simp only [excludeWord]
        by_cases hxa : x = a
        · subst x
          have hxs_ne : xs ≠ b :: bs := fun h => hne (by rw [h])
          have htail := ih xs (by simp) hxs (by simp at hlen; omega) hxs_ne
          have h1 : (a :: xs).Sublist ([a] ++ excludeWord wA (b :: bs)) :=
            List.Sublist.cons_cons a htail
          rw [List.append_assoc]
          exact h1.trans (List.sublist_append_right _ _)
        · have hx_in : [x].Sublist (wA.filter (· ≠ a)) :=
            List.singleton_sublist.mpr (List.mem_filter.mpr ⟨hwA x hx, decide_eq_true hxa⟩)
          have htail := sublist_univBlocks_excludeWord hwA a (b :: bs) (by simp) xs hxs
            (by simp at hlen; omega)
          rw [show x :: xs = [x] ++ xs from rfl, List.append_assoc, List.append_assoc]
          simpa [List.append_assoc] using hx_in.append htail

/-- Finset of all words of exact length `ℓ` over a finite subalphabet `s`. -/
private def wordsOfLen [DecidableEq A] (s : Finset A) : ℕ → Finset (List A)
  | 0 => {[]}
  | ℓ + 1 => s.biUnion fun a => (wordsOfLen s ℓ).image (a :: ·)

private theorem mem_wordsOfLen [DecidableEq A] {s : Finset A} {ℓ : ℕ} {w : List A} :
    w ∈ wordsOfLen s ℓ ↔ (∀ c ∈ w, c ∈ s) ∧ w.length = ℓ := by
  induction ℓ generalizing w with
  | zero =>
    simp only [wordsOfLen, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, hlen⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ ℓ ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨ht_mem, ht_len⟩ := ih.mp ht
      refine ⟨fun c hc => ?_, by simp [ht_len]⟩
      rcases List.mem_cons.mp hc with rfl | hct
      · exact ha
      · exact ht_mem c hct
    · rintro ⟨hw, hlen⟩
      cases w with
      | nil => simp at hlen
      | cons a t =>
        refine ⟨a, hw a List.mem_cons_self, t, ih.mpr ⟨fun c hc => hw c (List.mem_cons_of_mem _ hc),
          by simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; exact hlen⟩, rfl⟩

/-- Subalphabet form of **Lemma `lem:x-rep`** (Section 3, Step I):
every nonempty set `X ⊆ A^{=ℓ}` (with `A ⊆ B` finite) equals
`A* ∩ B^{≥ ℓ} ∩ ⋂_{p ∈ P} p↓` for a nonempty finite set `P ⊆ A*`. -/
theorem exists_finset_subword_rep_subalphabet [Finite A] {B : Set A} {ℓ : ℕ} {X : Set (List A)}
    (hXB : ∀ x ∈ X, x ∈ Subalphabet B) (hXne : X.Nonempty) (hXlen : ∀ x ∈ X, x.length = ℓ) :
    ∃ P : Finset (List A), P.Nonempty ∧ (∀ p ∈ P, p ∈ Subalphabet B) ∧
      ∀ u : List A, u ∈ X ↔ u ∈ Subalphabet B ∧ ℓ ≤ u.length ∧ ∀ p ∈ P, u.Sublist p := by
  classical
  have := Fintype.ofFinite A
  cases ℓ with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hXne
    have hx₀_nil : x₀ = [] := List.eq_nil_of_length_eq_zero (hXlen x₀ hx₀)
    subst hx₀_nil
    refine ⟨{[]}, Finset.singleton_nonempty [], fun p hp => by
      rw [Finset.mem_singleton.mp hp]; exact nil_mem_subalphabet B, fun u => ?_⟩
    simp only [Finset.mem_singleton, forall_eq, List.sublist_nil, Nat.zero_le, true_and]
    constructor
    · intro hu; exact ⟨hXB u hu, List.eq_nil_of_length_eq_zero (hXlen u hu)⟩
    · rintro ⟨_, rfl⟩; exact hx₀
  | succ ℓ' =>
    obtain ⟨x₀, hx₀⟩ := hXne
    have hx₀_len : x₀.length = ℓ' + 1 := hXlen x₀ hx₀
    obtain ⟨a₀, _, ha₀_eq⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < x₀.length))
    have ha₀B : a₀ ∈ B := (cons_mem_subalphabet.mp (ha₀_eq ▸ hXB x₀ hx₀)).1
    let sB : Finset A := Finset.univ.filter (· ∈ B)
    let wB : List A := sB.toList
    have hwB_sub : wB ∈ Subalphabet B := mem_subalphabet_iff.mpr fun c hc => by
      have := Finset.mem_toList.mp hc
      exact (Finset.mem_filter.mp this).2
    have hwB_all : ∀ c ∈ B, c ∈ wB := fun c hc =>
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
    let bad : Finset (List A) :=
      (wordsOfLen sB (ℓ' + 1)).filter (· ∉ X) ∪ wordsOfLen sB (ℓ' + 2)
    let P : Finset (List A) := bad.image (excludeWord wB)
    have hrep_in : List.replicate (ℓ' + 2) a₀ ∈ bad := by
      refine Finset.mem_union_right _ (mem_wordsOfLen.mpr ⟨fun c hc => ?_, by simp⟩)
      rw [(List.mem_replicate.mp hc).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀B⟩
    refine ⟨P, ⟨excludeWord wB (List.replicate (ℓ' + 2) a₀), Finset.mem_image_of_mem _ hrep_in⟩,
      ?_, ?_⟩
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have huB : u ∈ Subalphabet B := mem_subalphabet_iff.mpr fun c hc => by
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact (Finset.mem_filter.mp ((mem_wordsOfLen.mp (Finset.mem_filter.mp h1).1).1 c hc)).2
        · exact (Finset.mem_filter.mp ((mem_wordsOfLen.mp h2).1 c hc)).2
      exact excludeWord_mem_subalphabet hwB_sub huB
    · intro u
      constructor
      · intro huX
        refine ⟨hXB u huX, le_of_eq (hXlen u huX).symm, fun p hp => ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        rcases Finset.mem_union.mp hv with h1 | h2
        · obtain ⟨hv_len, hv_notX⟩ := Finset.mem_filter.mp h1
          have hvlen : v.length = ℓ' + 1 := (mem_wordsOfLen.mp hv_len).2
          have hne : u ≠ v := fun heq => hv_notX (heq ▸ huX)
          exact sublist_excludeWord_of_ne hwB_all v u
            (List.ne_nil_of_length_pos (by omega : 0 < v.length))
            (hXB u huX) (by rw [hXlen u huX, hvlen]) hne
        · have hvlen : v.length = ℓ' + 2 := (mem_wordsOfLen.mp h2).2
          have hne : u ≠ v := fun heq => by
            have := congrArg List.length heq
            have := hXlen u huX
            omega
          exact sublist_excludeWord_of_ne hwB_all v u
            (List.ne_nil_of_length_pos (by omega : 0 < v.length))
            (hXB u huX) (by rw [hXlen u huX, hvlen]; omega) hne
      · rintro ⟨huB, hulen, hsub⟩
        have hle : u.length ≤ ℓ' + 1 := by
          by_contra hgt
          let v := u.take (ℓ' + 2)
          have hv_sub : v.Sublist u := List.take_sublist _ _
          have hv_mem : v ∈ bad := by
            refine Finset.mem_union_right _ (mem_wordsOfLen.mpr ⟨fun c hc => ?_, ?_⟩)
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, mem_subalphabet_iff.mp huB c (hv_sub.subset hc)⟩
            · simp [v]; omega
          have hcontra : v.Sublist (excludeWord wB v) :=
            hv_sub.trans (hsub (excludeWord wB v) (Finset.mem_image_of_mem _ hv_mem))
          exact not_sublist_excludeWord wB v
            (List.ne_nil_of_length_pos (by simp [v]; omega)) hcontra
        have heq_len : u.length = ℓ' + 1 := by omega
        by_contra hu_notX
        have hu_bad : u ∈ bad := by
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ⟨?_, heq_len⟩,
            hu_notX⟩)
          intro c hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_subalphabet_iff.mp huB c hc⟩
        exact not_sublist_excludeWord wB u (List.ne_nil_of_length_pos (by omega : 0 < u.length))
          (hsub (excludeWord wB u) (Finset.mem_image_of_mem _ hu_bad))

/-- **Lemma `lem:x-rep`** (Section 3, Step I):
Every nonempty fixed-length set `X ⊆ A^{=ℓ}` can be written as
`X = A^{≥ ℓ} ∩ ⋂_{p ∈ P} p↓` for some finite set `P ⊆ A*`. -/
theorem exists_finset_subword_rep [Finite A] {ℓ : ℕ} {X : Set (List A)}
    (hXne : X.Nonempty) (hXlen : ∀ x ∈ X, x.length = ℓ) :
    ∃ P : Finset (List A),
      ∀ u : List A, u ∈ X ↔ ℓ ≤ u.length ∧ ∀ p ∈ P, u.Sublist p := by
  obtain ⟨P, _, _, hP⟩ := exists_finset_subword_rep_subalphabet (B := Set.univ)
    (fun x _ => mem_subalphabet_iff.mpr fun _ _ => trivial) hXne hXlen
  refine ⟨P, fun u => ?_⟩
  rw [hP u]
  simp [mem_subalphabet_iff]

/-- The paired separator language `{ x ++ [sep] ++ y ++ [sep] | x ∈ X, y ∈ Y }`. -/
def pairSepLang (X Y : Language A) (sep : A) : Language A :=
  { w | ∃ x ∈ X, ∃ y ∈ Y, w = x ++ [sep] ++ y ++ [sep] }

theorem mem_kstar_pairSepLang_iff_joinSep (sep : A) (X Y : Language A) (w : List A) :
    w ∈ KStar.kstar (pairSepLang X Y sep) ↔
      ∃ ps : List (List A × List A),
        (∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ Y) ∧
        w = joinSep sep (ps.flatMap fun p => [p.1, p.2]) := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    induction L with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons z zs ih =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hL z List.mem_cons_self
      obtain ⟨ps, hps, hflat⟩ := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
      refine ⟨(x, y) :: ps, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hx, hy⟩
        · exact hps p hp'
      · simp [List.flatten_cons, hflat, joinSep_cons, List.append_assoc]
  · rintro ⟨ps, hps, rfl⟩
    refine ⟨ps.map fun p => p.1 ++ [sep] ++ p.2 ++ [sep], ?_, ?_⟩
    · clear hps
      induction ps with
      | nil => simp
      | cons p t ih => simp [joinSep_cons, ih, List.append_assoc]
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      exact ⟨p.1, (hps p hp).1, p.2, (hps p hp).2, rfl⟩

private theorem sum_counts_finset_eq_length [Fintype A] [DecidableEq A] {B : Set A}
    [DecidablePred (· ∈ B)] {w : List A} (hw : w ∈ Subalphabet B) :
    (∑ c ∈ Finset.univ.filter (· ∈ B), w.count c) = w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ B := (cons_mem_subalphabet.mp hw).1
    have ht : t ∈ Subalphabet B := (cons_mem_subalphabet.mp hw).2
    have hmem : a ∈ Finset.univ.filter (· ∈ B) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    calc ∑ c ∈ Finset.univ.filter (· ∈ B), (a :: t).count c
        = ∑ c ∈ Finset.univ.filter (· ∈ B), (t.count c + if a == c then 1 else 0) :=
          Finset.sum_congr rfl fun c _ => List.count_cons
      _ = (∑ c ∈ Finset.univ.filter (· ∈ B), t.count c) +
          ∑ c ∈ Finset.univ.filter (· ∈ B), (if a == c then 1 else 0) := Finset.sum_add_distrib
      _ = t.length + 1 := by
          rw [ih ht]
          congr 1
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [beq_iff_eq, Ne.symm hca]
          · intro hna; exact absurd hmem hna
      _ = (a :: t).length := rfl

private theorem sum_counts_joinSep_eq [Fintype A] [DecidableEq A] {B : Set A}
    [DecidablePred (· ∈ B)] {sep : A} (hsep : sep ∉ B) {bs : List (List A)}
    (hbs : ∀ b ∈ bs, b ∈ Subalphabet B) :
    (∑ c ∈ Finset.univ.filter (· ∈ B), (joinSep sep bs).count c) = (bs.map List.length).sum := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    have hb : b ∈ Subalphabet B := hbs b List.mem_cons_self
    have ht : ∀ x ∈ t, x ∈ Subalphabet B := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hsep_zero : ∀ c ∈ Finset.univ.filter (· ∈ B), ([sep] : List A).count c = 0 := by
      intro c hc
      have hcb : c ∈ B := (Finset.mem_filter.mp hc).2
      have hne : sep ≠ c := fun h => hsep (h ▸ hcb)
      simp [hne]
    calc ∑ c ∈ Finset.univ.filter (· ∈ B), (joinSep sep (b :: t)).count c
        = ∑ c ∈ Finset.univ.filter (· ∈ B),
            (b.count c + ([sep] : List A).count c + (joinSep sep t).count c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [joinSep_cons, List.count_append, List.count_append]
      _ = (∑ c ∈ Finset.univ.filter (· ∈ B), b.count c) +
          (∑ c ∈ Finset.univ.filter (· ∈ B), ([sep] : List A).count c) +
          (∑ c ∈ Finset.univ.filter (· ∈ B), (joinSep sep t).count c) := by
          simp [Finset.sum_add_distrib]
      _ = b.length + 0 + (t.map List.length).sum := by
          rw [sum_counts_finset_eq_length hb, Finset.sum_eq_zero hsep_zero, ih ht]
      _ = ((b :: t).map List.length).sum := by simp

private theorem exists_pairs_of_even_list {α : Type*} :
    ∀ (n : ℕ) (us : List α), us.length = 2 * n →
      ∃ ps : List (α × α), ps.length = n ∧ us = ps.flatMap fun p => [p.1, p.2]
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, [_], h => by simp only [List.length_singleton] at h; omega
  | n + 1, x :: y :: t, h => by
    obtain ⟨ps, hlen, rfl⟩ := exists_pairs_of_even_list n t (by simp at h; omega)
    exact ⟨(x, y) :: ps, by simp [hlen], rfl⟩

private theorem forall₂_wordPow_pair_iff {α : Type*} {R : α → α → Prop} {p q : α} :
    ∀ (ps : List (α × α)),
      List.Forall₂ R (ps.flatMap fun z => [z.1, z.2]) (wordPow [p, q] ps.length) ↔
        ∀ z ∈ ps, R z.1 p ∧ R z.2 q
  | [] => by simp
  | (x, y) :: t => by
    simp only [List.flatMap_cons, List.length_cons, wordPow_succ, List.cons_append,
      List.nil_append, List.forall₂_cons, List.mem_cons, forall_eq_or_imp]
    rw [forall₂_wordPow_pair_iff t, and_assoc]

private theorem sum_flatMap_pair_length {α : Type*} (ps : List (List α × List α)) :
    ((ps.flatMap fun p => [p.1, p.2]).map List.length).sum =
      (ps.map fun p => p.1.length + p.2.length).sum := by
  induction ps with
  | nil => simp
  | cons p t ih => simp [ih, Nat.add_assoc]

private theorem length_flatMap_pair {α : Type*} (ps : List (α × α)) :
    (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons _ t ih => simp [ih]; omega

/-- **Lemma `lem:x-star`** (Section 3, Step I, paired version):
for `A ⊆ B` finite, `# ∈ B \ A`, `|B| ≥ 2`, and fixed-length sets `X ⊆ A^{=k}` and `Y ⊆ A^{=ℓ}`,
`(X # Y #)*` is `Σ₁`-definable over `basicConsts B` (and hence over `B`). -/
theorem sigma1_kstar_pair_sep [Fintype A] (hcard : 2 ≤ Fintype.card A)
    {B : Set A} {sep : A} (hsep : sep ∉ B) {k ℓ : ℕ} {X Y : Language A}
    (hX : ∀ x ∈ X, x ∈ Subalphabet B ∧ x.length = k)
    (hY : ∀ y ∈ Y, y ∈ Subalphabet B ∧ y.length = ℓ) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => v 0 ∈ KStar.kstar (pairSepLang X Y sep)) := by
  classical
  by_cases hne : X.Nonempty ∧ Y.Nonempty
  · obtain ⟨hXne, hYne⟩ := hne
    obtain ⟨P, hPne, hPB, hP⟩ := exists_finset_subword_rep_subalphabet
      (fun x hx => (hX x hx).1) hXne (fun x hx => (hX x hx).2)
    obtain ⟨Q, hQne, hQB, hQ⟩ := exists_finset_subword_rep_subalphabet
      (fun y hy => (hY y hy).1) hYne (fun y hy => (hY y hy).2)
    have hPQ : ∀ pq : List A × List A, pq ∈ P ×ˢ Q →
        SigmaDefinableWith (basicConsts A) 1
          (fun v : Fin 1 → List A =>
            ∃ u : List A, (∃ n : ℕ, u = wordPow (pq.1 ++ [sep] ++ pq.2 ++ [sep]) n) ∧
              (v 0).Sublist u ∧ u.count sep = (v 0).count sep) := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hpP, hqQ⟩ := Finset.mem_product.mp hpq
      have hp_no : sep ∉ p := fun h => hsep (mem_subalphabet_iff.mp (hPB p hpP) sep h)
      have hq_no : sep ∉ q := fun h => hsep (mem_subalphabet_iff.mp (hQB q hqQ) sep h)
      have hPow : SigmaDefinableWith (basicConsts A) 1
          (fun v : Fin 1 → List A => ∃ n : ℕ, v 0 = wordPow (p ++ [sep] ++ q ++ [sep]) n) := by
        by_cases hpq_eq : p = q
        · subst hpq_eq
          have hprim : IsPrimitive (p ++ [sep]) := isPrimitive_of_count_eq_one (c := sep) (by
            simp [List.count_append, List.count_eq_zero.mpr hp_no])
          have hpow2 : ∀ n : ℕ,
              wordPow (p ++ [sep] ++ p ++ [sep]) n = wordPow (p ++ [sep]) (2 * n) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, wordPow_succ, wordPow_succ,
                wordPow_succ, ← ih]
              simp [List.append_assoc]
          refine ((sigma1_commute_const hcard (p ++ [sep])).and
            (sigma1_count_even hcard sep)).of_iff fun v => ?_
          rw [commute_primitive_iff hprim]
          constructor
          · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
            have hcnt : (v 0).count sep = m := by
              rw [hm, count_wordPow]; simp [List.count_append, List.count_eq_zero.mpr hp_no]
            have hm_eq : m = 2 * n := by omega
            exact ⟨n, by rw [hm, hm_eq, ← hpow2 n]⟩
          · rintro ⟨n, hv0⟩
            refine ⟨⟨2 * n, by rw [hv0, hpow2 n]⟩, ⟨n, ?_⟩⟩
            rw [hv0, hpow2 n, count_wordPow]
            simp [List.count_append, List.count_eq_zero.mpr hp_no]; omega
        · have hprim : IsPrimitive (p ++ [sep] ++ q ++ [sep]) :=
            isPrimitive_hash_pair hp_no hq_no hpq_eq
          exact (sigma1_commute_const hcard (p ++ [sep] ++ q ++ [sep])).of_iff fun v =>
            commute_primitive_iff hprim (v 0)
      have hBody := (hPow.comp (k := 2) ![1]).and
        ((SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (0 : Fin 2) 1).and
          ((sigma1_count_eq hcard sep sep).comp (k := 2) ![1, 0]))
      refine hBody.exists_last.of_iff fun v => ?_
      constructor
      · rintro ⟨u, h1, h2, h3⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          snoc_zero1, snoc_last1] at h1 h2 h3
        exact ⟨u, h1, h2, h3⟩
      · rintro ⟨u, h1, h2, h3⟩
        refine ⟨u, ?_⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          snoc_zero1, snoc_last1]
        exact ⟨h1, h2, h3⟩
    let sB : Finset A := Finset.univ.filter (· ∈ B)
    have hAll := (sigma1_subalphabet (B ∪ {sep})).and
      ((sigma1_linear_count_eq hcard sep sB (k + ℓ) 2).and
        (SigmaDefinableWith.finset_all (P ×ˢ Q) hPQ))
    refine hAll.of_iff fun v => ?_
    rw [mem_kstar_pairSepLang_iff_joinSep]
    constructor
    · rintro ⟨hw_sub, hlin, hall⟩
      obtain ⟨p₀, hp₀⟩ := hPne
      obtain ⟨q₀, hq₀⟩ := hQne
      obtain ⟨u₀, ⟨n, hu₀⟩, hw_u₀, hcnt₀⟩ := hall (p₀, q₀) (Finset.mem_product.mpr ⟨hp₀, hq₀⟩)
      have hp₀_no : sep ∉ p₀ := fun h => hsep (mem_subalphabet_iff.mp (hPB p₀ hp₀) sep h)
      have hq₀_no : sep ∉ q₀ := fun h => hsep (mem_subalphabet_iff.mp (hQB q₀ hq₀) sep h)
      have hu₀_eq : u₀ = joinSep sep (wordPow [p₀, q₀] n) := by
        rw [hu₀, joinSep_wordPow_pair]
      have hno₀ : ∀ x ∈ wordPow [p₀, q₀] n, sep ∉ x := by
        intro x hx
        clear hu₀_eq hu₀ hw_u₀ hcnt₀ hall hlin hw_sub
        induction n with
        | zero => simp at hx
        | succ n ih =>
          rw [wordPow_succ] at hx
          rcases List.mem_append.mp hx with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · exact hp₀_no
            · exact hq₀_no
          · exact ih h2
      have hcnt_w : (v 0).count sep = 2 * n := by
        rw [← hcnt₀, hu₀_eq, count_joinSep sep hno₀, wordPow_length]
        simp [Nat.mul_comm]
      rw [hu₀_eq] at hw_u₀
      obtain ⟨us, hus_eq, hus_no, _⟩ := exists_joinSep_of_sublist_of_count_eq hno₀ hw_u₀
        (by rw [hcnt_w, wordPow_length]; simp [Nat.mul_comm])
      have hus_len : us.length = 2 * n := by
        have := congrArg (List.count sep) hus_eq
        rw [count_joinSep sep hus_no] at this
        omega
      obtain ⟨ps, hps_len, rfl⟩ := exists_pairs_of_even_list n us hus_len
      have hps_sub : ∀ z ∈ ps, z.1 ∈ Subalphabet B ∧ z.2 ∈ Subalphabet B := by
        intro z hz
        have hflat_sub : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
          intro b hb
          refine mem_subalphabet_iff.mpr fun c hc => ?_
          have hc_in : c ∈ v 0 := by
            rw [hus_eq, joinSep, List.mem_flatten]
            exact ⟨b ++ [sep], List.mem_map.mpr ⟨b, hb, rfl⟩, List.mem_append_left _ hc⟩
          rcases mem_subalphabet_iff.mp hw_sub c hc_in with hB | hS
          · exact hB
          · exact absurd (hS ▸ hc) (hus_no b hb)
        exact ⟨hflat_sub z.1 (List.mem_flatMap.mpr ⟨z, hz, by simp⟩),
          hflat_sub z.2 (List.mem_flatMap.mpr ⟨z, hz, by simp⟩)⟩
      have hps_PQ : ∀ p ∈ P, ∀ q ∈ Q, ∀ z ∈ ps, z.1.Sublist p ∧ z.2.Sublist q := by
        intro p hp q hq
        obtain ⟨u, ⟨m, hu⟩, hwu, hcntu⟩ := hall (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
        have hp_no : sep ∉ p := fun h => hsep (mem_subalphabet_iff.mp (hPB p hp) sep h)
        have hq_no : sep ∉ q := fun h => hsep (mem_subalphabet_iff.mp (hQB q hq) sep h)
        have hno : ∀ x ∈ wordPow [p, q] m, sep ∉ x := by
          intro x hx
          clear hu hwu hcntu
          induction m with
          | zero => simp at hx
          | succ m ih =>
            rw [wordPow_succ] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl
              · exact hp_no
              · exact hq_no
            · exact ih h2
        have hu_eq : u = joinSep sep (wordPow [p, q] m) := by rw [hu, joinSep_wordPow_pair]
        have hm_eq : m = n := by
          have : u.count sep = 2 * m := by
            rw [hu_eq, count_joinSep sep hno, wordPow_length]; simp [Nat.mul_comm]
          omega
        subst hm_eq
        rw [hu_eq] at hwu
        obtain ⟨us', hus'_eq, hus'_no, hfa⟩ := exists_joinSep_of_sublist_of_count_eq hno hwu
          (by rw [hcnt_w, wordPow_length]; simp [Nat.mul_comm])
        have heq_us : ps.flatMap (fun p => [p.1, p.2]) = us' :=
          joinSep_injective hus_no hus'_no (hus_eq.symm.trans hus'_eq)
        rw [← heq_us, ← hps_len] at hfa
        exact (forall₂_wordPow_pair_iff ps).mp hfa
      have hle_kl : ∀ z ∈ ps, z.1.length ≤ k ∧ z.2.length ≤ ℓ := by
        intro z hz
        constructor
        · by_contra hgt
          have hz1 : z.1 ∈ X := (hP z.1).mpr
            ⟨(hps_sub z hz).1, by omega, fun p hp => (hps_PQ p hp q₀ hq₀ z hz).1⟩
          have := (hX z.1 hz1).2
          omega
        · by_contra hgt
          have hz2 : z.2 ∈ Y := (hQ z.2).mpr
            ⟨(hps_sub z hz).2, by omega, fun q hq => (hps_PQ p₀ hp₀ q hq z hz).2⟩
          have := (hY z.2 hz2).2
          omega
      have hsum_flat : (∑ c ∈ sB, (v 0).count c) =
          (ps.map fun p => p.1.length + p.2.length).sum := by
        rw [hus_eq, ← sum_flatMap_pair_length]
        refine sum_counts_joinSep_eq hsep fun b hb => ?_
        obtain ⟨z, hz, hzb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzb
        rcases hzb with rfl | rfl
        · exact (hps_sub z hz).1
        · exact (hps_sub z hz).2
      have hsum_eq : (ps.map fun p => p.1.length + p.2.length).sum = (k + ℓ) * ps.length := by
        rw [hcnt_w, hsum_flat, ← hps_len] at hlin
        have h2 : 2 * ((k + ℓ) * ps.length) =
            2 * (ps.map fun p => p.1.length + p.2.length).sum := by
          calc 2 * ((k + ℓ) * ps.length) = (k + ℓ) * (2 * ps.length) := by ring
            _ = 2 * (ps.map fun p => p.1.length + p.2.length).sum := hlin
        omega
      have hall_sum := forall_eq_of_sum_eq_mul (fun p : List A × List A => p.1.length + p.2.length)
        (k + ℓ) ps (fun z hz => by have := hle_kl z hz; omega) hsum_eq
      refine ⟨ps, fun z hz => ?_, hus_eq⟩
      have hle := hle_kl z hz
      have hsumz := hall_sum z hz
      exact ⟨(hP z.1).mpr ⟨(hps_sub z hz).1, by omega, fun p hp => (hps_PQ p hp q₀ hq₀ z hz).1⟩,
        (hQ z.2).mpr ⟨(hps_sub z hz).2, by omega, fun q hq => (hps_PQ p₀ hp₀ q hq z hz).2⟩⟩
    · rintro ⟨ps, hps, hw_eq⟩
      have hflat_B : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨z, hz, hzb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzb
        rcases hzb with rfl | rfl
        · exact (hX z.1 (hps z hz).1).1
        · exact (hY z.2 (hps z hz).2).1
      have hflat_no : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), sep ∉ b := fun b hb h =>
        hsep (mem_subalphabet_iff.mp (hflat_B b hb) sep h)
      have hcnt_w : (v 0).count sep = 2 * ps.length := by
        rw [hw_eq, count_joinSep sep hflat_no, length_flatMap_pair]
      have hsum_w : (∑ c ∈ sB, (v 0).count c) = (k + ℓ) * ps.length := by
        rw [hw_eq, sum_counts_joinSep_eq hsep hflat_B, sum_flatMap_pair_length]
        have hmap : ps.map (fun p => p.1.length + p.2.length) = List.replicate ps.length (k + ℓ) :=
          List.eq_replicate_iff.mpr ⟨by simp, fun m hm => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
            rw [(hX z.1 (hps z hz).1).2, (hY z.2 (hps z hz).2).2]⟩
        simp [hmap, Nat.mul_comm]
      refine ⟨?_, ?_, ?_⟩
      · rw [hw_eq]
        exact joinSep_mem_subalphabet (Or.inr rfl) fun b hb =>
          Subalphabet.mono Set.subset_union_left (hflat_B b hb)
      · rw [hcnt_w, hsum_w]; ring
      · intro ⟨p, q⟩ hpq
        obtain ⟨hpP, hqQ⟩ := Finset.mem_product.mp hpq
        have hp_no : sep ∉ p := fun h => hsep (mem_subalphabet_iff.mp (hPB p hpP) sep h)
        have hq_no : sep ∉ q := fun h => hsep (mem_subalphabet_iff.mp (hQB q hqQ) sep h)
        refine ⟨wordPow (p ++ [sep] ++ q ++ [sep]) ps.length, ⟨ps.length, rfl⟩, ?_, ?_⟩
        · rw [hw_eq, joinSep_wordPow_pair]
          refine sublist_joinSep_of_forall₂ ((forall₂_wordPow_pair_iff ps).mpr fun z hz => ?_)
          exact ⟨((hP z.1).mp (hps z hz).1).2.2 p hpP, ((hQ z.2).mp (hps z hz).2).2.2 q hqQ⟩
        · rw [hcnt_w, count_wordPow]
          simp [List.count_append, List.count_eq_zero.mpr hp_no, List.count_eq_zero.mpr hq_no]
          omega
  · have hno : ∀ w : List A, w ∉ pairSepLang X Y sep := by
      rintro w ⟨x, hx, y, hy, _⟩
      exact hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine (SigmaDefinableWith.var_eq_const (S := basicConsts A) (i := 1) (0 : Fin 1)
      ⟨[], by simp [mem_basicConsts_iff]⟩).of_iff fun v => ?_
    rw [Language.mem_kstar]
    constructor
    · intro hv0; exact ⟨[], hv0, by simp⟩
    · rintro ⟨L, hL, hmem⟩
      cases L with
      | nil => exact hL
      | cons z _ => exact absurd (hmem z List.mem_cons_self) (hno z)

/-- **Lemma `lem:x-star`** (Section 3, Step I, `X*` version):
for `A ⊆ B` finite, `# ∈ B \ A`, and any fixed-length set `X ⊆ A^{=k}`,
`X*` is `Σ₁`-definable over `basicConsts B` (and hence over `B`). -/
theorem sigma1_kstar_fixed_len [Finite A] {B : Set A} {sep : A} (hsep : sep ∉ B)
    {k : ℕ} {X : Language A} (hX : ∀ x ∈ X, x ∈ Subalphabet B ∧ x.length = k) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => v 0 ∈ KStar.kstar X) := by
  classical
  have := Fintype.ofFinite A
  by_cases hBne : B.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hBne
    have hcard : 2 ≤ Fintype.card A := by
      have hne : a₀ ≠ sep := fun h => hsep (h ▸ ha₀)
      have : ({a₀, sep} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
      rwa [Finset.card_pair hne] at this
    have hPair := sigma1_kstar_pair_sep hcard hsep hX (ℓ := 0) (Y := {[]})
      (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨nil_mem_subalphabet B, rfl⟩)
    have hBody := (hPair.comp (k := 2) ![1]).and ((sigma1_proj_eq hcard B).comp (k := 2) ![1, 0])
    refine hBody.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, hz, hproj⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc_zero1, snoc_last1] at hz hproj
      rw [mem_kstar_pairSepLang_iff_joinSep] at hz
      obtain ⟨ps, hps, rfl⟩ := hz
      have hflat_B : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · exact (hX p.1 (hps p hp).1).1
        · rw [Set.mem_singleton_iff.mp (hps p hp).2]; exact nil_mem_subalphabet B
      rw [proj_joinSep_of_not_mem hsep hflat_B] at hproj
      rw [Language.mem_kstar]
      refine ⟨ps.map Prod.fst, ?_, fun x hx => ?_⟩
      · rw [hproj]
        clear hproj hflat_B hX
        induction ps with
        | nil => simp
        | cons p t ih =>
          have hp2 : p.2 = [] := Set.mem_singleton_iff.mp (hps p List.mem_cons_self).2
          simp [hp2, ih fun q hq => hps q (List.mem_cons_of_mem _ hq)]
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hps p hp).1
    · intro hv
      rw [Language.mem_kstar] at hv
      obtain ⟨L, hv0, hL⟩ := hv
      let ps : List (List A × List A) := L.map fun x => (x, [])
      let z : List A := joinSep sep (ps.flatMap fun p => [p.1, p.2])
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc_zero1, snoc_last1]
      have hps : ∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ ({[]} : Language A) := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact ⟨hL x hx, rfl⟩
      have hflat_B : ∀ b ∈ ps.flatMap (fun p => [p.1, p.2]), b ∈ Subalphabet B := by
        intro b hb
        obtain ⟨p, hp, hpb⟩ := List.mem_flatMap.mp hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
        rcases hpb with rfl | rfl
        · exact (hX p.1 (hps p hp).1).1
        · rw [Set.mem_singleton_iff.mp (hps p hp).2]; exact nil_mem_subalphabet B
      refine ⟨(mem_kstar_pairSepLang_iff_joinSep sep X ({[]} : Language A) z).mpr
        ⟨ps, hps, rfl⟩, ?_⟩
      rw [hv0, show z = joinSep sep (ps.flatMap fun p => [p.1, p.2]) from rfl,
        proj_joinSep_of_not_mem hsep hflat_B]
      have hflat_id : ∀ L' : List (List A),
          L'.flatten =
            ((L'.map fun x => (x, ([] : List A))).flatMap fun p => [p.1, p.2]).flatten := by
        intro L'
        induction L' with
        | nil => simp
        | cons x xs ih => simp [ih]
      exact hflat_id L
  · have hsub_nil : ∀ x ∈ X, x = [] := by
      intro x hx
      cases x with
      | nil => rfl
      | cons c _ => exact absurd ⟨c, (cons_mem_subalphabet.mp (hX _ hx).1).1⟩ hBne
    refine (SigmaDefinableWith.var_eq_const (S := basicConsts A) (i := 1) (0 : Fin 1)
      ⟨[], by simp [mem_basicConsts_iff]⟩).of_iff fun v => ?_
    rw [Language.mem_kstar]
    constructor
    · intro hv0; exact ⟨[], hv0, by simp⟩
    · rintro ⟨L, hL, hmem⟩
      rw [hL]
      clear hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatten_cons, hsub_nil x (hmem x List.mem_cons_self), List.nil_append]
        exact ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)

end StepOne

end Papers.arxiv_2210_15642
