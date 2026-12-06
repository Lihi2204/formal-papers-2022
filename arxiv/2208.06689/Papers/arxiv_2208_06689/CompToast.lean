module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs

/-!
# Computable Toasts on Highly Computable `Δ`-Regular Graphs

This module establishes the equivalence between high computability and computability of the set of
true edges (`isHighlyComputable_iff_computablePred_isTrueEdge`), computable neighbor-list and
`r`-ball enumerations, Theorem `thm:comptoast` (`exists_isComputableToast`), and a computable
minimal-piece selector for the constructed computable toast.
-/

public section

namespace Papers.arxiv_2208_06689

open Set

/-! ### Computability Combinators on Lists and Search -/

lemma computable_nat_find {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) (h : ∀ a, ∃ n, p a n = true) :
    Computable (fun a ↦ Nat.find (h a)) := by
  have hpart : Partrec (fun a ↦ Nat.rfind (fun n ↦ Part.some (p a n))) :=
    Partrec.rfind hp.partrec
  have heq : (fun a ↦ (Nat.find (h a) : Part ℕ)) =
      fun a ↦ Nat.rfind (fun n ↦ Part.some (p a n)) := by
    funext a
    ext m
    let f : ℕ →. Bool := fun n ↦ Part.some (p a n)
    change m ∈ Part.some (Nat.find (h a)) ↔ m ∈ Nat.rfind f
    rw [Part.mem_some_iff, Nat.mem_rfind]
    dsimp only [f]
    rw [eq_comm, Nat.find_eq_iff]
    simp only [Part.mem_some_iff]
    refine and_congr eq_comm (forall₂_congr fun n _ ↦ ?_)
    cases p a n <;> simp
  exact show Partrec (fun a ↦ (Nat.find (h a) : Part ℕ)) from heq ▸ hpart

private lemma computable_nat_rec' {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × ℕ × σ ↦ h q.1 q.2)) :
    Computable (fun a ↦ Nat.rec (motive := fun _ ↦ σ) (g a) (fun i s ↦ h a (i, s)) (f a)) :=
  Computable.nat_rec hf hg (show Computable₂ h from hh)

private lemma computable_option_casesOn' {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → Option β} {g : α → σ} {h : α → β → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × β ↦ h q.1 q.2)) :
    Computable (fun a ↦ Option.casesOn (motive := fun _ ↦ σ) (f a) (g a) (h a)) :=
  Computable.option_casesOn hf hg (show Computable₂ h from hh)

lemma computable_ite {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Bool} {f g : α → σ} (hp : Computable p) (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ if p a then f a else g a) := by
  have heq : (fun a ↦ cond (p a) (f a) (g a)) = fun a ↦ if p a then f a else g a := by
    funext a; cases p a <;> rfl
  exact heq ▸ Computable.cond hp hf hg

lemma computable_not {α : Type*} [Primcodable α] {f : α → Bool} (hf : Computable f) :
    Computable (fun a ↦ !(f a)) := by
  have heq : (fun a ↦ cond (f a) false true) = fun a ↦ !(f a) := by funext a; cases f a <;> rfl
  exact heq ▸ Computable.cond hf (Computable.const false) (Computable.const true)

lemma computable_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun a ↦ f a && g a) := by
  have heq : (fun a ↦ cond (f a) (g a) false) = fun a ↦ f a && g a := by funext a; cases f a <;> rfl
  exact heq ▸ Computable.cond hf hg (Computable.const false)

lemma computable_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun a ↦ f a || g a) := by
  have heq : (fun a ↦ cond (f a) true (g a)) = fun a ↦ f a || g a := by funext a; cases f a <;> rfl
  exact heq ▸ Computable.cond hf (Computable.const true) hg

lemma computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × σ × β ↦ h q.1 q.2)) :
    Computable (fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a)) := by
  have hstep : Computable (fun q : α × ℕ × σ ↦
      Option.casesOn (motive := fun _ ↦ σ) ((f q.1)[q.2.1]?) q.2.2 (fun b ↦ h q.1 (q.2.2, b))) :=
    computable_option_casesOn'
      (Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd)))
  have hrec := computable_nat_rec' (Computable.list_length.comp hf) hg
    (h := fun a p ↦ Option.casesOn (motive := fun _ ↦ σ) ((f a)[p.1]?) p.2 (fun b ↦ h a (p.2, b)))
    hstep
  have heq : (fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a)) =
      fun a ↦ Nat.rec (motive := fun _ ↦ σ) (g a)
        (fun i s ↦ Option.casesOn (motive := fun _ ↦ σ) ((f a)[i]?) s (fun b ↦ h a (s, b)))
        (f a).length := by
    funext a
    suffices ∀ k ≤ (f a).length,
        ((f a).take k).foldl (fun s b ↦ h a (s, b)) (g a) =
        Nat.rec (motive := fun _ ↦ σ) (g a)
          (fun i s ↦ Option.casesOn (motive := fun _ ↦ σ) ((f a)[i]?) s (fun b ↦ h a (s, b))) k by
      simpa using this (f a).length le_rfl
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < (f a).length := Nat.lt_of_succ_le hk
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hk')]
      simp [List.getElem?_eq_getElem hk']
  rwa [heq]

lemma computable_list_range : Computable List.range := by
  have hrec := computable_nat_rec' (f := id) (g := fun _ ↦ ([] : List ℕ))
    (h := fun _ p ↦ p.2 ++ [p.1]) Computable.id (Computable.const [])
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd))
  have heq : List.range = fun n ↦ Nat.rec (motive := fun _ ↦ List ℕ) []
      (fun i acc ↦ acc ++ [i]) n := by
    funext n; induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih]
  rwa [heq]

lemma computable_list_map' {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a ↦ (f a).map (g a)) := by
  have hfold := computable_list_foldl hf (Computable.const ([] : List σ))
    (h := fun a p ↦ p.1 ++ [g a p.2])
    (Computable.list_concat.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd)))
  have heq : (fun a ↦ (f a).map (g a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ acc ++ [g a b]) [] := by
    funext a
    suffices ∀ (l : List β) (acc : List σ),
        l.foldl (fun s b ↦ s ++ [g a b]) acc = acc ++ l.map (g a) by
      simpa using (this (f a) []).symm
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; simp [ih, List.append_assoc]
  rwa [heq]

lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).filter (p a)) := by
  have hfold := computable_list_foldl hf (Computable.const ([] : List β))
    (h := fun a q ↦ if p a q.2 then q.1 ++ [q.2] else q.1)
    (computable_ite (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.list_concat.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd))
  have heq : (fun a ↦ (f a).filter (p a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ if p a b then acc ++ [b] else acc) [] := by
    funext a
    suffices ∀ (l : List β) (acc : List β),
        l.foldl (fun s b ↦ if p a b then s ++ [b] else s) acc = acc ++ l.filter (p a) by
      simpa using (this (f a) []).symm
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih =>
      intro acc
      cases hpb : p a b <;> simp [hpb, ih, List.append_assoc]
  rwa [heq]

lemma computable_list_flatMap {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a ↦ (f a).flatMap (g a)) := by
  have hfold := computable_list_foldl hf (Computable.const ([] : List σ))
    (h := fun a p ↦ p.1 ++ g a p.2)
    (Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd)))
  have heq : (fun a ↦ (f a).flatMap (g a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ acc ++ g a b) [] := by
    funext a
    suffices ∀ (l : List β) (acc : List σ),
        l.foldl (fun s b ↦ s ++ g a b) acc = acc ++ l.flatMap (g a) by
      simpa using (this (f a) []).symm
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; simp [ih, List.append_assoc]
  rwa [heq]

lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).any (p a)) := by
  have hfold := computable_list_foldl hf (Computable.const false)
    (h := fun a q ↦ q.1 || p a q.2)
    (computable_or (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd)))
  have heq : (fun a ↦ (f a).any (p a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ acc || p a b) false := by
    funext a
    suffices ∀ (l : List β) (acc : Bool),
        l.foldl (fun s b ↦ s || p a b) acc = (acc || l.any (p a)) by
      simpa using (this (f a) false).symm
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; rw [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]
  exact heq ▸ hfold

lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).all (p a)) := by
  have hfold := computable_list_foldl hf (Computable.const true)
    (h := fun a q ↦ q.1 && p a q.2)
    (computable_and (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd)))
  have heq : (fun a ↦ (f a).all (p a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ acc && p a b) true := by
    funext a
    suffices ∀ (l : List β) (acc : Bool),
        l.foldl (fun s b ↦ s && p a b) acc = (acc && l.all (p a)) by
      simpa using (this (f a) true).symm
    intro l; induction l with
    | nil => intro acc; simp
    | cons b l ih => intro acc; rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
  exact heq ▸ hfold

lemma computable_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).find? (p a)) := by
  have hfold := computable_list_foldl hf (Computable.const (none : Option β))
    (h := fun a q ↦ Option.casesOn (motive := fun _ ↦ Option β) q.1
      (if p a q.2 then some q.2 else none) some)
    (computable_option_casesOn' (Computable.fst.comp Computable.snd)
      (computable_ite (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
        (Computable.option_some.comp (Computable.snd.comp Computable.snd))
        (Computable.const none))
      (Computable.option_some.comp Computable.snd))
  have heq : (fun a ↦ (f a).find? (p a)) =
      fun a ↦ (f a).foldl (fun acc b ↦ Option.casesOn (motive := fun _ ↦ Option β) acc
        (if p a b then some b else none) some) none := by
    funext a
    suffices ∀ (l : List β) (acc : Option β),
        l.foldl (fun s b ↦ Option.casesOn (motive := fun _ ↦ Option β) s
          (if p a b then some b else none) some) acc =
        match acc with | some x => some x | none => l.find? (p a) by
      simpa using (this (f a) none).symm
    intro l; induction l with
    | nil => intro acc; cases acc <;> rfl
    | cons b l ih =>
      intro acc; cases acc with
      | some x => rw [List.foldl_cons]; exact ih (some x)
      | none =>
        rw [List.foldl_cons, List.find?_cons]
        cases hpb : p a b <;> simpa [hpb] using ih _
  rwa [heq]

lemma computable_beq {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable₂ (fun x y : α ↦ decide (x = y)) :=
  (computablePred_iff_computable_decide (p := fun p : α × α ↦ p.1 = p.2)).mp
    (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred

lemma computable_nat_beq : Computable₂ (fun x y : ℕ ↦ x == y) := by
  have heq : (fun p : ℕ × ℕ ↦ decide (p.1 = p.2)) = fun p ↦ p.1 == p.2 := by
    funext ⟨a, b⟩; by_cases h : a = b <;> simp [h]
  exact show Computable (fun p : ℕ × ℕ ↦ p.1 == p.2) from heq ▸ (computable_beq (α := ℕ))

lemma computable_nat_le : Computable₂ (fun x y : ℕ ↦ decide (x ≤ y)) :=
  (computablePred_iff_computable_decide (p := fun p : ℕ × ℕ ↦ p.1 ≤ p.2)).mp
    (Primrec.nat_le.comp Primrec.fst Primrec.snd).computablePred

lemma computable_nat_lt : Computable₂ (fun x y : ℕ ↦ decide (x < y)) := by
  have heq : (fun p : ℕ × ℕ ↦ decide (p.1 + 1 ≤ p.2)) = fun p ↦ decide (p.1 < p.2) := by
    funext ⟨a, b⟩; rfl
  exact show Computable (fun p : ℕ × ℕ ↦ decide (p.1 < p.2)) from
    heq ▸ computable_nat_le.comp (Computable.succ.comp Computable.fst) Computable.snd

lemma computable_list_mem_nat : Computable₂ (fun (l : List ℕ) (x : ℕ) ↦ l.any (· == x)) :=
  computable_list_any Computable.fst
    (computable_nat_beq.comp Computable.snd (Computable.snd.comp Computable.fst))

lemma computable_nat_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
  have heq : (fun p : ℕ × ℕ ↦ if decide (p.1 ≤ p.2) then p.2 else p.1) = fun p ↦ max p.1 p.2 := by
    funext ⟨a, b⟩; by_cases hle : a ≤ b <;> simp [hle, Nat.le_of_not_le]
  exact show Computable (fun p : ℕ × ℕ ↦ max p.1 p.2) from
    heq ▸ computable_ite computable_nat_le Computable.snd Computable.fst

/-- Deduplication of a `List ℕ` preserving first occurrences. -/
def dedupNat (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x ↦ if acc.any (· == x) then acc else acc ++ [x]) []

lemma mem_dedupNat {l : List ℕ} {x : ℕ} : x ∈ dedupNat l ↔ x ∈ l := by
  suffices ∀ (l acc : List ℕ),
      x ∈ l.foldl (fun s y ↦ if s.any (· == y) then s else s ++ [y]) acc ↔ x ∈ acc ∨ x ∈ l by
    simpa [dedupNat] using this l []
  intro l; induction l with
  | nil => exact fun _ ↦ by simp
  | cons y l ih =>
    intro acc; simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hy : acc.any (· == y) = true
    · simp only [hy, ↓reduceIte]
      have hy' : y ∈ acc := by simpa using hy
      exact ⟨fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr),
        fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun hxy ↦ Or.inl (hxy ▸ hy')) Or.inr)⟩
    · simp only [Bool.eq_false_iff.mpr hy, Bool.false_eq_true, ↓reduceIte, List.mem_append,
        List.mem_singleton]; tauto

lemma computable_dedupNat : Computable dedupNat := by
  unfold dedupNat
  exact computable_list_foldl (f := fun a : List ℕ ↦ a) Computable.id (Computable.const [])
    (h := fun _ q ↦ if q.1.any (· == q.2) then q.1 else q.1 ++ [q.2])
    (computable_ite (computable_list_mem_nat.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd)
      (Computable.list_concat.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd)))

/-- Maximum element of a `List ℕ` (defaulting to `0` on `[]`). -/
def listMaxNat (l : List ℕ) : ℕ := l.foldl max 0

lemma le_listMaxNat {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMaxNat l := by
  suffices ∀ (l : List ℕ) (acc : ℕ), x ∈ l → x ≤ l.foldl max acc from this l 0 hx
  intro l; induction l with
  | nil => exact fun _ h ↦ False.elim (List.not_mem_nil h)
  | cons y l ih =>
    intro acc hmem; simp only [List.foldl_cons, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | hmem
    · have hle : ∀ (m : List ℕ) (a : ℕ), a ≤ m.foldl max a := by
        intro m; induction m with
        | nil => exact fun _ ↦ le_rfl
        | cons z m ihm => exact fun a ↦ (le_max_left a z).trans (ihm _)
      exact (le_max_right acc x).trans (hle l _)
    · exact ih _ hmem

lemma computable_listMaxNat : Computable listMaxNat :=
  computable_list_foldl Computable.id (Computable.const 0) (h := fun _ q ↦ max q.1 q.2)
    (computable_nat_max.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))

/-- Strictly sorted, duplicate-free version of a `List ℕ`. -/
def sortDedupNat (l : List ℕ) : List ℕ :=
  (List.range (listMaxNat l + 1)).filter (fun y ↦ l.any (· == y))

lemma mem_sortDedupNat {l : List ℕ} {x : ℕ} : x ∈ sortDedupNat l ↔ x ∈ l := by
  simp only [sortDedupNat, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨_, _, hy, heq⟩ ↦ heq ▸ hy,
    fun hx ↦ ⟨Nat.lt_succ_of_le (le_listMaxNat hx), x, hx, rfl⟩⟩

lemma pairwise_lt_sortDedupNat (l : List ℕ) : (sortDedupNat l).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

lemma nodup_sortDedupNat (l : List ℕ) : (sortDedupNat l).Nodup :=
  (pairwise_lt_sortDedupNat l).imp (fun h ↦ ne_of_lt h)

lemma computable_sortDedupNat : Computable sortDedupNat :=
  computable_list_filter
    (computable_list_range.comp (Computable.succ.comp computable_listMaxNat))
    (computable_list_mem_nat.comp Computable.fst Computable.snd)

/-- Boolean test for whether two `List ℕ` have the same underlying set of elements. -/
def sameFinsetBool (l₁ l₂ : List ℕ) : Bool :=
  l₁.all (fun x ↦ l₂.any (· == x)) && l₂.all (fun x ↦ l₁.any (· == x))

lemma sameFinsetBool_eq_true {l₁ l₂ : List ℕ} :
    sameFinsetBool l₁ l₂ = true ↔ ∀ x : ℕ, x ∈ l₁ ↔ x ∈ l₂ := by
  simp only [sameFinsetBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ x ↦ ⟨fun hx ↦ let ⟨_, hy, h⟩ := h1 x hx; h ▸ hy,
      fun hx ↦ let ⟨_, hy, h⟩ := h2 x hx; h ▸ hy⟩,
    fun h ↦ ⟨fun x hx ↦ ⟨x, (h x).mp hx, rfl⟩, fun x hx ↦ ⟨x, (h x).mpr hx, rfl⟩⟩⟩

lemma computable_sameFinsetBool : Computable₂ sameFinsetBool :=
  computable_and
    (computable_list_all Computable.fst
      (computable_list_mem_nat.comp (Computable.snd.comp Computable.fst) Computable.snd))
    (computable_list_all Computable.snd
      (computable_list_mem_nat.comp (Computable.fst.comp Computable.fst) Computable.snd))

/-! ### Incident Edges, Neighbors, High Computability, and `r`-Balls -/

namespace ComputableRegGraph

variable {Δ : ℕ}

/-- Boolean incidence test for a computable `Δ`-regular graph `G`. -/
noncomputable def incBool (G : ComputableRegGraph Δ) (x e : ℕ) : Bool := by
  classical
  exact decide (∃ (hx : x ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨x, hx⟩ ⟨e, he⟩)

lemma incBool_eq_true (G : ComputableRegGraph Δ) {x e : ℕ} :
    G.incBool x e = true ↔ ∃ (hx : x ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨x, hx⟩ ⟨e, he⟩ := by
  classical
  show G.incBool x e = true ↔ _
  simp [incBool]

lemma computable_incBool (G : ComputableRegGraph Δ) : Computable₂ G.incBool := by
  classical
  exact (computablePred_iff_computable_decide (p := fun p : ℕ × ℕ ↦
    ∃ (hx : p.1 ∈ G.V) (he : p.2 ∈ G.E), G.graph.inc ⟨p.1, hx⟩ ⟨p.2, he⟩)).mp G.inc_computable

/-- Boolean vertex membership test for `G`. -/
noncomputable def memVBool (G : ComputableRegGraph Δ) (x : ℕ) : Bool := by
  classical exact decide (x ∈ G.V)

lemma memVBool_eq_true (G : ComputableRegGraph Δ) {x : ℕ} :
    G.memVBool x = true ↔ x ∈ G.V := by
  classical simp [memVBool]

lemma computable_memVBool (G : ComputableRegGraph Δ) : Computable G.memVBool := by
  classical
  exact (computablePred_iff_computable_decide (p := (· ∈ G.V))).mp G.V_computable

/-- Boolean edge membership test for `G`. -/
noncomputable def memEBool (G : ComputableRegGraph Δ) (e : ℕ) : Bool := by
  classical exact decide (e ∈ G.E)

lemma memEBool_eq_true (G : ComputableRegGraph Δ) {e : ℕ} :
    G.memEBool e = true ↔ e ∈ G.E := by
  classical simp [memEBool]

lemma computable_memEBool (G : ComputableRegGraph Δ) : Computable G.memEBool := by
  classical
  exact (computablePred_iff_computable_decide (p := (· ∈ G.E))).mp G.E_computable

private lemma exists_bound_incList (G : ComputableRegGraph Δ) (x : ℕ) :
    ∃ M : ℕ,
      (if G.memVBool x then ((List.range M).filter (G.incBool x)).length == Δ
        else true) = true := by
  by_cases hx : x ∈ G.V
  · have hmem : G.memVBool x = true := G.memVBool_eq_true.mpr hx
    let S : Finset ℕ := (G.graph.incidentEdges ⟨x, hx⟩).image Subtype.val
    let M : ℕ := S.sup id + 1
    refine ⟨M, ?_⟩
    simp only [hmem, ↓reduceIte, beq_iff_eq]
    have hnd : ((List.range M).filter (G.incBool x)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hset : ((List.range M).filter (G.incBool x)).toFinset = S := by
      ext e
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, incBool_eq_true, S,
        Finset.mem_image, RegGraph.mem_incidentEdges, Subtype.exists]
      constructor
      · rintro ⟨_, _, he, hinc⟩; exact ⟨e, he, hinc, rfl⟩
      · rintro ⟨e', he', hinc, rfl⟩
        refine ⟨?_, hx, he', hinc⟩
        have hle : e' ≤ S.sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨e', he'⟩,
            (G.graph.mem_incidentEdges).mpr hinc, rfl⟩)
        omega
    rw [← List.toFinset_card_of_nodup hnd, hset,
      Finset.card_image_of_injective _ Subtype.val_injective,
      G.graph.card_incidentEdges ⟨x, hx⟩]
  · refine ⟨0, ?_⟩
    have hf : G.memVBool x = false :=
      Bool.eq_false_iff.mpr (by simpa [memVBool_eq_true] using hx)
    simp [hf]

/-- Computable strictly sorted list of the `Δ` edges incident to `x` (or `[]` if `x ∉ G.V`). -/
noncomputable def incList (G : ComputableRegGraph Δ) (x : ℕ) : List ℕ :=
  if G.memVBool x then
    (List.range (Nat.find (G.exists_bound_incList x))).filter (G.incBool x)
  else []

lemma nodup_incList (G : ComputableRegGraph Δ) (x : ℕ) : (G.incList x).Nodup := by
  show (G.incList x).Nodup
  unfold incList
  split_ifs
  · exact List.Nodup.filter _ List.nodup_range
  · exact List.nodup_nil

lemma pairwise_lt_incList (G : ComputableRegGraph Δ) (x : ℕ) : (G.incList x).Pairwise (· < ·) := by
  show (G.incList x).Pairwise (· < ·)
  unfold incList
  split_ifs
  · exact List.Pairwise.filter _ List.pairwise_lt_range
  · exact List.Pairwise.nil

lemma mem_incList (G : ComputableRegGraph Δ) {x e : ℕ} :
    e ∈ G.incList x ↔ ∃ (hx : x ∈ G.V) (he : e ∈ G.E), G.graph.inc ⟨x, hx⟩ ⟨e, he⟩ := by
  by_cases hx : x ∈ G.V
  · have hmem : G.memVBool x = true := G.memVBool_eq_true.mpr hx
    set M := Nat.find (G.exists_bound_incList x)
    have hspec : ((List.range M).filter (G.incBool x)).length = Δ := by
      have hs := Nat.find_spec (G.exists_bound_incList x)
      change (if G.memVBool x then ((List.range M).filter (G.incBool x)).length == Δ
        else true) = true at hs
      simpa [hmem] using hs
    have hL : G.incList x = (List.range M).filter (G.incBool x) := by
      simp only [incList, hmem, ↓reduceIte, M]
    rw [hL]
    let S : Finset ℕ := (G.graph.incidentEdges ⟨x, hx⟩).image Subtype.val
    have hsub : ((List.range M).filter (G.incBool x)).toFinset ⊆ S := by
      intro e' he'
      simp only [List.mem_toFinset, List.mem_filter, incBool_eq_true] at he'
      obtain ⟨_, _, he'', hinc⟩ := he'
      exact Finset.mem_image.mpr ⟨⟨e', he''⟩, (G.graph.mem_incidentEdges).mpr hinc, rfl⟩
    have hcard : S.card ≤ ((List.range M).filter (G.incBool x)).toFinset.card := by
      rw [List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), hspec,
        Finset.card_image_of_injective _ Subtype.val_injective,
        G.graph.card_incidentEdges ⟨x, hx⟩]
    rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
    simp only [S, Finset.mem_image, RegGraph.mem_incidentEdges, Subtype.exists]
    exact ⟨fun ⟨_, he', hinc, heq'⟩ ↦ ⟨hx, heq' ▸ he', heq' ▸ hinc⟩,
      fun ⟨_, he', hinc⟩ ↦ ⟨e, he', hinc, rfl⟩⟩
  · have hf : G.memVBool x = false :=
      Bool.eq_false_iff.mpr (by simpa [memVBool_eq_true] using hx)
    simp [incList, hf, hx]

lemma computable_incList (G : ComputableRegGraph Δ) : Computable G.incList := by
  have hpred : Computable₂ (fun x M : ℕ ↦
      if G.memVBool x then ((List.range M).filter (G.incBool x)).length == Δ else true) :=
    computable_ite (G.computable_memVBool.comp Computable.fst)
      (computable_nat_beq.comp
        (Computable.list_length.comp
          (computable_list_filter (computable_list_range.comp Computable.snd)
            (G.computable_incBool.comp (Computable.fst.comp Computable.fst) Computable.snd)))
        (Computable.const Δ))
      (Computable.const true)
  have hfind : Computable (fun x ↦ Nat.find (G.exists_bound_incList x)) :=
    computable_nat_find hpred G.exists_bound_incList
  exact computable_ite G.computable_memVBool
    (computable_list_filter (computable_list_range.comp hfind) G.computable_incBool)
    (Computable.const [])

/-- Boolean true-edge adjacency test in `G`. -/
noncomputable def adjBool (G : ComputableRegGraph Δ) (x y : ℕ) : Bool :=
  (!(y == x)) && (G.incList x).any (G.incBool y)

lemma adjBool_eq_true (G : ComputableRegGraph Δ) {x y : ℕ} :
    G.adjBool x y = true ↔
      ∃ (hx : x ∈ G.V) (hy : y ∈ G.V), G.graph.toSimpleGraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp only [adjBool, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.any_eq_true,
    mem_incList, incBool_eq_true, RegGraph.toSimpleGraph_adj]
  constructor
  · rintro ⟨hyx, e, ⟨hx, he, hxe⟩, ⟨hy, _, hye⟩⟩
    exact ⟨hx, hy, fun h ↦ hyx (congrArg Subtype.val h).symm, ⟨e, he⟩, hxe, hye⟩
  · rintro ⟨hx, hy, hxy, ⟨e, he⟩, hxe, hye⟩
    exact ⟨fun h ↦ hxy (Subtype.ext h.symm), e, ⟨hx, he, hxe⟩, ⟨hy, he, hye⟩⟩

lemma computable_adjBool (G : ComputableRegGraph Δ) : Computable₂ G.adjBool :=
  computable_and
    (computable_not (computable_nat_beq.comp Computable.snd Computable.fst))
    (computable_list_any (G.computable_incList.comp Computable.fst)
      (G.computable_incBool.comp (Computable.snd.comp Computable.fst) Computable.snd))

private lemma exists_bound_nbrList (G : ComputableRegGraph Δ) (x : ℕ) :
    ∃ M : ℕ, (((List.range M).filter (G.adjBool x)).length == G.degNat x) = true := by
  classical
  by_cases hx : x ∈ G.V
  · let S : Finset ℕ := (G.graph.finite_neighborSet ⟨x, hx⟩).toFinset.image Subtype.val
    let M : ℕ := S.sup id + 1
    refine ⟨M, ?_⟩
    rw [beq_iff_eq, G.degNat_of_mem hx, G.graph.deg_def,
      Set.ncard_eq_toFinset_card _ (G.graph.finite_neighborSet ⟨x, hx⟩)]
    have hnd : ((List.range M).filter (G.adjBool x)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hset : ((List.range M).filter (G.adjBool x)).toFinset = S := by
      ext y
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, adjBool_eq_true, S,
        Finset.mem_image, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨_, _, hy, hadj⟩; exact ⟨y, hy, hadj, rfl⟩
      · rintro ⟨y', hy', hadj, rfl⟩
        refine ⟨?_, hx, hy', hadj⟩
        have hle : y' ≤ S.sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨y', hy'⟩,
            (Set.Finite.mem_toFinset _).mpr hadj, rfl⟩)
        omega
    rw [← List.toFinset_card_of_nodup hnd, hset,
      Finset.card_image_of_injective _ Subtype.val_injective]
  · refine ⟨0, ?_⟩
    simp [G.degNat_of_notMem hx]

/-- Computable list of true-edge neighbors of `x` (when `G` is highly computable). -/
noncomputable def nbrList (G : ComputableRegGraph Δ) (x : ℕ) : List ℕ :=
  (List.range (Nat.find (G.exists_bound_nbrList x))).filter (G.adjBool x)

lemma nodup_nbrList (G : ComputableRegGraph Δ) (x : ℕ) : (G.nbrList x).Nodup := by
  show (G.nbrList x).Nodup
  exact List.Nodup.filter _ List.nodup_range

lemma mem_nbrList (G : ComputableRegGraph Δ) {x y : ℕ} :
    y ∈ G.nbrList x ↔
      ∃ (hx : x ∈ G.V) (hy : y ∈ G.V), G.graph.toSimpleGraph.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  by_cases hx : x ∈ G.V
  · set M := Nat.find (G.exists_bound_nbrList x)
    have hspec : ((List.range M).filter (G.adjBool x)).length =
        (G.graph.finite_neighborSet ⟨x, hx⟩).toFinset.card := by
      have hs := Nat.find_spec (G.exists_bound_nbrList x)
      change (((List.range M).filter (G.adjBool x)).length == G.degNat x) = true at hs
      rw [beq_iff_eq, G.degNat_of_mem hx, G.graph.deg_def,
        Set.ncard_eq_toFinset_card _ (G.graph.finite_neighborSet ⟨x, hx⟩)] at hs
      exact hs
    let S : Finset ℕ := (G.graph.finite_neighborSet ⟨x, hx⟩).toFinset.image Subtype.val
    have hsub : (G.nbrList x).toFinset ⊆ S := by
      intro y' hy'
      simp only [List.mem_toFinset, nbrList, List.mem_filter, adjBool_eq_true] at hy'
      obtain ⟨_, _, hy'', hadj⟩ := hy'
      exact Finset.mem_image.mpr ⟨⟨y', hy''⟩, (Set.Finite.mem_toFinset _).mpr hadj, rfl⟩
    have hcard : S.card ≤ (G.nbrList x).toFinset.card := by
      rw [List.toFinset_card_of_nodup (G.nodup_nbrList x), nbrList, hspec,
        Finset.card_image_of_injective _ Subtype.val_injective]
    rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
    simp only [S, Finset.mem_image, Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet,
      Subtype.exists]
    exact ⟨fun ⟨_, hy', hadj, heq'⟩ ↦ ⟨hx, heq' ▸ hy', heq' ▸ hadj⟩,
      fun ⟨_, hy', hadj⟩ ↦ ⟨y, hy', hadj, rfl⟩⟩
  · constructor
    · intro hy
      simp only [nbrList, List.mem_filter, adjBool_eq_true] at hy
      exact False.elim (hx hy.2.1)
    · rintro ⟨hx', _⟩; exact False.elim (hx hx')

lemma computable_nbrList {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable) :
    Computable G.nbrList := by
  have hdeg : Computable G.degNat := (G.isHighlyComputable_iff).mp hG
  have hpred : Computable₂ (fun x M : ℕ ↦
      ((List.range M).filter (G.adjBool x)).length == G.degNat x) :=
    computable_nat_beq.comp
      (Computable.list_length.comp
        (computable_list_filter (computable_list_range.comp Computable.snd)
          (G.computable_adjBool.comp (Computable.fst.comp Computable.fst) Computable.snd)))
      (hdeg.comp Computable.fst)
  exact computable_list_filter
    (computable_list_range.comp (computable_nat_find hpred G.exists_bound_nbrList))
    G.computable_adjBool

private lemma exists_endpoint_of_memEBool (G : ComputableRegGraph Δ) (e : ℕ) :
    ∃ x : ℕ, (if G.memEBool e then G.incBool x e else true) = true := by
  by_cases he : e ∈ G.E
  · have hcard := G.graph.card_endpoints ⟨e, he⟩
    have hpos : 0 < (G.graph.endpoints ⟨e, he⟩).card := by omega
    obtain ⟨⟨x, hx⟩, hmem⟩ := Finset.card_pos.mp hpos
    refine ⟨x, ?_⟩
    simp [G.memEBool_eq_true.mpr he,
      G.incBool_eq_true.mpr ⟨hx, he, (G.graph.mem_endpoints).mp hmem⟩]
  · refine ⟨0, ?_⟩
    have hf : G.memEBool e = false :=
      Bool.eq_false_iff.mpr (by simpa [memEBool_eq_true] using he)
    simp [hf]

/-- A computable `Δ`-regular graph is highly computable if and only if its set of true edges is
computable (Definition 3(4), `main.tex:105`). -/
theorem isHighlyComputable_iff_computablePred_isTrueEdge (G : ComputableRegGraph Δ) :
    G.IsHighlyComputable ↔
      ComputablePred (fun e : ℕ ↦ ∃ he : e ∈ G.E, G.graph.IsTrueEdge ⟨e, he⟩) := by
  classical
  constructor
  · intro hG
    let p : ℕ → ℕ → Bool := fun e x ↦ if G.memEBool e then G.incBool x e else true
    have hp : Computable₂ p :=
      computable_ite (G.computable_memEBool.comp Computable.fst)
        (G.computable_incBool.comp Computable.snd Computable.fst) (Computable.const true)
    have hfind : Computable (fun e ↦ Nat.find (G.exists_endpoint_of_memEBool e)) :=
      computable_nat_find hp G.exists_endpoint_of_memEBool
    let test : ℕ → Bool := fun e ↦
      G.memEBool e && (G.nbrList (Nat.find (G.exists_endpoint_of_memEBool e))).any (G.incBool · e)
    have htest_comp : Computable test :=
      computable_and G.computable_memEBool
        (computable_list_any ((G.computable_nbrList hG).comp hfind)
          (G.computable_incBool.comp Computable.snd Computable.fst))
    have htest_eq : (fun e ↦ decide (∃ he : e ∈ G.E, G.graph.IsTrueEdge ⟨e, he⟩)) = test := by
      funext e
      apply Bool.eq_iff_iff.mpr
      dsimp only [test]
      set x₀ := Nat.find (G.exists_endpoint_of_memEBool e)
      have hx₀_spec : ∀ he : e ∈ G.E,
          ∃ (hx₀ : x₀ ∈ G.V) (he' : e ∈ G.E), G.graph.inc ⟨x₀, hx₀⟩ ⟨e, he'⟩ := by
        intro he
        have hs := Nat.find_spec (G.exists_endpoint_of_memEBool e)
        change (if G.memEBool e then G.incBool x₀ e else true) = true at hs
        simpa only [G.memEBool_eq_true.mpr he, ↓reduceIte, G.incBool_eq_true] using hs
      simp only [decide_eq_true_eq, Bool.and_eq_true, memEBool_eq_true, List.any_eq_true,
        mem_nbrList, incBool_eq_true]
      constructor
      · rintro ⟨he, htrue⟩
        refine ⟨he, ?_⟩
        obtain ⟨hx₀, _, hx₀e⟩ := hx₀_spec he
        obtain ⟨u, v, huv, hue, hve⟩ := (G.graph.isTrueEdge_iff_exists_ne).mp htrue
        rcases G.graph.eq_or_eq_of_inc_of_ne huv hue hve hx₀e with hxu | hxv
        · exact ⟨v.1, ⟨hx₀, v.2, (G.graph.toSimpleGraph_adj).mpr
            ⟨hxu ▸ huv, ⟨e, he⟩, hx₀e, hve⟩⟩, v.2, he, hve⟩
        · exact ⟨u.1, ⟨hx₀, u.2, (G.graph.toSimpleGraph_adj).mpr
            ⟨hxv ▸ huv.symm, ⟨e, he⟩, hx₀e, hue⟩⟩, u.2, he, hue⟩
      · rintro ⟨he, y, ⟨_, hy, hadj⟩, _, _, hye⟩
        obtain ⟨hx₀, _, hx₀e⟩ := hx₀_spec he
        exact ⟨he, (G.graph.isTrueEdge_iff_exists_ne).mpr ⟨⟨x₀, hx₀⟩, ⟨y, hy⟩, hadj.ne, hx₀e, hye⟩⟩
    exact (computablePred_iff_computable_decide).mpr (htest_eq ▸ htest_comp)
  · intro htrue
    let isTrueBool : ℕ → Bool := fun e ↦
      decide (∃ he : e ∈ G.E, G.graph.IsTrueEdge ⟨e, he⟩)
    have hisTrue : Computable isTrueBool :=
      (computablePred_iff_computable_decide).mp htrue
    have hcomp : Computable (fun x ↦
        if G.memVBool x then ((G.incList x).filter isTrueBool).length else 0) :=
      computable_ite G.computable_memVBool
        (Computable.list_length.comp
          (computable_list_filter G.computable_incList (hisTrue.comp Computable.snd)))
        (Computable.const 0)
    have heq : G.degNat = fun x ↦
        if G.memVBool x then ((G.incList x).filter isTrueBool).length else 0 := by
      funext x
      by_cases hx : x ∈ G.V
      · rw [G.degNat_of_mem hx, G.memVBool_eq_true.mpr hx]
        simp only [↓reduceIte]
        rw [G.graph.deg_def, Set.ncard_eq_toFinset_card _ (G.graph.finite_neighborSet ⟨x, hx⟩)]
        have hnd : ((G.incList x).filter isTrueBool).Nodup :=
          List.Nodup.filter _ (G.nodup_incList x)
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij
          (fun y hy ↦ (G.graph.edgeOfAdj ((Set.Finite.mem_toFinset _).mp hy)).1) ?_ ?_ ?_
        · intro y hy
          have hadj : G.graph.toSimpleGraph.Adj ⟨x, hx⟩ y := (Set.Finite.mem_toFinset _).mp hy
          simp only [List.mem_toFinset, List.mem_filter, mem_incList, isTrueBool, decide_eq_true_eq]
          refine ⟨⟨hx, (G.graph.edgeOfAdj hadj).2, G.graph.edgeOfAdj_inc_left hadj⟩,
            (G.graph.edgeOfAdj hadj).2, (G.graph.isTrueEdge_iff_exists_ne).mpr
              ⟨⟨x, hx⟩, y, hadj.ne, G.graph.edgeOfAdj_inc_left hadj,
                G.graph.edgeOfAdj_inc_right hadj⟩⟩
        · intro y₁ hy₁ y₂ hy₂ heq'
          have h1 : G.graph.toSimpleGraph.Adj ⟨x, hx⟩ y₁ := (Set.Finite.mem_toFinset _).mp hy₁
          have h2 : G.graph.toSimpleGraph.Adj ⟨x, hx⟩ y₂ := (Set.Finite.mem_toFinset _).mp hy₂
          have heq'' : G.graph.edgeOfAdj h1 = G.graph.edgeOfAdj h2 := Subtype.ext heq'
          rcases G.graph.eq_or_eq_of_inc_of_ne h1.ne (G.graph.edgeOfAdj_inc_left h1)
              (G.graph.edgeOfAdj_inc_right h1) (heq'' ▸ G.graph.edgeOfAdj_inc_right h2) with h | h
          · exact False.elim (h2.ne h.symm)
          · exact h.symm
        · intro e he
          simp only [List.mem_toFinset, List.mem_filter, mem_incList, isTrueBool,
            decide_eq_true_eq] at he
          obtain ⟨⟨_, heE, hxe⟩, _, htr⟩ := he
          obtain ⟨u, v, huv, hue, hve⟩ := (G.graph.isTrueEdge_iff_exists_ne).mp htr
          rcases G.graph.eq_or_eq_of_inc_of_ne huv hue hve hxe with hxu | hxv
          · have hadj : G.graph.toSimpleGraph.Adj ⟨x, hx⟩ v :=
              (G.graph.toSimpleGraph_adj).mpr ⟨hxu ▸ huv, ⟨e, heE⟩, hxe, hve⟩
            refine ⟨v, (Set.Finite.mem_toFinset _).mpr hadj, ?_⟩
            exact congrArg Subtype.val (G.graph.edgeOfAdj_unique hadj hxe hve).symm
          · have hadj : G.graph.toSimpleGraph.Adj ⟨x, hx⟩ u :=
              (G.graph.toSimpleGraph_adj).mpr ⟨hxv ▸ huv.symm, ⟨e, heE⟩, hxe, hue⟩
            refine ⟨u, (Set.Finite.mem_toFinset _).mpr hadj, ?_⟩
            exact congrArg Subtype.val (G.graph.edgeOfAdj_unique hadj hxe hue).symm
      · have hf : G.memVBool x = false :=
          Bool.eq_false_iff.mpr (by simpa [memVBool_eq_true] using hx)
        simp [G.degNat_of_notMem hx, hf]
    rwa [isHighlyComputable_iff, heq]

/-- Iterated `r`-step ball expansion of a list `L` of vertices in `G`. -/
noncomputable def setBallList (G : ComputableRegGraph Δ) (L : List ℕ) : ℕ → List ℕ
  | 0 => dedupNat (L.filter G.memVBool)
  | r + 1 =>
    let prev := G.setBallList L r
    dedupNat (prev ++ prev.flatMap G.nbrList)

lemma mem_setBallList (G : ComputableRegGraph Δ) {L : List ℕ} {r y : ℕ} :
    y ∈ G.setBallList L r ↔
      ∃ hy : y ∈ G.V, ⟨y, hy⟩ ∈ G.graph.toSimpleGraph.setBall {v | v.1 ∈ L} r := by
  induction r generalizing y with
  | zero =>
    simp only [setBallList, mem_dedupNat, List.mem_filter, memVBool_eq_true,
      SimpleGraph.setBall_zero, mem_ofPred_eq]
    exact ⟨fun ⟨hyL, hyV⟩ ↦ ⟨hyV, hyL⟩, fun ⟨hyV, hyL⟩ ↦ ⟨hyL, hyV⟩⟩
  | succ r ih =>
    simp only [setBallList, mem_dedupNat, List.mem_append, List.mem_flatMap, ih, mem_nbrList,
      SimpleGraph.mem_setBall, mem_ofPred_eq]
    constructor
    · rintro (⟨hyV, x, hxL, hxy⟩ | ⟨z, ⟨hzV, x, hxL, hxz⟩, _, hyV, hzy⟩)
      · exact ⟨hyV, x, hxL, hxy.trans (Nat.cast_le.mpr (Nat.le_succ r))⟩
      · refine ⟨hyV, x, hxL, ?_⟩
        have hzy_le : G.graph.toSimpleGraph.edist ⟨z, hzV⟩ ⟨y, hyV⟩ ≤ 1 :=
          (SimpleGraph.Walk.cons hzy .nil).edist_le
        calc G.graph.toSimpleGraph.edist x ⟨y, hyV⟩
            ≤ G.graph.toSimpleGraph.edist x ⟨z, hzV⟩ +
              G.graph.toSimpleGraph.edist ⟨z, hzV⟩ ⟨y, hyV⟩ := G.graph.toSimpleGraph.edist_triangle
          _ ≤ (r : ℕ∞) + 1 := add_le_add hxz hzy_le
          _ = ((r + 1 : ℕ) : ℕ∞) := by norm_cast
    · rintro ⟨hyV, x, hxL, hxy⟩
      obtain ⟨p, hp⟩ := G.graph.toSimpleGraph.exists_walk_of_edist_ne_top
        (ne_of_lt (lt_of_le_of_lt hxy (ENat.natCast_lt_top (r + 1))))
      have hlen : p.length ≤ r + 1 := ENat.natCast_le_natCast.mp (hp.symm ▸ hxy)
      cases hrev : p.reverse with
      | nil =>
        left
        exact ⟨hyV, ⟨y, hyV⟩, hxL, by simp⟩
      | @cons _ z _ hadj q =>
        right
        have hq_len : q.length ≤ r := by
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
          omega
        have hxz : G.graph.toSimpleGraph.edist x z ≤ (r : ℕ∞) := by
          rw [G.graph.toSimpleGraph.edist_comm]
          exact q.edist_le.trans (Nat.cast_le.mpr hq_len)
        exact ⟨z.1, ⟨z.2, x, hxL, hxz⟩, z.2, hyV, hadj.symm⟩

lemma computable_setBallList {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable) :
    Computable₂ G.setBallList := by
  have hbase : Computable (fun q : List ℕ × ℕ ↦ dedupNat (q.1.filter G.memVBool)) :=
    computable_dedupNat.comp
      (computable_list_filter Computable.fst (G.computable_memVBool.comp Computable.snd))
  have hstep : Computable (fun q : (List ℕ × ℕ) × ℕ × List ℕ ↦
      dedupNat (q.2.2 ++ q.2.2.flatMap G.nbrList)) :=
    computable_dedupNat.comp
      (Computable.list_append.comp (Computable.snd.comp Computable.snd)
        (computable_list_flatMap (Computable.snd.comp Computable.snd)
          ((G.computable_nbrList hG).comp Computable.snd)))
  have hrec := computable_nat_rec' (f := Prod.snd)
    (g := fun q : List ℕ × ℕ ↦ dedupNat (q.1.filter G.memVBool))
    (h := fun _ p ↦ dedupNat (p.2 ++ p.2.flatMap G.nbrList))
    Computable.snd hbase hstep
  have heq : (fun q : List ℕ × ℕ ↦ Nat.rec (motive := fun _ ↦ List ℕ)
        (dedupNat (q.1.filter G.memVBool))
        (fun _ prev ↦ dedupNat (prev ++ prev.flatMap G.nbrList)) q.2) =
      fun q ↦ G.setBallList q.1 q.2 := by
    funext ⟨L, r⟩
    induction r with
    | zero => rfl
    | succ r ih => simp [setBallList, ih]
  exact show Computable (fun q : List ℕ × ℕ ↦ G.setBallList q.1 q.2) from heq ▸ hrec

/-- Computable `r`-ball around a vertex `x` in `G`. -/
noncomputable def ballList (G : ComputableRegGraph Δ) (x r : ℕ) : List ℕ :=
  G.setBallList [x] r

lemma mem_ballList (G : ComputableRegGraph Δ) {x r y : ℕ} :
    y ∈ G.ballList x r ↔
      ∃ (hx : x ∈ G.V) (hy : y ∈ G.V), G.graph.toSimpleGraph.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ r := by
  simp only [ballList, mem_setBallList, SimpleGraph.mem_setBall, mem_ofPred_eq, List.mem_singleton]
  exact ⟨fun ⟨hy, ⟨_, hx'⟩, rfl, hxy⟩ ↦ ⟨hx', hy, hxy⟩,
    fun ⟨hx, hy, hxy⟩ ↦ ⟨hy, ⟨x, hx⟩, rfl, hxy⟩⟩

lemma computable_ballList {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable) :
    Computable₂ G.ballList :=
  (G.computable_setBallList hG).comp
    (Computable.list_cons.comp Computable.fst (Computable.const [])) Computable.snd

/-! ### Stage-by-Stage Computable Toast Construction (`thm:comptoast`) -/

/-- Convert a list `L : List ℕ` into the `Finset` of vertices of `G` appearing in `L`. -/
noncomputable def toVertexFinset (G : ComputableRegGraph Δ) (L : List ℕ) :
    Finset {x : ℕ // x ∈ G.V} := by
  classical
  exact L.toFinset.attach.filterMap
    (fun p ↦ if hx : p.1 ∈ G.V then some ⟨p.1, hx⟩ else none)
    (by
      intro a b c ha hb
      simp only [Option.mem_def] at ha hb
      split_ifs at ha with haV
      split_ifs at hb with hbV
      exact Subtype.ext (congrArg (Subtype.val : {x : ℕ // x ∈ G.V} → ℕ)
        ((Option.some.inj ha).trans (Option.some.inj hb).symm)))

lemma mem_toVertexFinset (G : ComputableRegGraph Δ) {L : List ℕ} {v : {x : ℕ // x ∈ G.V}} :
    v ∈ G.toVertexFinset L ↔ v.1 ∈ L := by
  classical
  simp only [toVertexFinset, Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hxL, hx⟩
    split_ifs at hx with hxV
    cases hx; exact List.mem_toFinset.mp hxL
  · intro hvL
    exact ⟨v.1, List.mem_toFinset.mpr hvL, by simp [v.2]⟩

lemma toVertexFinset_eq_of_subset (G : ComputableRegGraph Δ) {L : List ℕ}
    (hs : ∀ x ∈ L.toFinset, x ∈ G.V) :
    L.toFinset.attach.map
      ⟨fun (p : {x : ℕ // x ∈ L.toFinset}) ↦ (⟨p.1, hs p.1 p.2⟩ : {x : ℕ // x ∈ G.V}),
       fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x : ℕ // x ∈ G.V} → ℕ) h)⟩ =
    G.toVertexFinset L := by
  ext v
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, List.mem_toFinset,
    mem_toVertexFinset]
  exact ⟨fun ⟨_, hxL, heq⟩ ↦ (congrArg Subtype.val heq) ▸ hxL,
    fun hvL ↦ ⟨v.1, hvL, rfl⟩⟩

lemma card_toVertexFinset_eq (G : ComputableRegGraph Δ) {L : List ℕ} (hV : ∀ y ∈ L, y ∈ G.V) :
    (G.toVertexFinset L).card = (sortDedupNat L).length := by
  rw [← List.toFinset_card_of_nodup (nodup_sortDedupNat L)]
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    exact List.mem_toFinset.mpr (mem_sortDedupNat.mpr ((G.mem_toVertexFinset).mp hv))
  · intro _ _ _ _ heq; exact Subtype.ext heq
  · intro y hy
    have hyL := mem_sortDedupNat.mp (List.mem_toFinset.mp hy)
    exact ⟨⟨y, hV y hyL⟩, (G.mem_toVertexFinset).mpr hyL, rfl⟩

/-- Boolean check of toast separation condition (1) between lists `B` and `C` at parameter `l`. -/
noncomputable def toastCompatBool (G : ComputableRegGraph Δ) (l : ℕ) (B C : List ℕ) : Bool :=
  (G.setBallList B l).all (fun y ↦ C.any (· == y)) ||
  (G.setBallList C l).all (fun y ↦ B.any (· == y)) ||
  (G.setBallList B l).all (fun y ↦ !(C.any (· == y)))

lemma toastCompatBool_eq_true (G : ComputableRegGraph Δ) {l : ℕ} {B C : List ℕ} :
    G.toastCompatBool l B C = true ↔
      G.graph.toSimpleGraph.setBall (G.toVertexFinset B : Set _) l ⊆ (G.toVertexFinset C : Set _) ∨
      G.graph.toSimpleGraph.setBall (G.toVertexFinset C : Set _) l ⊆ (G.toVertexFinset B : Set _) ∨
      ∀ x ∈ G.toVertexFinset B, ∀ y ∈ G.toVertexFinset C,
        (l : ℕ∞) < G.graph.toSimpleGraph.edist x y := by
  have hsetB : {v : {x : ℕ // x ∈ G.V} | v.1 ∈ B} = (G.toVertexFinset B : Set _) := by
    ext v; simp [mem_toVertexFinset]
  have hsetC : {v : {x : ℕ // x ∈ G.V} | v.1 ∈ C} = (G.toVertexFinset C : Set _) := by
    ext v; simp [mem_toVertexFinset]
  simp only [toastCompatBool, Bool.or_eq_true, or_assoc, List.all_eq_true,
    Bool.not_eq_true', List.any_eq_true, List.any_eq_false, beq_iff_eq,
    mem_setBallList, hsetB, hsetC]
  refine or_congr ?_ (or_congr ?_ ?_)
  · exact ⟨fun h v hv ↦
        let ⟨_, hyC, heq⟩ := h v.1 ⟨v.2, hv⟩; (G.mem_toVertexFinset).mpr (heq ▸ hyC),
      fun h y ⟨hyV, hyB⟩ ↦ ⟨y, (G.mem_toVertexFinset).mp (h hyB), rfl⟩⟩
  · exact ⟨fun h v hv ↦
        let ⟨_, hyB, heq⟩ := h v.1 ⟨v.2, hv⟩; (G.mem_toVertexFinset).mpr (heq ▸ hyB),
      fun h y ⟨hyV, hyC⟩ ↦ ⟨y, (G.mem_toVertexFinset).mp (h hyC), rfl⟩⟩
  · constructor
    · intro h x hxB y hyC
      by_contra hle
      exact h y.1 ⟨y.2, ⟨x, hxB, not_lt.mp hle⟩⟩ y.1 ((G.mem_toVertexFinset).mp hyC) rfl
    · intro h y ⟨hyV, x, hxB, hxy⟩ z hzC heq
      subst heq
      exact not_lt_of_ge hxy (h x hxB ⟨z, hyV⟩ ((G.mem_toVertexFinset).mpr hzC))

lemma computable_toastCompatBool {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable) (l : ℕ) :
    Computable₂ (G.toastCompatBool l) := by
  have hballB : Computable (fun p : List ℕ × List ℕ ↦ G.setBallList p.1 l) :=
    (G.computable_setBallList hG).comp Computable.fst (Computable.const l)
  have hballC : Computable (fun p : List ℕ × List ℕ ↦ G.setBallList p.2 l) :=
    (G.computable_setBallList hG).comp Computable.snd (Computable.const l)
  have h1 : Computable (fun p : List ℕ × List ℕ ↦
      (G.setBallList p.1 l).all (fun y ↦ p.2.any (· == y))) :=
    computable_list_all hballB
      (computable_list_mem_nat.comp (Computable.snd.comp Computable.fst) Computable.snd)
  have h2 : Computable (fun p : List ℕ × List ℕ ↦
      (G.setBallList p.2 l).all (fun y ↦ p.1.any (· == y))) :=
    computable_list_all hballC
      (computable_list_mem_nat.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have h3 : Computable (fun p : List ℕ × List ℕ ↦
      (G.setBallList p.1 l).all (fun y ↦ !(p.2.any (· == y)))) :=
    computable_list_all hballB
      (computable_not
        (computable_list_mem_nat.comp (Computable.snd.comp Computable.fst) Computable.snd))
  exact computable_or (computable_or h1 h2) h3

private lemma exists_radius_toastCompat (G : ComputableRegGraph Δ) (l : ℕ)
    (n : ℕ) (acc : List (ℕ × ℕ)) :
    ∃ r : ℕ,
      (if G.memVBool n then
        acc.all (fun p ↦ G.toastCompatBool l (G.ballList n (r + 1)) (G.ballList p.1 p.2))
      else true) = true := by
  by_cases hn : n ∈ G.V
  · have hmem : G.memVBool n = true := G.memVBool_eq_true.mpr hn
    suffices ∀ (L : List (ℕ × ℕ)), ∃ R : ℕ, ∀ r ≥ R,
        L.all (fun p ↦ G.toastCompatBool l (G.ballList n (r + 1)) (G.ballList p.1 p.2)) = true by
      obtain ⟨R, hR⟩ := this acc
      exact ⟨R, by simp [hmem, hR R le_rfl]⟩
    intro L; induction L with
    | nil => exact ⟨0, fun _ _ ↦ rfl⟩
    | cons p L ih =>
      obtain ⟨R₁, hR₁⟩ := ih
      rcases p with ⟨m, rm⟩
      by_cases hm : m ∈ G.V
      · by_cases hreach : G.graph.toSimpleGraph.Reachable ⟨n, hn⟩ ⟨m, hm⟩
        · obtain ⟨pw, hpw⟩ := G.graph.toSimpleGraph.exists_walk_of_edist_ne_top
            (G.graph.toSimpleGraph.edist_ne_top_iff_reachable.mpr hreach)
          let d := pw.length
          refine ⟨max R₁ (d + rm + l), fun r hr ↦ ?_⟩
          simp only [List.all_cons, Bool.and_eq_true]
          refine ⟨?_, hR₁ r ((le_max_left _ _).trans hr)⟩
          rw [G.toastCompatBool_eq_true]
          right; left
          intro z ⟨y, hyB, hyz⟩
          obtain ⟨_, _, hmy⟩ := (G.mem_ballList).mp ((G.mem_toVertexFinset).mp hyB)
          rw [Finset.mem_coe, G.mem_toVertexFinset, G.mem_ballList]
          refine ⟨hn, z.2, ?_⟩
          calc G.graph.toSimpleGraph.edist ⟨n, hn⟩ z
              ≤ G.graph.toSimpleGraph.edist ⟨n, hn⟩ y + G.graph.toSimpleGraph.edist y z :=
                G.graph.toSimpleGraph.edist_triangle
            _ ≤ (G.graph.toSimpleGraph.edist ⟨n, hn⟩ ⟨m, hm⟩ +
                  G.graph.toSimpleGraph.edist ⟨m, hm⟩ y) + G.graph.toSimpleGraph.edist y z :=
                add_le_add G.graph.toSimpleGraph.edist_triangle le_rfl
            _ ≤ ((d : ℕ∞) + (rm : ℕ∞)) + (l : ℕ∞) := by
                rw [← hpw]; exact add_le_add (add_le_add le_rfl hmy) hyz
            _ = ((d + rm + l : ℕ) : ℕ∞) := by norm_cast
            _ ≤ ((r + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by
                have := (le_max_right R₁ (d + rm + l)).trans hr; omega)
        · refine ⟨R₁, fun r hr ↦ ?_⟩
          simp only [List.all_cons, Bool.and_eq_true]
          refine ⟨?_, hR₁ r hr⟩
          rw [G.toastCompatBool_eq_true]
          right; right
          intro x hxB y hyB
          obtain ⟨_, _, hnx⟩ := (G.mem_ballList).mp ((G.mem_toVertexFinset).mp hxB)
          obtain ⟨_, _, hmy⟩ := (G.mem_ballList).mp ((G.mem_toVertexFinset).mp hyB)
          have hx_r : G.graph.toSimpleGraph.Reachable ⟨n, hn⟩ x :=
            G.graph.toSimpleGraph.edist_ne_top_iff_reachable.mp
              (ne_of_lt (lt_of_le_of_lt hnx (ENat.natCast_lt_top (r + 1))))
          have hy_r : G.graph.toSimpleGraph.Reachable ⟨m, hm⟩ y :=
            G.graph.toSimpleGraph.edist_ne_top_iff_reachable.mp
              (ne_of_lt (lt_of_le_of_lt hmy (ENat.natCast_lt_top rm)))
          have htop : G.graph.toSimpleGraph.edist x y = ⊤ := by
            by_contra hne
            exact hreach ((hx_r.trans
              (G.graph.toSimpleGraph.edist_ne_top_iff_reachable.mp hne)).trans hy_r.symm)
          rw [htop]
          exact ENat.natCast_lt_top l
      · refine ⟨R₁, fun r hr ↦ ?_⟩
        simp only [List.all_cons, Bool.and_eq_true]
        refine ⟨?_, hR₁ r hr⟩
        rw [G.toastCompatBool_eq_true]
        right; left
        intro z ⟨y, hyB, _⟩
        obtain ⟨hm', _⟩ := (G.mem_ballList).mp ((G.mem_toVertexFinset).mp hyB)
        exact False.elim (hm hm')
  · refine ⟨0, ?_⟩
    have hf : G.memVBool n = false :=
      Bool.eq_false_iff.mpr (by simpa [memVBool_eq_true] using hn)
    simp [hf]

/-- Stage `n` step of the computable `l`-toast construction (`thm:comptoast`), storing `(center, r)`
pairs for each ball piece `B(center, r)`. -/
noncomputable def compToastStep (G : ComputableRegGraph Δ) (l : ℕ) (n : ℕ)
    (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if G.memVBool n &&
      !(acc.any (fun p ↦ (G.ballList n 1).all (fun y ↦ (G.ballList p.1 p.2).any (· == y)))) then
    acc ++ [(n, Nat.find (G.exists_radius_toastCompat l n acc) + 1)]
  else acc

/-- List of `(center, radius)` pairs for pieces added in stages `0, ..., n - 1`. -/
noncomputable def compToastBalls (G : ComputableRegGraph Δ) (l : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => G.compToastStep l n (G.compToastBalls l n)

lemma computable_compToastBalls {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable) (l : ℕ) :
    Computable (G.compToastBalls l) := by
  have hball_p : Computable (fun p : ℕ × ℕ ↦ G.ballList p.1 p.2) :=
    (G.computable_ballList hG).comp Computable.fst Computable.snd
  have hpred : Computable₂ (fun (q : ℕ × List (ℕ × ℕ)) (r : ℕ) ↦
      if G.memVBool q.1 then
        q.2.all (fun p ↦ G.toastCompatBool l (G.ballList q.1 (r + 1)) (G.ballList p.1 p.2))
      else true) :=
    computable_ite (G.computable_memVBool.comp (Computable.fst.comp Computable.fst))
      (computable_list_all (Computable.snd.comp Computable.fst)
        ((G.computable_toastCompatBool hG l).comp
          ((G.computable_ballList hG).comp
            (Computable.fst.comp (Computable.fst.comp Computable.fst))
            (Computable.succ.comp (Computable.snd.comp Computable.fst)))
          (hball_p.comp Computable.snd)))
      (Computable.const true)
  have hfind : Computable (fun q : ℕ × List (ℕ × ℕ) ↦
      Nat.find (G.exists_radius_toastCompat l q.1 q.2)) :=
    computable_nat_find hpred (fun q ↦ G.exists_radius_toastCompat l q.1 q.2)
  have hcov_one : Computable₂ (fun (q : ℕ × List (ℕ × ℕ)) (p : ℕ × ℕ) ↦
      (G.ballList q.1 1).all (fun y ↦ (G.ballList p.1 p.2).any (· == y))) :=
    computable_list_all
      ((G.computable_ballList hG).comp (Computable.fst.comp Computable.fst) (Computable.const 1))
      (computable_list_mem_nat.comp (hball_p.comp (Computable.snd.comp Computable.fst))
        Computable.snd)
  have hcond : Computable (fun q : ℕ × List (ℕ × ℕ) ↦
      G.memVBool q.1 &&
        !(q.2.any (fun p ↦ (G.ballList q.1 1).all (fun y ↦ (G.ballList p.1 p.2).any (· == y))))) :=
    computable_and (G.computable_memVBool.comp Computable.fst)
      (computable_not (computable_list_any Computable.snd hcov_one))
  have hstep : Computable (fun q : ℕ × List (ℕ × ℕ) ↦ G.compToastStep l q.1 q.2) :=
    computable_ite hcond
      (Computable.list_concat.comp Computable.snd
        (Computable.pair Computable.fst (Computable.succ.comp hfind)))
      Computable.snd
  have hrec := computable_nat_rec' (f := id) (g := fun _ ↦ ([] : List (ℕ × ℕ)))
    (h := fun _ q ↦ G.compToastStep l q.1 q.2) Computable.id (Computable.const [])
    (hstep.comp Computable.snd)
  have heq : G.compToastBalls l = fun n ↦ Nat.rec (motive := fun _ ↦ List (ℕ × ℕ)) []
      (fun i acc ↦ G.compToastStep l i acc) n := by
    funext n; induction n with
    | zero => rfl
    | succ n ih => simp [compToastBalls, ih]
  rwa [heq]

/-- The set of toast pieces produced by the stagewise construction `compToastBalls`. -/
noncomputable def compToastSet (G : ComputableRegGraph Δ) (l : ℕ) :
    Set (Finset {x : ℕ // x ∈ G.V}) :=
  {C | ∃ n : ℕ, ∃ p ∈ G.compToastBalls l n, G.toVertexFinset (G.ballList p.1 p.2) = C}

private lemma compToastBalls_succ (G : ComputableRegGraph Δ) (l n : ℕ) :
    G.compToastBalls l (n + 1) = G.compToastStep l n (G.compToastBalls l n) := rfl

private lemma compToastBalls_mono (G : ComputableRegGraph Δ) (l : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ p ∈ G.compToastBalls l m, p ∈ G.compToastBalls l n := by
  induction hmn with
  | refl => exact fun _ h ↦ h
  | step _ ih =>
    rename_i k _
    intro p hp
    have hp' := ih p hp
    rw [compToastBalls_succ]; unfold compToastStep
    by_cases hcond : (G.memVBool k &&
        !(G.compToastBalls l k).any
          (fun p ↦ (G.ballList k 1).all (fun y ↦ (G.ballList p.1 p.2).any (· == y)))) = true
    · simp only [hcond, ↓reduceIte]; exact List.mem_append_left _ hp'
    · simp only [hcond]; exact hp'

private lemma compToastBalls_props (G : ComputableRegGraph Δ) (l : ℕ) (n : ℕ) :
    (∀ p ∈ G.compToastBalls l n,
      p.1 < n ∧ p.1 ∈ G.V ∧ 1 ≤ p.2 ∧
      p ∈ G.compToastBalls l (p.1 + 1) ∧
      G.graph.toSimpleGraph.IsConnectedFinset (G.toVertexFinset (G.ballList p.1 p.2))) ∧
    (∀ p₁ ∈ G.compToastBalls l n, ∀ p₂ ∈ G.compToastBalls l n,
      G.toVertexFinset (G.ballList p₁.1 p₁.2) ≠ G.toVertexFinset (G.ballList p₂.1 p₂.2) →
      G.graph.toSimpleGraph.setBall (G.toVertexFinset (G.ballList p₁.1 p₁.2) : Set _) l ⊆
        (G.toVertexFinset (G.ballList p₂.1 p₂.2) : Set _) ∨
      G.graph.toSimpleGraph.setBall (G.toVertexFinset (G.ballList p₂.1 p₂.2) : Set _) l ⊆
        (G.toVertexFinset (G.ballList p₁.1 p₁.2) : Set _) ∨
      ∀ x ∈ G.toVertexFinset (G.ballList p₁.1 p₁.2),
        ∀ y ∈ G.toVertexFinset (G.ballList p₂.1 p₂.2),
          (l : ℕ∞) < G.graph.toSimpleGraph.edist x y) := by
  induction n with
  | zero => simp [compToastBalls]
  | succ n ih =>
    obtain ⟨ih_elem, ih_pair⟩ := ih
    rw [compToastBalls_succ]; unfold compToastStep
    by_cases hcond : (G.memVBool n &&
        !(G.compToastBalls l n).any
          (fun p ↦ (G.ballList n 1).all (fun y ↦ (G.ballList p.1 p.2).any (· == y)))) = true
    · simp only [hcond, ↓reduceIte]
      set r := Nat.find (G.exists_radius_toastCompat l n (G.compToastBalls l n))
      have hn : n ∈ G.V := G.memVBool_eq_true.mp (Bool.and_eq_true _ _ |>.mp hcond).1
      have hB_fin : G.toVertexFinset (G.ballList n (r + 1)) =
          (G.graph.toSimpleGraph.finite_setBall_of_locallyFinite
            G.graph.finite_neighborSet ({⟨n, hn⟩} : Finset _).finite_toSet (r + 1)).toFinset := by
        ext v
        simp only [mem_toVertexFinset, mem_ballList, Set.Finite.mem_toFinset,
          SimpleGraph.mem_setBall, Finset.mem_coe, Finset.mem_singleton]
        exact ⟨fun ⟨_, _, hd⟩ ↦ ⟨⟨n, hn⟩, rfl, hd⟩, fun ⟨_, heq, hd⟩ ↦ ⟨hn, v.2, heq ▸ hd⟩⟩
      have hB_conn : G.graph.toSimpleGraph.IsConnectedFinset
          (G.toVertexFinset (G.ballList n (r + 1))) := by
        rw [hB_fin]
        exact (G.graph.toSimpleGraph.isConnectedFinset_singleton ⟨n, hn⟩).setBall_toFinset
          G.graph.finite_neighborSet (r + 1)
      have hB_compat : ∀ p ∈ G.compToastBalls l n,
          G.toastCompatBool l (G.ballList n (r + 1)) (G.ballList p.1 p.2) = true := by
        intro p hp
        have hs := Nat.find_spec (G.exists_radius_toastCompat l n (G.compToastBalls l n))
        change (if G.memVBool n then (G.compToastBalls l n).all
          (fun p ↦ G.toastCompatBool l (G.ballList n (r + 1)) (G.ballList p.1 p.2))
          else true) = true at hs
        have hall : ∀ x ∈ G.compToastBalls l n,
            G.toastCompatBool l (G.ballList n (r + 1)) (G.ballList x.1 x.2) = true := by
          simpa only [G.memVBool_eq_true.mpr hn, ↓reduceIte, List.all_eq_true] using hs
        exact hall p hp
      have hself_mem : (n, r + 1) ∈ G.compToastBalls l (n + 1) := by
        rw [compToastBalls_succ]; unfold compToastStep; simp only [hcond, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · obtain ⟨h1, h2, h3, h4, h5⟩ := ih_elem p hp
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, h5⟩
        · exact ⟨Nat.lt_succ_self n, hn, Nat.succ_le_succ (Nat.zero_le r), hself_mem, hB_conn⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        simp only [List.mem_append, List.mem_singleton] at hp₁ hp₂
        rcases hp₁ with hp₁ | rfl <;> rcases hp₂ with hp₂ | rfl
        · exact ih_pair p₁ hp₁ p₂ hp₂ hne
        · rcases (G.toastCompatBool_eq_true).mp (hB_compat p₁ hp₁) with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr fun x hx y hy ↦ G.graph.toSimpleGraph.edist_comm ▸ h y hy x hx)
        · exact (G.toastCompatBool_eq_true).mp (hB_compat p₂ hp₂)
        · exact False.elim (hne rfl)
    · simp only [hcond]
      refine ⟨fun p hp ↦ ?_, ih_pair⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih_elem p hp
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, h5⟩

private lemma compToastBalls_covers_ball_one (G : ComputableRegGraph Δ) (l : ℕ)
    {n : ℕ} (hn : n ∈ G.V) :
    ∃ p ∈ G.compToastBalls l (n + 1), ∀ y ∈ G.ballList n 1, y ∈ G.ballList p.1 p.2 := by
  rw [compToastBalls_succ]; unfold compToastStep
  by_cases hcond : (G.memVBool n &&
      !(G.compToastBalls l n).any
        (fun p ↦ (G.ballList n 1).all (fun y ↦ (G.ballList p.1 p.2).any (· == y)))) = true
  · simp only [hcond, ↓reduceIte]
    set r := Nat.find (G.exists_radius_toastCompat l n (G.compToastBalls l n))
    refine ⟨(n, r + 1), List.mem_append_right _ (List.mem_singleton_self _), fun y hy ↦ ?_⟩
    obtain ⟨_, hyV, hny⟩ := (G.mem_ballList).mp hy
    exact (G.mem_ballList).mpr ⟨hn, hyV, hny.trans (Nat.cast_le.mpr (by omega))⟩
  · simp only [hcond]
    have hcov : (G.compToastBalls l n).any
        (fun p ↦ (G.ballList n 1).all (fun y ↦ (G.ballList p.1 p.2).any (· == y))) = true := by
      by_contra h
      exact hcond (by simp [G.memVBool_eq_true.mpr hn, Bool.eq_false_iff.mpr h])
    obtain ⟨p, hp, hall⟩ := List.any_eq_true.mp hcov
    refine ⟨p, hp, fun y hy ↦ ?_⟩
    obtain ⟨_, hy', heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall y hy)
    exact (beq_iff_eq.mp heq) ▸ hy'

/-- Boolean membership test for `compToastSet G l`. -/
noncomputable def compToastMemBool (G : ComputableRegGraph Δ) (l : ℕ) (L : List ℕ) : Bool :=
  (G.compToastBalls l (listMaxNat L + 1)).any (fun p ↦ sameFinsetBool (G.ballList p.1 p.2) L)

lemma compToastMemBool_eq_true (G : ComputableRegGraph Δ) (l : ℕ) {L : List ℕ} :
    G.compToastMemBool l L = true ↔
      ∃ (hs : ∀ x ∈ L.toFinset, x ∈ G.V),
        L.toFinset.attach.map
          ⟨fun (p : {x : ℕ // x ∈ L.toFinset}) ↦ (⟨p.1, hs p.1 p.2⟩ : {x : ℕ // x ∈ G.V}),
           fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x : ℕ // x ∈ G.V} → ℕ) h)⟩ ∈
        G.compToastSet l := by
  simp only [compToastMemBool, List.any_eq_true, sameFinsetBool_eq_true]
  constructor
  · rintro ⟨p, hp, hsame⟩
    have hs : ∀ x ∈ L.toFinset, x ∈ G.V := fun x hx ↦
      ((G.mem_ballList).mp ((hsame x).mpr (List.mem_toFinset.mp hx))).2.1
    refine ⟨hs, ?_⟩
    rw [G.toVertexFinset_eq_of_subset hs]
    refine ⟨listMaxNat L + 1, p, hp, ?_⟩
    ext v; simp [mem_toVertexFinset, hsame]
  · rintro ⟨hs, n, p, hp, hpeq⟩
    rw [G.toVertexFinset_eq_of_subset hs] at hpeq
    have hprops := (G.compToastBalls_props l n).1 p hp
    have hsame : ∀ x : ℕ, x ∈ G.ballList p.1 p.2 ↔ x ∈ L := by
      intro x
      constructor
      · intro hxB
        have hxV : x ∈ G.V := ((G.mem_ballList).mp hxB).2.1
        have hmem : (⟨x, hxV⟩ : {u // u ∈ G.V}) ∈ G.toVertexFinset L :=
          hpeq ▸ (G.mem_toVertexFinset).mpr hxB
        exact (G.mem_toVertexFinset).mp hmem
      · intro hxL
        have hxV : x ∈ G.V := hs x (List.mem_toFinset.mpr hxL)
        have hmem : (⟨x, hxV⟩ : {u // u ∈ G.V}) ∈ G.toVertexFinset (G.ballList p.1 p.2) :=
          hpeq.symm ▸ (G.mem_toVertexFinset).mpr hxL
        exact (G.mem_toVertexFinset).mp hmem
    have hp1_in_B : p.1 ∈ G.ballList p.1 p.2 :=
      (G.mem_ballList).mpr ⟨hprops.2.1, hprops.2.1, by simp⟩
    have hp1_le : p.1 + 1 ≤ listMaxNat L + 1 :=
      Nat.succ_le_succ (le_listMaxNat ((hsame p.1).mp hp1_in_B))
    exact ⟨p, G.compToastBalls_mono l hp1_le p hprops.2.2.2.1, hsame⟩

lemma computable_compToastMemBool {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable) (l : ℕ) :
    Computable (G.compToastMemBool l) :=
  computable_list_any
    ((G.computable_compToastBalls hG l).comp (Computable.succ.comp computable_listMaxNat))
    (computable_sameFinsetBool.comp
      ((G.computable_ballList hG).comp
        (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      Computable.fst)

/-- `compToastSet G l` is a computable `l`-toast for any highly computable `G`. -/
theorem compToastSet_isComputableToast {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable)
    (l : ℕ) : IsComputableToast G l (G.compToastSet l) := by
  classical
  rw [isComputableToast_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro C ⟨n, p, hp, rfl⟩
    exact ((G.compToastBalls_props l n).1 p hp).2.2.2.2
  · rintro C D ⟨n₁, p₁, hp₁, rfl⟩ ⟨n₂, p₂, hp₂, rfl⟩ hne
    let N := max n₁ n₂
    exact (G.compToastBalls_props l N).2 p₁ (G.compToastBalls_mono l (le_max_left _ _) p₁ hp₁)
      p₂ (G.compToastBalls_mono l (le_max_right _ _) p₂ hp₂) hne
  · intro x y hxy
    obtain ⟨p⟩ := hxy
    induction p with
    | @nil u =>
      obtain ⟨q, hq, hcov⟩ := G.compToastBalls_covers_ball_one l u.2
      refine ⟨G.toVertexFinset (G.ballList q.1 q.2), ⟨u.1 + 1, q, hq, rfl⟩, ?_, ?_⟩
      · exact (G.mem_toVertexFinset).mpr (hcov u.1 ((G.mem_ballList).mpr ⟨u.2, u.2, by simp⟩))
      · exact (G.mem_toVertexFinset).mpr (hcov u.1 ((G.mem_ballList).mpr ⟨u.2, u.2, by simp⟩))
    | @cons a b c hadj q ih =>
      obtain ⟨C, hC, hbC, hcC⟩ := ih
      obtain ⟨r, hr, hcov⟩ := G.compToastBalls_covers_ball_one l a.2
      let D := G.toVertexFinset (G.ballList r.1 r.2)
      have hD : D ∈ G.compToastSet l := ⟨a.1 + 1, r, hr, rfl⟩
      have haD : a ∈ D :=
        (G.mem_toVertexFinset).mpr (hcov a.1 ((G.mem_ballList).mpr ⟨a.2, a.2, by simp⟩))
      have hbD : b ∈ D :=
        (G.mem_toVertexFinset).mpr
          (hcov b.1 ((G.mem_ballList).mpr ⟨a.2, b.2, (SimpleGraph.Walk.cons hadj .nil).edist_le⟩))
      by_cases hCD : C = D
      · exact ⟨D, hD, haD, hCD ▸ hcC⟩
      · obtain ⟨n₁, p₁, hp₁, rfl⟩ := hC
        let N := max n₁ (a.1 + 1)
        rcases (G.compToastBalls_props l N).2
            p₁ (G.compToastBalls_mono l (le_max_left _ _) p₁ hp₁)
            r (G.compToastBalls_mono l (le_max_right _ _) r hr) hCD with h1 | h2 | hsep
        · have hsub : G.toVertexFinset (G.ballList p₁.1 p₁.2) ⊆ D := fun z hz ↦
            h1 (G.graph.toSimpleGraph.self_subset_setBall _ l hz)
          exact ⟨D, hD, haD, hsub hcC⟩
        · have hsub : D ⊆ G.toVertexFinset (G.ballList p₁.1 p₁.2) := fun z hz ↦
            h2 (G.graph.toSimpleGraph.self_subset_setBall _ l hz)
          exact ⟨G.toVertexFinset (G.ballList p₁.1 p₁.2), ⟨n₁, p₁, hp₁, rfl⟩, hsub haD, hcC⟩
        · exact False.elim (not_lt_of_ge (by simp : G.graph.toSimpleGraph.edist b b ≤ (l : ℕ∞))
            (hsep b hbC b hbD))
  · rw [computablePred_iff_computable_decide]
    have heq : (fun L : List ℕ ↦ decide (∃ (hs : ∀ x ∈ L.toFinset, x ∈ G.V),
        L.toFinset.attach.map
          ⟨fun (p : {x : ℕ // x ∈ L.toFinset}) ↦ (⟨p.1, hs p.1 p.2⟩ : {x : ℕ // x ∈ G.V}),
           fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x : ℕ // x ∈ G.V} → ℕ) h)⟩ ∈
        G.compToastSet l)) = G.compToastMemBool l := by
      funext L
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, G.compToastMemBool_eq_true]
    exact heq ▸ G.computable_compToastMemBool hG l

/-- **Theorem `thm:comptoast`** (`main.tex:156-168`): every highly computable `Δ`-regular graph
admits a computable `l`-toast for every `l ∈ ℕ`. -/
theorem exists_isComputableToast (G : ComputableRegGraph Δ) (hG : G.IsHighlyComputable) (l : ℕ) :
    ∃ 𝒞, IsComputableToast G l 𝒞 :=
  ⟨G.compToastSet l, G.compToastSet_isComputableToast hG l⟩

/-! ### Computable Minimal-Piece Selector for `compToastSet` -/

private noncomputable def pickMinBall (G : ComputableRegGraph Δ) (acc : List ℕ) (p : ℕ × ℕ) :
    List ℕ :=
  let sD := sortDedupNat (G.ballList p.1 p.2)
  if decide (sD.length < acc.length) then sD else acc

private lemma computable_pickMinBall {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable) :
    Computable₂ G.pickMinBall := by
  have hsD : Computable (fun q : List ℕ × ℕ × ℕ ↦ sortDedupNat (G.ballList q.2.1 q.2.2)) :=
    computable_sortDedupNat.comp
      ((G.computable_ballList hG).comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
  exact computable_ite
    (computable_nat_lt.comp (Computable.list_length.comp hsD)
      (Computable.list_length.comp Computable.fst))
    hsD Computable.fst

/-- Computable strictly-sorted list of vertices of the unique `⊆`-minimal piece of
`compToastSet G l` containing `x` (or `[]` if `x ∉ G.V`). -/
noncomputable def compToastMinPieceList (G : ComputableRegGraph Δ) (l : ℕ) (x : ℕ) : List ℕ :=
  Option.casesOn (motive := fun _ ↦ List ℕ)
    ((G.compToastBalls l (x + 1)).find? (fun p ↦ (G.ballList p.1 p.2).any (· == x)))
    []
    (fun p₀ ↦
      let C₀ := G.ballList p₀.1 p₀.2
      let cands := (G.compToastBalls l (listMaxNat C₀ + 1)).filter
        (fun p ↦ (G.ballList p.1 p.2).any (· == x))
      cands.foldl G.pickMinBall (sortDedupNat C₀))

lemma computable_compToastMinPieceList {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable)
    (l : ℕ) : Computable (G.compToastMinPieceList l) := by
  have hball_p : Computable (fun p : ℕ × ℕ ↦ G.ballList p.1 p.2) :=
    (G.computable_ballList hG).comp Computable.fst Computable.snd
  have hfind : Computable (fun x : ℕ ↦
      (G.compToastBalls l (x + 1)).find? (fun p ↦ (G.ballList p.1 p.2).any (· == x))) :=
    computable_list_find?
      ((G.computable_compToastBalls hG l).comp Computable.succ)
      (computable_list_mem_nat.comp (hball_p.comp Computable.snd) Computable.fst)
  have hc0 : Computable (fun q : ℕ × ℕ × ℕ ↦ G.ballList q.2.1 q.2.2) :=
    hball_p.comp Computable.snd
  have hcands : Computable (fun q : ℕ × ℕ × ℕ ↦
      (G.compToastBalls l (listMaxNat (G.ballList q.2.1 q.2.2) + 1)).filter
        (fun p ↦ (G.ballList p.1 p.2).any (· == q.1))) :=
    computable_list_filter
      ((G.computable_compToastBalls hG l).comp
        (Computable.succ.comp (computable_listMaxNat.comp hc0)))
      (computable_list_mem_nat.comp (hball_p.comp Computable.snd)
        (Computable.fst.comp Computable.fst))
  have hsome : Computable (fun q : ℕ × ℕ × ℕ ↦
      let C₀ := G.ballList q.2.1 q.2.2
      let cands := (G.compToastBalls l (listMaxNat C₀ + 1)).filter
        (fun p ↦ (G.ballList p.1 p.2).any (· == q.1))
      cands.foldl G.pickMinBall (sortDedupNat C₀)) :=
    computable_list_foldl hcands (computable_sortDedupNat.comp hc0)
      (h := fun _ r ↦ G.pickMinBall r.1 r.2)
      ((G.computable_pickMinBall hG).comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
  exact computable_option_casesOn' hfind (Computable.const []) hsome

lemma pairwise_lt_compToastMinPieceList (G : ComputableRegGraph Δ) (l x : ℕ) :
    (G.compToastMinPieceList l x).Pairwise (· < ·) := by
  unfold compToastMinPieceList
  cases (G.compToastBalls l (x + 1)).find? (fun p ↦ (G.ballList p.1 p.2).any (· == x)) with
  | none => exact List.Pairwise.nil
  | some p₀ =>
    suffices ∀ (L : List (ℕ × ℕ)) (acc : List ℕ), acc.Pairwise (· < ·) →
        (L.foldl G.pickMinBall acc).Pairwise (· < ·) from this _ _ (pairwise_lt_sortDedupNat _)
    intro L; induction L with
    | nil => exact fun _ h ↦ h
    | cons p L ih =>
      intro acc hacc; rw [List.foldl_cons]; apply ih
      unfold pickMinBall; dsimp only; split_ifs
      · exact pairwise_lt_sortDedupNat _
      · exact hacc

lemma compToastMinPieceList_spec {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable)
    (l : ℕ) {x : ℕ} (hx : x ∈ G.V) :
    (∀ y ∈ G.compToastMinPieceList l x, y ∈ G.V) ∧
    G.toVertexFinset (G.compToastMinPieceList l x) ∈ G.compToastSet l ∧
    (⟨x, hx⟩ : {u // u ∈ G.V}) ∈ G.toVertexFinset (G.compToastMinPieceList l x) ∧
    ∀ C ∈ G.compToastSet l, (⟨x, hx⟩ : {u // u ∈ G.V}) ∈ C →
      G.toVertexFinset (G.compToastMinPieceList l x) ⊆ C := by
  have hT : G.graph.toSimpleGraph.IsToast l (G.compToastSet l) :=
    ((isComputableToast_iff G l (G.compToastSet l)).mp (G.compToastSet_isComputableToast hG l)).1
  obtain ⟨qcov, hqcov, hcov⟩ := G.compToastBalls_covers_ball_one l hx
  have hxqcov : (G.ballList qcov.1 qcov.2).any (· == x) = true :=
    List.any_eq_true.mpr ⟨x, hcov x ((G.mem_ballList).mpr ⟨hx, hx, by simp⟩), by simp⟩
  have hfind_ne :
      ((G.compToastBalls l (x + 1)).find? (fun p ↦ (G.ballList p.1 p.2).any (· == x))).isSome :=
    List.find?_isSome.mpr ⟨qcov, hqcov, hxqcov⟩
  obtain ⟨p₀, hp₀eq⟩ := Option.isSome_iff_exists.mp hfind_ne
  have hp₀_mem : p₀ ∈ G.compToastBalls l (x + 1) := List.mem_of_find?_eq_some hp₀eq
  have hxp₀ : x ∈ G.ballList p₀.1 p₀.2 := by
    have hsome : (G.ballList p₀.1 p₀.2).any (· == x) = true :=
      List.find?_some (p := fun p : ℕ × ℕ ↦ (G.ballList p.1 p.2).any (· == x)) hp₀eq
    obtain ⟨_, hy, heq⟩ := List.any_eq_true.mp hsome
    exact (beq_iff_eq.mp heq) ▸ hy
  let C₀ := G.ballList p₀.1 p₀.2
  let N := listMaxNat C₀ + 1
  let cands := (G.compToastBalls l N).filter (fun p ↦ (G.ballList p.1 p.2).any (· == x))
  have hp₀_props := (G.compToastBalls_props l (x + 1)).1 p₀ hp₀_mem
  have hp₀_in_N : p₀ ∈ G.compToastBalls l N :=
    G.compToastBalls_mono l (Nat.succ_le_succ (le_listMaxNat
      ((G.mem_ballList).mpr ⟨hp₀_props.2.1, hp₀_props.2.1, by simp⟩))) p₀ hp₀_props.2.2.2.1
  have hfold_props : ∀ (L : List (ℕ × ℕ)) (acc : List ℕ),
      (∃ q ∈ G.compToastBalls l N, x ∈ G.ballList q.1 q.2 ∧
        acc = sortDedupNat (G.ballList q.1 q.2)) →
      (∀ q ∈ L, q ∈ G.compToastBalls l N ∧ x ∈ G.ballList q.1 q.2) →
      (∃ q ∈ G.compToastBalls l N, x ∈ G.ballList q.1 q.2 ∧
        L.foldl G.pickMinBall acc = sortDedupNat (G.ballList q.1 q.2)) ∧
      (L.foldl G.pickMinBall acc).length ≤ acc.length ∧
      ∀ q ∈ L, (L.foldl G.pickMinBall acc).length ≤ (sortDedupNat (G.ballList q.1 q.2)).length := by
    intro L; induction L with
    | nil => exact fun _ hacc _ ↦ ⟨hacc, le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | cons q L ih =>
      intro acc hacc hL
      have hq := hL q (List.mem_cons_self ..)
      have hacc' : ∃ r ∈ G.compToastBalls l N, x ∈ G.ballList r.1 r.2 ∧
          G.pickMinBall acc q = sortDedupNat (G.ballList r.1 r.2) := by
        unfold pickMinBall; dsimp only; split_ifs
        · exact ⟨q, hq.1, hq.2, rfl⟩
        · exact hacc
      have hle_acc : (G.pickMinBall acc q).length ≤ acc.length := by
        unfold pickMinBall; dsimp only; split_ifs with hlt
        · exact Nat.le_of_lt (of_decide_eq_true hlt)
        · exact le_rfl
      have hle_q : (G.pickMinBall acc q).length ≤ (sortDedupNat (G.ballList q.1 q.2)).length := by
        unfold pickMinBall; dsimp only; split_ifs with hlt
        · exact le_rfl
        · exact Nat.le_of_not_lt (of_decide_eq_false (Bool.eq_false_iff.mpr hlt))
      obtain ⟨h1, h2, h3⟩ :=
        ih (G.pickMinBall acc q) hacc' fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
      refine ⟨h1, h2.trans hle_acc, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h2.trans hle_q
      · exact h3 r hr
  have hcands_sub : ∀ q ∈ cands, q ∈ G.compToastBalls l N ∧ x ∈ G.ballList q.1 q.2 := by
    intro q hq
    simp only [cands, List.mem_filter, List.any_eq_true, beq_iff_eq] at hq
    obtain ⟨h1, _, hy, rfl⟩ := hq; exact ⟨h1, hy⟩
  obtain ⟨⟨q, hq_N, hxq, hres_eq⟩, hres_le_c0, hmin_len⟩ :=
    hfold_props cands (sortDedupNat C₀) ⟨p₀, hp₀_in_N, hxp₀, rfl⟩ hcands_sub
  have hmin_eq : G.compToastMinPieceList l x = sortDedupNat (G.ballList q.1 q.2) := by
    unfold compToastMinPieceList; rw [hp₀eq]; exact hres_eq
  have hqV : ∀ y ∈ G.ballList q.1 q.2, y ∈ G.V := fun y hy ↦ ((G.mem_ballList).mp hy).2.1
  have hfin_eq : G.toVertexFinset (sortDedupNat (G.ballList q.1 q.2)) =
      G.toVertexFinset (G.ballList q.1 q.2) := by
    ext v; simp [mem_toVertexFinset, mem_sortDedupNat]
  rw [hmin_eq]
  refine ⟨fun y hy ↦ hqV y (mem_sortDedupNat.mp hy), by rw [hfin_eq]; exact ⟨N, q, hq_N, rfl⟩,
    by rw [hfin_eq]; exact (G.mem_toVertexFinset).mpr hxq, fun C hC hxC ↦ ?_⟩
  rw [hfin_eq]
  rcases hT.subset_or_subset_of_mem ⟨N, q, hq_N, rfl⟩ hC
      ((G.mem_toVertexFinset).mpr hxq) hxC with hqC | hCq
  · exact hqC
  · have hq_sub_C₀ : G.toVertexFinset (G.ballList q.1 q.2) ⊆ G.toVertexFinset C₀ := by
      rcases hT.subset_or_subset_of_mem ⟨N, q, hq_N, rfl⟩ ⟨x + 1, p₀, hp₀_mem, rfl⟩
          ((G.mem_toVertexFinset (v := ⟨x, hx⟩)).mpr hxq)
          ((G.mem_toVertexFinset (v := ⟨x, hx⟩)).mpr hxp₀) with h1 | h2
      · exact h1
      · have hcard_le : (G.toVertexFinset (G.ballList q.1 q.2)).card ≤
            (G.toVertexFinset C₀).card := by
          rw [G.card_toVertexFinset_eq hqV,
            G.card_toVertexFinset_eq (fun y hy ↦ ((G.mem_ballList).mp hy).2.1)]
          simpa [hres_eq] using hres_le_c0
        exact (Finset.eq_of_subset_of_card_le h2 hcard_le).symm ▸ Finset.Subset.rfl
    obtain ⟨nC, pC, hpC, rfl⟩ := hC
    have hpC_props := (G.compToastBalls_props l nC).1 pC hpC
    have hpC1_in_C₀ : pC.1 ∈ C₀ :=
      (G.mem_toVertexFinset (v := ⟨pC.1, hpC_props.2.1⟩)).mp ((hCq.trans hq_sub_C₀)
        ((G.mem_toVertexFinset (v := ⟨pC.1, hpC_props.2.1⟩)).mpr
          ((G.mem_ballList).mpr ⟨hpC_props.2.1, hpC_props.2.1, by simp⟩)))
    have hpC_cands : pC ∈ cands :=
      List.mem_filter.mpr ⟨G.compToastBalls_mono l (Nat.succ_le_succ (le_listMaxNat hpC1_in_C₀))
        pC hpC_props.2.2.2.1, List.any_eq_true.mpr ⟨x, (G.mem_toVertexFinset).mp hxC, by simp⟩⟩
    have hcard_le : (G.toVertexFinset (G.ballList q.1 q.2)).card ≤
        (G.toVertexFinset (G.ballList pC.1 pC.2)).card := by
      rw [G.card_toVertexFinset_eq hqV,
        G.card_toVertexFinset_eq (fun y hy ↦ ((G.mem_ballList).mp hy).2.1)]
      simpa [hres_eq] using hmin_len pC hpC_cands
    exact (Finset.eq_of_subset_of_card_le hCq hcard_le).symm ▸ Finset.Subset.rfl

end ComputableRegGraph

end Papers.arxiv_2208_06689
