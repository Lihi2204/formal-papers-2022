module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.ColoredDigraph

import Mathlib.Tactic

/-!
# Word Algebra, Best-Word Bijection, and Inclusion–Exclusion

This module formalizes the free-monoid word algebra and Inclusion–Exclusion expansion in Section 3
of Sudip Bera, *A matrix for counting paths in acyclic colored digraphs* (`arXiv:2204.03367`,
`GEN_OF_STANLEY_THM_5__R1_7_4_22_.tex`), building on `Papers.arxiv_2204_03367.Defs`:

1. **Nice words, bad pairs, best words, and evaluation**: `instBotColoredDigraph`, `bot_ofColor`,
   definitional/simplicity lemmas, decidability instances, and `wordEvalHom_single`.
2. **Option-map encoding and path-weight bijection**: Bijection between `V → Option C` and nice
   words (`wordOfOptionMap`, `optionMapOfWord`), finite enumerations `niceWordsFinset` and
   `bestWordsFinset`, and `eval_bestWords_eq_one_add_sum_pathWeight`.
3. **Inclusion–Exclusion expansion and $W_0$ evaluation**: `pieTerm`,
   `sum_bestWords_eq_alternating_pieTerm_succ`, `sum_bestWords_eq_alternating_pieTerm`, and
   `wordEvalHom_pieTerm_zero`.
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

@[expose] public section

open Finset

section WordAlgebra

variable {V C : Type*}

/-- Empty colored digraph on `V` with no arcs of any color. -/
instance instBotColoredDigraph : Bot (ColoredDigraph V C) where
  bot := ⟨fun _ ↦ ⊥⟩

/-- The monochromatic digraph of any color in `⊥ : ColoredDigraph V C` is `⊥`. -/
@[simp]
theorem bot_ofColor (c : C) : ((⊥ : ColoredDigraph V C).ofColor c) = ⊥ := rfl

/-- Definitional unfolding of `ColoredDigraph.IsNiceWord`. -/
lemma isNiceWord_def [LT V] (w : FreeMonoid (V × C)) :
    IsNiceWord w = (w.toList.map Prod.fst).IsChain (· < ·) := rfl

/-- The empty word `1` is nice. -/
@[simp]
theorem isNiceWord_one [LT V] : IsNiceWord (1 : FreeMonoid (V × C)) := by simp [isNiceWord_def]

/-- Every single-letter word is nice. -/
@[simp]
theorem isNiceWord_of [LT V] (p : V × C) : IsNiceWord (FreeMonoid.of p) := by simp [isNiceWord_def]

/-- Computable decidability of `IsNiceWord` when `<` on `V` is decidable. -/
instance instDecidablePredIsNiceWord [LT V] [DecidableLT V] :
    DecidablePred (IsNiceWord (V := V) (C := C)) := fun w ↦
  inferInstanceAs (Decidable ((w.toList.map Prod.fst).IsChain (· < ·)))

/-- Definitional unfolding of `ColoredDigraph.IsBadPair`. -/
lemma isBadPair_def [LT V] (G : ColoredDigraph V C) (a b : V × C) :
    IsBadPair G a b = (a.1 < b.1 ∧ ¬ (G.ofColor a.2).Adj a.1 b.1) := rfl

/-- Computable decidability of `IsBadPair` when vertex order and monochromatic adjacency are
decidable. -/
instance instDecidableIsBadPair [LT V] [DecidableLT V] (G : ColoredDigraph V C)
    [∀ c, DecidableRel (G.ofColor c).Adj] (a b : V × C) :
    Decidable (IsBadPair G a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∧ ¬ (G.ofColor a.2).Adj a.1 b.1))

/-- Definitional unfolding of `ColoredDigraph.IsBestWord`. -/
lemma isBestWord_def [LT V] (G : ColoredDigraph V C) (w : FreeMonoid (V × C)) :
    IsBestWord G w = (IsNiceWord w ∧ w.toList.IsChain (fun a b ↦ ¬ IsBadPair G a b)) := rfl

/-- The empty word `1` is best for every colored digraph `G`. -/
@[simp]
theorem isBestWord_one [LT V] (G : ColoredDigraph V C) :
    IsBestWord G (1 : FreeMonoid (V × C)) := by simp [isBestWord_def]

/-- Every single-letter word is best for every colored digraph `G`. -/
@[simp]
theorem isBestWord_of [LT V] (G : ColoredDigraph V C) (p : V × C) :
    IsBestWord G (FreeMonoid.of p) := by simp [isBestWord_def]

/-- Computable decidability of `IsBestWord` when vertex order and monochromatic adjacency are
decidable. -/
instance instDecidablePredIsBestWord [LT V] [DecidableLT V] (G : ColoredDigraph V C)
    [∀ c, DecidableRel (G.ofColor c).Adj] :
    DecidablePred (IsBestWord G) := fun w ↦
  inferInstanceAs (Decidable (IsNiceWord w ∧ w.toList.IsChain (fun a b ↦ ¬ IsBadPair G a b)))

/-- Definitional unfolding of `ColoredDigraph.wordEvalHom`. -/
lemma wordEvalHom_def {R : Type*} [CommRing R] (x : V → C → R) :
    wordEvalHom x =
      MonoidAlgebra.liftNCRingHom (Int.castRingHom R)
        (FreeMonoid.lift fun p : V × C ↦ x p.1 p.2) (fun _ _ ↦ Commute.all _ _) := rfl

/-- Evaluation of `MonoidAlgebra.single w c` under `wordEvalHom x`. -/
theorem wordEvalHom_single {R : Type*} [CommRing R] (x : V → C → R)
    (w : FreeMonoid (V × C)) (c : ℤ) :
    wordEvalHom x (MonoidAlgebra.single w c) =
      (c : R) * (w.toList.map fun p ↦ x p.1 p.2).prod := by
  rw [wordEvalHom_def, MonoidAlgebra.liftNCRingHom_single, FreeMonoid.lift_apply]
  simp

/-- Evaluation of a basis word `MonoidAlgebra.single w 1` under `wordEvalHom x`. -/
@[simp]
theorem wordEvalHom_single_one {R : Type*} [CommRing R] (x : V → C → R)
    (w : FreeMonoid (V × C)) :
    wordEvalHom x (MonoidAlgebra.single w (1 : ℤ)) =
      (w.toList.map fun p ↦ x p.1 p.2).prod := by
  simp [wordEvalHom_single]

end WordAlgebra

section NiceAndBestFinsets

variable {V C : Type*}

/-- Convert a map `f : V → Option C` (choosing at most one color per vertex) into a nice word
over `V × C` by listing vertices in strictly increasing order and omitting `none` entries. -/
def wordOfOptionMap [Fintype V] [LinearOrder V] (f : V → Option C) : FreeMonoid (V × C) :=
  FreeMonoid.ofList (((Finset.univ : Finset V).sort (· ≤ ·)).filterMap fun v ↦ (f v).map (v, ·))

private lemma map_fst_filterMap_option (l : List V) (f : V → Option C) :
    (l.filterMap fun v ↦ (f v).map (v, ·)).map Prod.fst = l.filter fun v ↦ (f v).isSome := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : f a <;> simp [h, ih]

private lemma mem_filterMap_option_iff {l : List V} {f : V → Option C} {v : V} {c : C}
    (hv : v ∈ l) :
    (v, c) ∈ l.filterMap (fun u ↦ (f u).map (u, ·)) ↔ f v = some c := by
  simp only [List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨u, -, c', hfu, heq⟩
    obtain rfl : u = v := congrArg Prod.fst heq
    obtain rfl : c' = c := congrArg Prod.snd heq
    exact hfu
  · exact fun hfv ↦ ⟨v, hv, c, hfv, rfl⟩

/-- Every word produced by `wordOfOptionMap` is nice. -/
lemma isNiceWord_wordOfOptionMap [Fintype V] [LinearOrder V] (f : V → Option C) :
    IsNiceWord (wordOfOptionMap f) := by
  rw [isNiceWord_def]
  simp only [wordOfOptionMap, FreeMonoid.toList_ofList, map_fst_filterMap_option]
  have hsort : ((Finset.univ : Finset V).sort (· ≤ ·)).IsChain (· < ·) := by
    rw [List.isChain_iff_pairwise]
    exact (Finset.sortedLT_sort Finset.univ).pairwise
  exact hsort.sublist List.filter_sublist

/-- `wordOfOptionMap` is injective on maps `V → Option C`. -/
lemma wordOfOptionMap_injective [Fintype V] [LinearOrder V] :
    Function.Injective (wordOfOptionMap (V := V) (C := C)) := by
  intro f₁ f₂ h
  have hl := congrArg FreeMonoid.toList h
  have hv : ∀ v : V, v ∈ (Finset.univ : Finset V).sort (· ≤ ·) := fun _ ↦ by simp
  ext v c
  rw [← mem_filterMap_option_iff (f := f₁) (hv v),
    ← mem_filterMap_option_iff (f := f₂) (hv v)]
  change (v, c) ∈ (wordOfOptionMap f₁).toList ↔ (v, c) ∈ (wordOfOptionMap f₂).toList
  rw [hl]

/-- Membership of `(v, c)` in `(wordOfOptionMap f).toList` is equivalent to `f v = some c`. -/
lemma mem_toList_wordOfOptionMap_iff [Fintype V] [LinearOrder V] {f : V → Option C}
    {v : V} {c : C} :
    (v, c) ∈ (wordOfOptionMap f).toList ↔ f v = some c :=
  mem_filterMap_option_iff (by simp)

private lemma list_eq_of_pairwise_fst_of_mem_iff [LinearOrder V] :
    ∀ {l₁ l₂ : List (V × C)},
      (l₁.map Prod.fst).Pairwise (· < ·) → (l₂.map Prod.fst).Pairwise (· < ·) →
      (∀ p, p ∈ l₁ ↔ p ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_tail
      · rfl
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_tail
        · rfl
        · have hba := (List.pairwise_cons.mp hp₂).1 a.1 (List.mem_map_of_mem ha_tail)
          have hab' := (List.pairwise_cons.mp hp₁).1 b.1 (List.mem_map_of_mem hb_tail)
          exact absurd (hab'.trans hba) (lt_irrefl a.1)
    subst hab
    have hmem_tail : ∀ p, p ∈ t₁ ↔ p ∈ t₂ := fun p ↦ by
      have ha₁ : a ∉ t₁ := fun ha ↦
        lt_irrefl a.1 ((List.pairwise_cons.mp hp₁).1 a.1 (List.mem_map_of_mem ha))
      have ha₂ : a ∉ t₂ := fun ha ↦
        lt_irrefl a.1 ((List.pairwise_cons.mp hp₂).1 a.1 (List.mem_map_of_mem ha))
      constructor
      · intro hp
        exact (List.mem_cons.mp ((hmem p).mp (List.mem_cons_of_mem a hp))).resolve_left
          fun h ↦ ha₁ (h ▸ hp)
      · intro hp
        exact (List.mem_cons.mp ((hmem p).mpr (List.mem_cons_of_mem a hp))).resolve_left
          fun h ↦ ha₂ (h ▸ hp)
    congr 1
    exact list_eq_of_pairwise_fst_of_mem_iff
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2 hmem_tail

/-- Inverse map extracting the partial color assignment `V → Option C` from a word over `V × C`. -/
def optionMapOfWord [DecidableEq V] (w : FreeMonoid (V × C)) : V → Option C :=
  fun v ↦ (w.toList.find? fun p ↦ decide (p.1 = v)).map Prod.snd

/-- Left inverse property of `wordOfOptionMap` and `optionMapOfWord` on nice words. -/
lemma wordOfOptionMap_optionMapOfWord [Fintype V] [LinearOrder V]
    {w : FreeMonoid (V × C)} (hw : IsNiceWord w) :
    wordOfOptionMap (optionMapOfWord w) = w := by
  have hpw_w : (w.toList.map Prod.fst).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp (isNiceWord_iff.mp hw)
  have hpw_f : ((wordOfOptionMap (optionMapOfWord w)).toList.map Prod.fst).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp (isNiceWord_iff.mp (isNiceWord_wordOfOptionMap _))
  have hmem_f_iff :
      ∀ p : V × C, p ∈ (wordOfOptionMap (optionMapOfWord w)).toList ↔ p ∈ w.toList := by
    rintro ⟨v, c⟩
    have hv : v ∈ (Finset.univ : Finset V).sort (· ≤ ·) := by simp
    change (v, c) ∈ (((Finset.univ : Finset V).sort (· ≤ ·)).filterMap
      fun u ↦ (optionMapOfWord w u).map (u, ·)) ↔ (v, c) ∈ w.toList
    rw [mem_filterMap_option_iff hv]
    simp only [optionMapOfWord, Option.map_eq_some_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp_fst : p.1 = v := by
        simpa using List.find?_some (p := fun q : V × C ↦ decide (q.1 = v)) hp
      exact hp_fst ▸ List.mem_of_find?_eq_some hp
    · intro hvc
      have hex : ∃ p ∈ w.toList, (fun q : V × C ↦ decide (q.1 = v)) p = true :=
        ⟨(v, c), hvc, decide_eq_true rfl⟩
      obtain ⟨p, hp_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hp_fst : p.1 = v := by
        simpa using List.find?_some (p := fun q : V × C ↦ decide (q.1 = v)) hp_find
      have hidx : ∀ l : List (V × C), (l.map Prod.fst).Nodup →
          ∀ x y : V × C, x ∈ l → y ∈ l → x.1 = y.1 → x = y := by
        intro l hl x y hx hy hxy
        induction l with
        | nil => simp at hx
        | cons z t ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          rcases List.mem_cons.mp hx with rfl | hx' <;>
            rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact absurd (hxy ▸ List.mem_map_of_mem hy') hl.1
          · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') hl.1
          · exact ih hl.2 hx' hy'
      exact ⟨p, hp_find, by rw [hidx w.toList hpw_w.nodup p (v, c)
        (List.mem_of_find?_eq_some hp_find) hvc hp_fst]⟩
  exact FreeMonoid.ext (list_eq_of_pairwise_fst_of_mem_iff hpw_f hpw_w hmem_f_iff)

/-- Right inverse property of `optionMapOfWord` and `wordOfOptionMap`. -/
lemma optionMapOfWord_wordOfOptionMap [Fintype V] [LinearOrder V] (f : V → Option C) :
    optionMapOfWord (wordOfOptionMap f) = f :=
  wordOfOptionMap_injective (wordOfOptionMap_optionMapOfWord (isNiceWord_wordOfOptionMap f))

/-- The finite set of all nice words over `V × C`. -/
def niceWordsFinset (V C : Type*) [Fintype V] [LinearOrder V] [Fintype C] :
    Finset (FreeMonoid (V × C)) :=
  (Finset.univ : Finset (V → Option C)).map ⟨wordOfOptionMap, wordOfOptionMap_injective⟩

/-- Definitional characterization of `niceWordsFinset`. -/
lemma niceWordsFinset_def (V C : Type*) [Fintype V] [LinearOrder V] [Fintype C] :
    niceWordsFinset V C =
      (Finset.univ : Finset (V → Option C)).map ⟨wordOfOptionMap, wordOfOptionMap_injective⟩ :=
  rfl

/-- Membership characterization for `niceWordsFinset`. -/
@[simp, grind =]
theorem mem_niceWordsFinset {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    {w : FreeMonoid (V × C)} : w ∈ niceWordsFinset V C ↔ IsNiceWord w := by
  simp only [niceWordsFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ isNiceWord_wordOfOptionMap f,
    fun hw ↦ ⟨optionMapOfWord w, wordOfOptionMap_optionMapOfWord hw⟩⟩

/-- The finite set of all best words for `G`. -/
noncomputable def bestWordsFinset {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    (G : ColoredDigraph V C) : Finset (FreeMonoid (V × C)) := by
  classical
  exact (niceWordsFinset V C).filter (IsBestWord G)

/-- Membership characterization for `bestWordsFinset`. -/
@[simp, grind =]
theorem mem_bestWordsFinset {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    {G : ColoredDigraph V C} {w : FreeMonoid (V × C)} :
    w ∈ bestWordsFinset G ↔ IsBestWord G w := by
  classical
  simp only [bestWordsFinset, Finset.mem_filter, mem_niceWordsFinset, and_iff_right_iff_imp]
  exact fun h ↦ (isBestWord_iff.mp h).1

private def wordOfColoredPath {V C : Type*} {G : ColoredDigraph V C} (p : G.ColoredPath)
    (c : C) : FreeMonoid (V × C) :=
  FreeMonoid.ofList (p.2.2.arrows.map (fun a ↦ (a.1, a.2.2.1)) ++ [(p.2.1, c)])

private lemma map_fst_arrows_append_end {V C : Type*} {G : ColoredDigraph V C} {u v : V}
    (q : TauCeti.ArrowWalk G.AdjHom u v) :
    q.arrows.map (fun a ↦ a.1) ++ [v] = q.vertices := by
  induction q with
  | nil => simp
  | @cons w z q e ih =>
    change (TauCeti.ArrowWalk.cons q e).arrows.map (fun a ↦ a.1) ++ [z] =
      (TauCeti.ArrowWalk.cons q e).vertices
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton]
    dsimp only
    rw [ih, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

private lemma wordOfColoredPath_isBestWord {V C : Type*} [Preorder V] {G : ColoredDigraph V C}
    (hG : G.IsTopologicallyOrdered) (p : G.ColoredPath) (c : C) :
    IsBestWord G (wordOfColoredPath p c) := by
  rw [isBestWord_iff, isNiceWord_iff]
  refine ⟨?_, ?_⟩
  · have hmap : (wordOfColoredPath p c).toList.map Prod.fst = p.2.2.vertices := by
      simp only [wordOfColoredPath, FreeMonoid.toList_ofList, List.map_append, List.map_map,
        List.map_singleton]
      exact map_fst_arrows_append_end p.2.2
    rw [hmap]
    exact (p.2.2.isChain_vertices).imp fun _ _ huv ↦
      isTopologicallyOrdered_iff_toDigraph.mp hG ⟨huv.some.1, huv.some.2.down⟩
  · have hadj : ∀ {u v : V} (q : TauCeti.ArrowWalk G.AdjHom u v) (c₀ : C),
        (q.arrows.map (fun a ↦ (a.1, a.2.2.1)) ++ [(v, c₀)]).IsChain
          (fun a b ↦ (G.ofColor a.2).Adj a.1 b.1) := by
      intro u v q c₀
      induction q generalizing c₀ with
      | nil => simp
      | @cons w z q e ih =>
        change ((TauCeti.ArrowWalk.cons q e).arrows.map (fun a ↦ (a.1, a.2.2.1)) ++
          [(z, c₀)]).IsChain _
        rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, List.append_assoc]
        have hleft := ih e.1
        rw [← List.append_assoc]
        refine hleft.append (.singleton _) fun x hx y hy ↦ ?_
        rw [List.getLast?_concat, Option.mem_some_iff] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        rw [← hx, ← hy]
        exact e.2.down
    exact (hadj p.2.2 c).imp fun _ _ hab hbad ↦ (isBadPair_iff.mp hbad).2 hab

private lemma wordOfColoredPath_ne_one {V C : Type*} {G : ColoredDigraph V C}
    (p : G.ColoredPath) (c : C) : wordOfColoredPath p c ≠ 1 := by
  intro h
  have hlen := congrArg (fun w : FreeMonoid (V × C) ↦ w.toList.length) h
  simp [wordOfColoredPath] at hlen

private lemma arrowWalk_eq_of_map_arrows {V C : Type*} {G : ColoredDigraph V C} {v : V} :
    ∀ {u₁ u₂ : V} (q₁ : TauCeti.ArrowWalk G.AdjHom u₁ v)
      (q₂ : TauCeti.ArrowWalk G.AdjHom u₂ v),
      q₁.arrows.map (fun a ↦ (a.1, a.2.2.1)) = q₂.arrows.map (fun a ↦ (a.1, a.2.2.1)) →
      u₁ = u₂ ∧ HEq q₁ q₂
  | _, _, .nil _, .nil _, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .nil _, .cons _ _, h => by simp at h
  | _, _, .cons _ _, .nil _, h => by simp at h
  | _, _, @Quiver.Path.cons _ ⟨G.AdjHom⟩ _ w₁ _ q₁ e₁,
      @Quiver.Path.cons _ ⟨G.AdjHom⟩ _ w₂ _ q₂ e₂, h => by
    change (TauCeti.ArrowWalk.cons q₁ e₁).arrows.map (fun a ↦ (a.1, a.2.2.1)) =
      (TauCeti.ArrowWalk.cons q₂ e₂).arrows.map (fun a ↦ (a.1, a.2.2.1)) at h
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append,
      List.map_append, List.map_singleton, List.map_singleton] at h
    have hinj := List.append_inj' h (by simp)
    have hpair := List.singleton_inj.mp hinj.2
    obtain rfl : w₁ = w₂ := congrArg Prod.fst hpair
    have hc : e₁.1 = e₂.1 := congrArg Prod.snd hpair
    have he : e₁ = e₂ := by
      cases e₁; cases e₂; cases hc
      exact congrArg _ (Subsingleton.elim _ _)
    subst he
    obtain ⟨hu, hq⟩ := arrowWalk_eq_of_map_arrows q₁ q₂ hinj.1
    subst hu
    exact ⟨rfl, by rw [eq_of_heq hq]⟩

private lemma wordOfColoredPath_injective {V C : Type*} {G : ColoredDigraph V C} :
    Function.Injective (fun pc : G.ColoredPath × C ↦ wordOfColoredPath pc.1 pc.2) := by
  rintro ⟨⟨u₁, v₁, q₁⟩, c₁⟩ ⟨⟨u₂, v₂, q₂⟩, c₂⟩ h
  have hl := congrArg FreeMonoid.toList h
  simp only [wordOfColoredPath, FreeMonoid.toList_ofList] at hl
  have hinj := List.append_inj' hl (by simp)
  have hpair := List.singleton_inj.mp hinj.2
  obtain rfl : v₁ = v₂ := congrArg Prod.fst hpair
  obtain rfl : c₁ = c₂ := congrArg Prod.snd hpair
  obtain ⟨hu, hq⟩ := arrowWalk_eq_of_map_arrows q₁ q₂ hinj.1
  subst hu
  rw [eq_of_heq hq]

private lemma exists_wordOfColoredPath_eq_of_isBestWord {V C : Type*} [LT V]
    {G : ColoredDigraph V C} :
    ∀ l : List (V × C), l ≠ [] → (l.map Prod.fst).IsChain (· < ·) →
      l.IsChain (fun a b ↦ ¬ IsBadPair G a b) →
      ∃ (p : G.ColoredPath) (c : C), wordOfColoredPath p c = FreeMonoid.ofList l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton init last ih =>
    intro _ hnice hbad
    rcases List.eq_nil_or_concat' init with rfl | ⟨init', prev, rfl⟩
    · exact ⟨⟨last.1, last.1, TauCeti.ArrowWalk.nil last.1⟩, last.2, by simp [wordOfColoredPath]⟩
    · have hinit_nice : ((init' ++ [prev]).map Prod.fst).IsChain (· < ·) := by
        rw [List.map_append] at hnice; exact hnice.left_of_append
      obtain ⟨⟨u, v, q⟩, c₀, hprev⟩ :=
        ih (List.append_ne_nil_of_right_ne_nil _ (by simp)) hinit_nice hbad.left_of_append
      have hprev_list := congrArg FreeMonoid.toList hprev
      simp only [wordOfColoredPath, FreeMonoid.toList_ofList] at hprev_list
      have hinj := List.append_inj' hprev_list (by simp)
      have hv_eq : (v, c₀) = prev := List.singleton_inj.mp hinj.2
      have hpair_lt : prev.1 < last.1 := by
        rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
          List.append_assoc] at hnice
        exact (hnice.right_of_append).rel
      have hpair_not_bad : ¬ IsBadPair G prev last := by
        rw [List.append_assoc] at hbad; exact (hbad.right_of_append).rel
      have hadj : (G.ofColor prev.2).Adj prev.1 last.1 := by
        by_contra hnot; exact hpair_not_bad (isBadPair_iff.mpr ⟨hpair_lt, hnot⟩)
      obtain rfl : v = prev.1 := congrArg Prod.fst hv_eq
      obtain rfl : c₀ = prev.2 := congrArg Prod.snd hv_eq
      refine ⟨⟨u, last.1, q.cons ⟨prev.2, ⟨hadj⟩⟩⟩, last.2, ?_⟩
      apply FreeMonoid.ext
      simp only [wordOfColoredPath, FreeMonoid.toList_ofList, TauCeti.ArrowWalk.arrows_cons,
        List.map_append, List.map_singleton]
      rw [← hinj.1]

/-- The evaluation of the sum of all best words equals `1` plus the sum of `G.pathWeight x p`
over all colored paths `p` in `G`. -/
theorem eval_bestWords_eq_one_add_sum_pathWeight {V C R : Type*}
    [Fintype V] [LinearOrder V] [Fintype C] [CommRing R]
    {G : ColoredDigraph V C} (hG : G.IsTopologicallyOrdered) (x : V → C → R) :
    wordEvalHom x (∑ w ∈ bestWordsFinset G, MonoidAlgebra.single w (1 : ℤ)) =
      1 + ∑ p ∈ G.pathsFinset hG.isAcyclic, G.pathWeight x p := by
  classical
  have h1 : (1 : FreeMonoid (V × C)) ∈ bestWordsFinset G :=
    mem_bestWordsFinset.mpr (isBestWord_one G)
  rw [map_sum, ← Finset.add_sum_erase _ _ h1, wordEvalHom_single_one]
  simp only [FreeMonoid.toList_one, List.map_nil, List.prod_nil]
  congr 1
  have hbij :
      ∑ w ∈ (bestWordsFinset G).erase 1, wordEvalHom x (MonoidAlgebra.single w (1 : ℤ)) =
        ∑ q ∈ G.pathsFinset hG.isAcyclic ×ˢ (Finset.univ : Finset C),
          G.pathPrefixWeight x q.1.2.2 * x q.1.2.1 q.2 := by
    symm
    refine Finset.sum_bij (fun q _ ↦ wordOfColoredPath q.1 q.2) ?_ ?_ ?_ ?_
    · exact fun ⟨p, c⟩ _ ↦ Finset.mem_erase.mpr
        ⟨wordOfColoredPath_ne_one p c,
          mem_bestWordsFinset.mpr (wordOfColoredPath_isBestWord hG p c)⟩
    · exact fun _ _ _ _ h ↦ wordOfColoredPath_injective h
    · intro w hw
      rw [Finset.mem_erase, mem_bestWordsFinset, isBestWord_iff, isNiceWord_iff] at hw
      obtain ⟨p, c, hpc⟩ := exists_wordOfColoredPath_eq_of_isBestWord w.toList
        (fun hnil ↦ hw.1 (FreeMonoid.ext hnil)) hw.2.1 hw.2.2
      exact ⟨(p, c), Finset.mem_product.mpr ⟨G.mem_pathsFinset hG.isAcyclic p, Finset.mem_univ c⟩,
        by simpa using hpc⟩
    · intro ⟨p, c⟩ _
      rw [wordEvalHom_single_one]
      simp only [wordOfColoredPath, FreeMonoid.toList_ofList, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, List.map_map]
      rw [G.pathPrefixWeight_def]
      rfl
  rw [hbij, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ (G.pathWeight_eq_sum x p).symm

end NiceAndBestFinsets

section InclusionExclusion

variable {V C : Type*}

private lemma badPositions_eq_empty_iff [LT V] {G : ColoredDigraph V C}
    {w : FreeMonoid (V × C)} :
    badPositions G w = ∅ ↔ w.toList.IsChain (fun a b ↦ ¬ IsBadPair G a b) := by
  rw [Finset.eq_empty_iff_forall_notMem, List.isChain_iff_getElem]
  exact ⟨fun h i hi hbad ↦ h i (mem_badPositions.mpr ⟨hi, hbad⟩),
    fun h i hi ↦ let ⟨hlt, hbad⟩ := mem_badPositions.mp hi; h i hlt hbad⟩

private lemma length_toList_le_card [Fintype V] [LinearOrder V] {w : FreeMonoid (V × C)}
    (hw : IsNiceWord w) : w.toList.length ≤ Fintype.card V := by
  rw [← List.length_map Prod.fst]
  exact (List.isChain_iff_pairwise.mp (isNiceWord_iff.mp hw)).nodup.length_le_card

private lemma card_badPositions_lt_card [Fintype V] [LinearOrder V] (G : ColoredDigraph V C)
    {w : FreeMonoid (V × C)} (hw : IsNiceWord w) [Nonempty V] :
    (badPositions G w).card < Fintype.card V := by
  have hlen := length_toList_le_card hw
  have hsub : badPositions G w ⊆ Finset.range (Fintype.card V - 1) := fun i hi ↦ by
    obtain ⟨hlt, _⟩ := mem_badPositions.mp hi
    exact Finset.mem_range.mpr (by omega)
  have hcard : (badPositions G w).card ≤ Fintype.card V - 1 :=
    (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- The $m$-th inclusion–exclusion term $W_m$ in `ℤ[FreeMonoid (V × C)]`, summing `single w 1`
over all pairs `(w, I)` where `w` is a nice word and `I` is an `m`-element subset of
`badPositions G w`. -/
noncomputable def pieTerm [Fintype V] [LinearOrder V] [Fintype C] (G : ColoredDigraph V C)
    (m : ℕ) : MonoidAlgebra ℤ (FreeMonoid (V × C)) :=
  ∑ w ∈ niceWordsFinset V C,
    ∑ _I ∈ (badPositions G w).powersetCard m, MonoidAlgebra.single w (1 : ℤ)

/-- Defining equation for `pieTerm`. -/
theorem pieTerm_def [Fintype V] [LinearOrder V] [Fintype C] (G : ColoredDigraph V C)
    (m : ℕ) :
    pieTerm G m =
      ∑ w ∈ niceWordsFinset V C,
        ∑ _I ∈ (badPositions G w).powersetCard m, MonoidAlgebra.single w (1 : ℤ) := rfl

private lemma pieTerm_eq_sum_choose [Fintype V] [LinearOrder V] [Fintype C]
    (G : ColoredDigraph V C) (m : ℕ) :
    pieTerm G m =
      ∑ w ∈ niceWordsFinset V C,
        ((badPositions G w).card.choose m : ℤ) • MonoidAlgebra.single w (1 : ℤ) :=
  Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, Finset.card_powersetCard]

/-- Inclusion–Exclusion Principle over `Finset.range (Fintype.card V + 1)` (valid even when `V`
is empty). -/
theorem sum_bestWords_eq_alternating_pieTerm_succ [Fintype V] [LinearOrder V] [Fintype C]
    (G : ColoredDigraph V C) :
    ∑ w ∈ bestWordsFinset G, MonoidAlgebra.single w (1 : ℤ) =
      ∑ m ∈ Finset.range (Fintype.card V + 1), (-1 : ℤ) ^ m • pieTerm G m := by
  classical
  have hle : ∀ w ∈ niceWordsFinset V C, (badPositions G w).card ≤ Fintype.card V := by
    intro w hw
    have hlen := length_toList_le_card (mem_niceWordsFinset.mp hw)
    have hsub : badPositions G w ⊆ Finset.range (Fintype.card V) := fun i hi ↦
      Finset.mem_range.mpr (by obtain ⟨hlt, _⟩ := mem_badPositions.mp hi; omega)
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  simp_rw [pieTerm_eq_sum_choose, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ w ∈ niceWordsFinset V C,
      (∑ m ∈ Finset.range (Fintype.card V + 1),
        (-1 : ℤ) ^ m • ((badPositions G w).card.choose m : ℤ) •
          MonoidAlgebra.single w (1 : ℤ)) =
        if badPositions G w = ∅ then MonoidAlgebra.single w (1 : ℤ) else 0 := by
    intro w hw
    have hcard_le := hle w hw
    have hpull : ∀ m : ℕ, (-1 : ℤ) ^ m • ((badPositions G w).card.choose m : ℤ) •
        MonoidAlgebra.single w (1 : ℤ) =
        ((-1 : ℤ) ^ m * ((badPositions G w).card.choose m : ℤ)) • MonoidAlgebra.single w (1 : ℤ) :=
      fun m ↦ by rw [smul_smul]
    simp_rw [hpull, ← Finset.sum_smul]
    have hsplit :
        ∑ m ∈ Finset.range (Fintype.card V + 1),
          (-1 : ℤ) ^ m * ((badPositions G w).card.choose m : ℤ) =
        ∑ m ∈ Finset.range ((badPositions G w).card + 1),
          (-1 : ℤ) ^ m * ((badPositions G w).card.choose m : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm
      simp [Nat.choose_eq_zero_of_lt hm]
    rw [hsplit, Int.alternating_sum_range_choose]
    simp only [Finset.card_eq_zero]
    split_ifs <;> simp
  calc
    ∑ w ∈ bestWordsFinset G, MonoidAlgebra.single w (1 : ℤ)
      = ∑ w ∈ (niceWordsFinset V C).filter (fun w ↦ badPositions G w = ∅),
          MonoidAlgebra.single w (1 : ℤ) := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w
        simp only [mem_bestWordsFinset, Finset.mem_filter, mem_niceWordsFinset,
          isBestWord_iff, badPositions_eq_empty_iff]
    _ = ∑ w ∈ niceWordsFinset V C,
          if badPositions G w = ∅ then MonoidAlgebra.single w (1 : ℤ) else 0 :=
        Finset.sum_filter _ _
    _ = _ := Finset.sum_congr rfl fun w hw ↦ (hinner w hw).symm

/-- Inclusion–Exclusion Principle $S = W_0 - W_1 + W_2 - \cdots$ in `ℤ[FreeMonoid (V × C)]` on any
nonempty finite linearly ordered vertex type (`[Nonempty V]` ensures `0 < Fintype.card V` so
`W_0` lies in the range). -/
theorem sum_bestWords_eq_alternating_pieTerm [Fintype V] [Nonempty V] [LinearOrder V] [Fintype C]
    (G : ColoredDigraph V C) :
    ∑ w ∈ bestWordsFinset G, MonoidAlgebra.single w (1 : ℤ) =
      ∑ m ∈ Finset.range (Fintype.card V), (-1 : ℤ) ^ m • pieTerm G m := by
  rw [sum_bestWords_eq_alternating_pieTerm_succ, Finset.sum_range_succ]
  have hzero : pieTerm G (Fintype.card V) = 0 := by
    rw [pieTerm_eq_sum_choose]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (card_badPositions_lt_card G (mem_niceWordsFinset.mp hw))]
  simp [hzero]

/-- Multiplicative weight of an `Option C` choice at vertex `v` (`1` for `none`, `x v c` for
`some c`). -/
def optWeight {R : Type*} [One R] (x : V → C → R) (v : V) : Option C → R
  | none => 1
  | some c => x v c

/-- Weight of `none` under `optWeight` is `1`. -/
@[simp]
theorem optWeight_none {R : Type*} [One R] (x : V → C → R) (v : V) :
    optWeight x v none = 1 := rfl

/-- Weight of `some c` under `optWeight` is `x v c`. -/
@[simp]
theorem optWeight_some {R : Type*} [One R] (x : V → C → R) (v : V) (c : C) :
    optWeight x v (some c) = x v c := rfl

private lemma prod_map_filterMap_option {R : Type*} [CommMonoid R] (x : V → C → R)
    (l : List V) (f : V → Option C) :
    ((l.filterMap fun v ↦ (f v).map (v, ·)).map fun p ↦ x p.1 p.2).prod =
      (l.map fun v ↦ optWeight x v (f v)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : f a <;> simp [h, ih]

/-- The product of letter weights of `wordOfOptionMap f` equals `∏ v : V, optWeight x v (f v)`. -/
lemma prod_wordOfOptionMap {R : Type*} [Fintype V] [LinearOrder V] [CommMonoid R]
    (x : V → C → R) (f : V → Option C) :
    ((wordOfOptionMap f).toList.map fun p ↦ x p.1 p.2).prod =
      ∏ v : V, optWeight x v (f v) := by
  simp only [wordOfOptionMap, FreeMonoid.toList_ofList, prod_map_filterMap_option]
  change (((Finset.univ : Finset V).sort (· ≤ ·) : Multiset V).map
    (fun v ↦ optWeight x v (f v))).prod = _
  rw [Finset.sort_eq]
  rfl

/-- Evaluating $W_0$ (`pieTerm G 0`) gives the product $\prod_g (1 + \sum_a x_g^{(a)})$. -/
theorem wordEvalHom_pieTerm_zero {R : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    [CommRing R] (G : ColoredDigraph V C) (x : V → C → R) :
    wordEvalHom x (pieTerm G 0) = ∏ g : V, (1 + ∑ a : C, x g a) := by
  have hp0 : pieTerm G 0 = ∑ w ∈ niceWordsFinset V C, MonoidAlgebra.single w (1 : ℤ) := by
    simp [pieTerm]
  rw [hp0, map_sum, niceWordsFinset_def, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, wordEvalHom_single_one, prod_wordOfOptionMap]
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  simp [Fintype.sum_option]

end InclusionExclusion

end

end ColoredDigraph

end Papers.arxiv_2204_03367
