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
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.WordAlgebra
public import Papers.arxiv_2204_03367.WordW1Bridge

import Mathlib.Tactic

/-!
# Ordered Noncommutative Products and $W_1(r, s)$ Cycle Non-Complexity

This module extracts the noncommutative ordered-product identities for $W_0$ (`pieTerm G 0`) and
single bad-pair fibers `w1SingleBadPair r s i j`, together with the non-complexity proof for the
$W_1(r, s)$ matching permutations `cycleSubdigraphPerm r s T'`, from Section 3 of Sudip Bera,
*A matrix for counting paths in acyclic colored digraphs* (`arXiv:2204.03367`,
`GEN_OF_STANLEY_THM_5__R1_7_4_22_.tex`), verified under standard Lean axioms:

1. **Ordered noncommutative products**: Evaluates $W_0$ (`pieTerm G 0`) and single bad-pair fibers
   `w1SingleBadPair r s i j` as ordered products in `MonoidAlgebra ℤ (FreeMonoid (V × C))`
   (`pieTerm_zero_eq_list_prod`, `w1SingleBadPair_eq_list_prod`).
2. **Non-complexity of $W_1(r, s)$ cycles and $r = 1, s = 2$ example**: Proves
   `not_isComplex_cycleSubdigraphPerm` and `example_r1_s2_subdigraph`.
-/

namespace Papers.arxiv_2204_03367

namespace ColoredDigraph

@[expose] public section

open Finset

/-! ### 1. Noncommutative ordered products in `MonoidAlgebra ℤ (FreeMonoid (V × C))` -/

section OrderedProducts

variable {V C : Type*}

private noncomputable def optSuppFinset [Fintype V] [Fintype C] (l : List V) :
    Finset (V → Option C) := by
  classical
  exact Finset.univ.filter fun f : V → Option C ↦ ∀ v ∉ l, f v = none

private lemma mem_optSuppFinset [Fintype V] [Fintype C] {l : List V} {f : V → Option C} :
    f ∈ optSuppFinset (C := C) l ↔ ∀ v ∉ l, f v = none := by
  classical
  simp [optSuppFinset]

private def wordOfListOpt (l : List V) (f : V → Option C) : FreeMonoid (V × C) :=
  FreeMonoid.ofList (l.filterMap fun v ↦ (f v).map (v, ·))

private lemma wordOfListOpt_congr {l : List V} {f₁ f₂ : V → Option C}
    (h : ∀ v ∈ l, f₁ v = f₂ v) : wordOfListOpt l f₁ = wordOfListOpt l f₂ := by
  apply FreeMonoid.ext
  simp only [wordOfListOpt, FreeMonoid.toList_ofList]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons]
    rw [h a List.mem_cons_self, ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)]

private lemma wordOfListOpt_append (l₁ l₂ : List V) (f : V → Option C) :
    wordOfListOpt (l₁ ++ l₂) f = wordOfListOpt l₁ f * wordOfListOpt l₂ f := by
  apply FreeMonoid.ext; simp [wordOfListOpt, FreeMonoid.toList_mul]

private lemma wordOfListOpt_cons_none {g : V} {t : List V} {f : V → Option C} (hf : f g = none) :
    wordOfListOpt (g :: t) f = wordOfListOpt t f := by
  apply FreeMonoid.ext; simp [wordOfListOpt, hf]

private lemma wordOfListOpt_cons_some {g : V} {t : List V} {f : V → Option C} {a : C}
    (hf : f g = some a) :
    wordOfListOpt (g :: t) f = FreeMonoid.of (g, a) * wordOfListOpt t f := by
  apply FreeMonoid.ext; simp [wordOfListOpt, FreeMonoid.toList_mul, hf]

private lemma list_prod_one_add_sum_single [Fintype V] [Fintype C] :
    ∀ {l : List V}, l.Nodup →
      (l.map fun g ↦ (1 : MonoidAlgebra ℤ (FreeMonoid (V × C))) +
          ∑ a : C, MonoidAlgebra.single (FreeMonoid.of (g, a)) (1 : ℤ)).prod =
        ∑ f ∈ optSuppFinset (C := C) l,
          MonoidAlgebra.single (wordOfListOpt l f) (1 : ℤ)
  | [], _ => by
    have hfilt : optSuppFinset (V := V) (C := C) [] = {fun _ ↦ none} := by
      ext f; simp [mem_optSuppFinset, funext_iff]
    rw [List.map_nil, List.prod_nil, hfilt, Finset.sum_singleton]
    have h1 : wordOfListOpt ([] : List V) (fun _ ↦ (none : Option C)) = 1 := by
      apply FreeMonoid.ext; simp [wordOfListOpt]
    rw [h1, MonoidAlgebra.one_def]
  | g :: t, hl => by
    classical
    rw [List.nodup_cons] at hl
    have ih := list_prod_one_add_sum_single hl.2
    rw [List.map_cons, List.prod_cons, ih, add_mul, one_mul]
    have hmul :
        (∑ a : C, MonoidAlgebra.single (FreeMonoid.of (g, a)) (1 : ℤ)) *
          (∑ f ∈ optSuppFinset (C := C) t, MonoidAlgebra.single (wordOfListOpt t f) (1 : ℤ)) =
        ∑ a : C, ∑ f ∈ optSuppFinset (C := C) t,
          MonoidAlgebra.single (wordOfListOpt (g :: t) (setOpt g a f)) (1 : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      rw [wordOfListOpt_congr fun v hv ↦
          (setOpt_of_ne (fun h : v = g ↦ hl.1 (h ▸ hv)) a f).symm,
        wordOfListOpt_cons_some (setOpt_self g a f)]
    have hnone :
        (∑ f ∈ optSuppFinset (C := C) t, MonoidAlgebra.single (wordOfListOpt t f) (1 : ℤ)) =
        ∑ f ∈ optSuppFinset (C := C) t,
          MonoidAlgebra.single (wordOfListOpt (g :: t) f) (1 : ℤ) :=
      Finset.sum_congr rfl fun f hf ↦ by
        rw [wordOfListOpt_cons_none ((mem_optSuppFinset.mp hf) g hl.1)]
    rw [hmul, hnone]
    have hopt :
        (∑ f ∈ optSuppFinset (C := C) t, MonoidAlgebra.single (wordOfListOpt (g :: t) f) (1 : ℤ)) +
        ∑ a : C, ∑ f ∈ optSuppFinset (C := C) t,
          MonoidAlgebra.single (wordOfListOpt (g :: t) (setOpt g a f)) (1 : ℤ) =
        ∑ p ∈ (Finset.univ : Finset (Option C)) ×ˢ optSuppFinset (C := C) t,
          MonoidAlgebra.single
            (wordOfListOpt (g :: t) (fun v ↦ if v = g then p.1 else p.2 v)) (1 : ℤ) := by
      rw [Finset.sum_product, Fintype.sum_option]
      congr 1
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      congr 1
      refine wordOfListOpt_congr fun v _ ↦ ?_
      rcases eq_or_ne v g with rfl | hne
      · simp [(mem_optSuppFinset.mp hf) v hl.1]
      · simp [hne]
    rw [hopt]
    refine Finset.sum_bij'
      (fun p _ v ↦ if v = g then p.1 else p.2 v)
      (fun f' _ ↦ (f' g, fun v ↦ if v = g then none else f' v)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨o, f⟩ hp
      rw [Finset.mem_product, mem_optSuppFinset] at hp; rw [mem_optSuppFinset]
      dsimp only at hp
      intro v hv; simp only [List.mem_cons, not_or] at hv
      simp only [hv.1, ↓reduceIte]; exact hp.2 v hv.2
    · intro f' hf'
      rw [mem_optSuppFinset] at hf'; rw [Finset.mem_product, mem_optSuppFinset]
      refine ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
      by_cases hvg : v = g
      · simp [hvg]
      · simp only [hvg, ↓reduceIte]; exact hf' v (by simp [hvg, hv])
    · rintro ⟨o, f⟩ hp
      rw [Finset.mem_product, mem_optSuppFinset] at hp
      dsimp only at hp
      have hfg : f g = none := hp.2 g hl.1
      ext1
      · simp
      · ext v; by_cases hvg : v = g <;> simp [hvg, hfg]
    · intro f' _; ext v; by_cases hvg : v = g <;> simp [hvg]
    · intro _ _; rfl

/-- Ordered noncommutative product formula for $W_0$ (`pieTerm G 0`) in
`MonoidAlgebra ℤ (FreeMonoid (V × C))` (TeX `\eqref{single term w0}`). -/
theorem pieTerm_zero_eq_list_prod [Fintype V] [LinearOrder V] [Fintype C]
    (G : ColoredDigraph V C) :
    pieTerm G 0 =
      (((Finset.univ : Finset V).sort (· ≤ ·)).map fun g ↦
        (1 : MonoidAlgebra ℤ (FreeMonoid (V × C))) +
          ∑ a : C, MonoidAlgebra.single (FreeMonoid.of (g, a)) (1 : ℤ)).prod := by
  have hp0 : pieTerm G 0 = ∑ w ∈ niceWordsFinset V C, MonoidAlgebra.single w (1 : ℤ) := by
    rw [pieTerm_def]; simp
  rw [hp0, niceWordsFinset_def, Finset.sum_map,
    list_prod_one_add_sum_single (Finset.sort_nodup Finset.univ (· ≤ ·))]
  have hall : optSuppFinset (V := V) (C := C) ((Finset.univ : Finset V).sort (· ≤ ·)) =
      Finset.univ := by ext f; simp [mem_optSuppFinset]
  rw [hall]; rfl

/-- The sum in `MonoidAlgebra ℤ (FreeMonoid (V × C))` of all nice words in which `(r, i)` and
`(s, j)` occur consecutively (the single bad-pair fiber $w_{rs}^{(i,j)}$). -/
noncomputable def w1SingleBadPair {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    (r s : V) (i j : C) : MonoidAlgebra ℤ (FreeMonoid (V × C)) := by
  classical
  exact ∑ w ∈ (niceWordsFinset V C).filter (fun w ↦
      ∃ (idx : ℕ) (_ : idx + 1 < w.toList.length),
        w.toList[idx] = (r, i) ∧ w.toList[idx + 1] = (s, j)),
    MonoidAlgebra.single w (1 : ℤ)

/-- Defining equation for `w1SingleBadPair`. -/
lemma w1SingleBadPair_def {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C]
    (r s : V) (i j : C) :
    w1SingleBadPair r s i j =
      @Finset.sum (FreeMonoid (V × C)) (MonoidAlgebra ℤ (FreeMonoid (V × C))) _
        (@Finset.filter (FreeMonoid (V × C)) (fun w ↦
            ∃ (idx : ℕ) (_ : idx + 1 < w.toList.length),
              w.toList[idx] = (r, i) ∧ w.toList[idx + 1] = (s, j))
          (Classical.decPred _) (niceWordsFinset V C))
        (fun w ↦ MonoidAlgebra.single w (1 : ℤ)) := rfl

private lemma list_eq_of_pairwise_lt_of_mem_iff [LinearOrder V] :
    ∀ {l₁ l₂ : List V}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ v, v ∈ l₁ ↔ v ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha
      · rfl
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb
        · rfl
        · exact absurd (((List.pairwise_cons.mp hp₁).1 b hb).trans
            ((List.pairwise_cons.mp hp₂).1 a ha)) (lt_irrefl a)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt_of_mem_iff
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2 fun v ↦ ?_
    have ha₁ : a ∉ t₁ := fun ha ↦ lt_irrefl a ((List.pairwise_cons.mp hp₁).1 a ha)
    have ha₂ : a ∉ t₂ := fun ha ↦ lt_irrefl a ((List.pairwise_cons.mp hp₂).1 a ha)
    exact ⟨fun hv ↦ (List.mem_cons.mp ((hmem v).mp (List.mem_cons_of_mem a hv))).resolve_left
        fun h ↦ ha₁ (h ▸ hv),
      fun hv ↦ (List.mem_cons.mp ((hmem v).mpr (List.mem_cons_of_mem a hv))).resolve_left
        fun h ↦ ha₂ (h ▸ hv)⟩

private lemma sort_univ_split_lt [Fintype V] [LinearOrder V] {r s : V} (hrs : r < s) :
    (Finset.univ : Finset V).sort (· ≤ ·) =
      (Finset.univ.filter (fun g : V ↦ g < r)).sort (· ≤ ·) ++
        r :: (Finset.univ.filter (fun g : V ↦ r < g ∧ g < s)).sort (· ≤ ·) ++
        s :: (Finset.univ.filter (fun g : V ↦ s < g)).sort (· ≤ ·) := by
  let l1 := (Finset.univ.filter (fun g : V ↦ g < r)).sort (· ≤ ·)
  let l2 := (Finset.univ.filter (fun g : V ↦ r < g ∧ g < s)).sort (· ≤ ·)
  let l3 := (Finset.univ.filter (fun g : V ↦ s < g)).sort (· ≤ ·)
  have hp2s : (l2 ++ s :: l3).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨(Finset.sortedLT_sort _).pairwise,
      List.pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [l3, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hy, (Finset.sortedLT_sort _).pairwise⟩, fun x hx y hy ↦ ?_⟩
    simp only [l2, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [List.mem_cons, l3, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    rcases hy with rfl | hy
    exacts [hx.2, hx.2.trans hy]
  have hpR : (l1 ++ r :: l2 ++ s :: l3).Pairwise (· < ·) := by
    rw [List.append_assoc, List.cons_append]
    refine List.pairwise_append.mpr ⟨(Finset.sortedLT_sort _).pairwise,
      List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hp2s⟩, fun x hx y hy ↦ ?_⟩
    · simp only [List.mem_append, List.mem_cons, l2, l3, Finset.mem_sort, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy
      rcases hy with hy | rfl | hy; exacts [hy.1, hrs, hrs.trans hy]
    · simp only [l1, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [List.mem_cons, List.mem_append, l2, l3, Finset.mem_sort, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy
      rcases hy with rfl | hy | rfl | hy
      exacts [hx, hx.trans hy.1, hx.trans hrs, hx.trans (hrs.trans hy)]
  refine list_eq_of_pairwise_lt_of_mem_iff (Finset.sortedLT_sort Finset.univ).pairwise hpR
    fun v ↦ ?_
  simp only [Finset.mem_sort, Finset.mem_univ, true_iff, List.mem_append, List.mem_cons,
    Finset.mem_filter, true_and]
  rcases lt_trichotomy v r with hvr | rfl | hrv
  · exact Or.inl (Or.inl hvr)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · rcases lt_trichotomy v s with hvs | rfl | hsv
    exacts [Or.inl (Or.inr (Or.inr ⟨hrv, hvs⟩)), Or.inr (Or.inl rfl), Or.inr (Or.inr hsv)]

/-- Ordered noncommutative product formula for `w1SingleBadPair` in
`MonoidAlgebra ℤ (FreeMonoid (V × C))` (TeX `\eqref{ONE arbritrary MEMBER OF W_1...}`). -/
theorem w1SingleBadPair_eq_list_prod [Fintype V] [LinearOrder V] [Fintype C]
    (r s : V) (i j : C) (hrs : r < s) :
    w1SingleBadPair r s i j =
      (((Finset.univ.filter (fun g : V ↦ g < r)).sort (· ≤ ·)).map fun g ↦
        (1 : MonoidAlgebra ℤ (FreeMonoid (V × C))) +
          ∑ a : C, MonoidAlgebra.single (FreeMonoid.of (g, a)) (1 : ℤ)).prod *
      MonoidAlgebra.single (FreeMonoid.of (r, i)) (1 : ℤ) *
      MonoidAlgebra.single (FreeMonoid.of (s, j)) (1 : ℤ) *
      (((Finset.univ.filter (fun g : V ↦ s < g)).sort (· ≤ ·)).map fun g ↦
        (1 : MonoidAlgebra ℤ (FreeMonoid (V × C))) +
          ∑ a : C, MonoidAlgebra.single (FreeMonoid.of (g, a)) (1 : ℤ)).prod := by
  classical
  let l1 := (Finset.univ.filter (fun g : V ↦ g < r)).sort (· ≤ ·)
  let l2 := (Finset.univ.filter (fun g : V ↦ r < g ∧ g < s)).sort (· ≤ ·)
  let l3 := (Finset.univ.filter (fun g : V ↦ s < g)).sort (· ≤ ·)
  rw [list_prod_one_add_sum_single (Finset.sort_nodup _ (· ≤ ·)),
    list_prod_one_add_sum_single (Finset.sort_nodup _ (· ≤ ·))]
  have hprod :
      (∑ f₁ ∈ optSuppFinset (C := C) l1, MonoidAlgebra.single (wordOfListOpt l1 f₁) (1 : ℤ)) *
        MonoidAlgebra.single (FreeMonoid.of (r, i)) (1 : ℤ) *
        MonoidAlgebra.single (FreeMonoid.of (s, j)) (1 : ℤ) *
        (∑ f₂ ∈ optSuppFinset (C := C) l3, MonoidAlgebra.single (wordOfListOpt l3 f₂) (1 : ℤ)) =
      ∑ p ∈ optSuppFinset (C := C) l1 ×ˢ optSuppFinset (C := C) l3,
        MonoidAlgebra.single
          (wordOfListOpt l1 p.1 * FreeMonoid.of (r, i) * FreeMonoid.of (s, j) *
            wordOfListOpt l3 p.2) (1 : ℤ) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [MonoidAlgebra.single_mul_single, one_mul]
  rw [hprod, w1SingleBadPair_def]
  let merge : (V → Option C) × (V → Option C) → V → Option C := fun p v ↦
    if v < r then p.1 v else if v = r then some i else if v = s then some j
      else if s < v then p.2 v else none
  have hmerge_word : ∀ p : (V → Option C) × (V → Option C),
      wordOfOptionMap (merge p) =
        wordOfListOpt l1 p.1 * FreeMonoid.of (r, i) * FreeMonoid.of (s, j) *
          wordOfListOpt l3 p.2 := by
    intro p
    change wordOfListOpt ((Finset.univ : Finset V).sort (· ≤ ·)) (merge p) = _
    rw [sort_univ_split_lt hrs, wordOfListOpt_append, wordOfListOpt_append]
    have hw1 : wordOfListOpt l1 (merge p) = wordOfListOpt l1 p.1 :=
      wordOfListOpt_congr fun v hv ↦ by
        simp only [l1, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [merge, hv]
    have hw2 : wordOfListOpt l2 (merge p) = 1 := by
      apply FreeMonoid.ext
      simp only [wordOfListOpt, FreeMonoid.toList_ofList, FreeMonoid.toList_one,
        List.filterMap_eq_nil_iff]
      intro v hv
      simp only [l2, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [merge, hv.1.not_gt, hv.1.ne', hv.2.ne, hv.2.not_gt]
    have hw3 : wordOfListOpt l3 (merge p) = wordOfListOpt l3 p.2 :=
      wordOfListOpt_congr fun v hv ↦ by
        simp only [l3, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [merge, (hrs.trans hv).not_gt, (hrs.trans hv).ne', hv.ne', hv]
    rw [hw1, wordOfListOpt_cons_some (a := i) (by simp [merge]), hw2, mul_one,
      wordOfListOpt_cons_some (a := j) (by simp [merge, hrs.not_gt, hrs.ne']), hw3]
    simp only [mul_assoc]
  have hback : ∀ w ∈ (niceWordsFinset V C).filter (fun w ↦
      ∃ (idx : ℕ) (_ : idx + 1 < w.toList.length),
        w.toList[idx] = (r, i) ∧ w.toList[idx + 1] = (s, j)),
      wordOfOptionMap (merge (fun v ↦ if v < r then optionMapOfWord w v else none,
        fun v ↦ if s < v then optionMapOfWord w v else none)) = w := by
    intro w hw
    rw [Finset.mem_filter, mem_niceWordsFinset] at hw
    obtain ⟨idx, hi, h1, h2⟩ := hw.2
    have hwo := wordOfOptionMap_optionMapOfWord hw.1
    have hcons := (consecutive_toList_wordOfOptionMap_iff (optionMapOfWord w) (r, i) (s, j)).mp
      ⟨idx, by simpa [hwo] using hi, by simp [hwo, h1], by simp [hwo, h2]⟩
    have hopt : merge (fun v ↦ if v < r then optionMapOfWord w v else none,
        fun v ↦ if s < v then optionMapOfWord w v else none) = optionMapOfWord w := by
      ext v
      rcases lt_trichotomy v r with hvr | rfl | hrv
      · simp [merge, hvr]
      · simp [merge, hcons.2.1]
      · rcases lt_trichotomy v s with hvs | rfl | hsv
        · simp [merge, hrv.not_gt, hrv.ne', hvs.ne, hvs.not_gt, hcons.2.2.2 v hrv hvs]
        · simp [merge, hrs.not_gt, hrs.ne', hcons.2.2.1]
        · simp [merge, (hrs.trans hsv).not_gt, (hrs.trans hsv).ne', hsv.ne', hsv]
    rw [hopt, hwo]
  refine Finset.sum_bij'
    (fun w _ ↦ (fun v ↦ if v < r then optionMapOfWord w v else none,
      fun v ↦ if s < v then optionMapOfWord w v else none))
    (fun p _ ↦ wordOfOptionMap (merge p)) ?_ ?_ hback ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw; rw [Finset.mem_product, mem_optSuppFinset, mem_optSuppFinset]
    exact ⟨fun v hv ↦ by
        simp only [l1, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [hv],
      fun v hv ↦ by
        simp only [l3, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp [hv]⟩
  · intro p _
    rw [Finset.mem_filter, mem_niceWordsFinset]
    refine ⟨isNiceWord_wordOfOptionMap _, ?_⟩
    exact ⟨chooseConsecutivePos (merge p) (r, i) (s, j),
      chooseConsecutivePos_spec (f := merge p) (a := (r, i)) (b := (s, j)) hrs
        (by simp [merge]) (by simp [merge, hrs.not_gt, hrs.ne'])
        (fun g hrg hgs ↦ by simp [merge, hrg.not_gt, hrg.ne', hgs.ne, hgs.not_gt])⟩
  · rintro ⟨f₁, f₂⟩ hp
    rw [Finset.mem_product, mem_optSuppFinset, mem_optSuppFinset] at hp
    ext1 <;> ext v <;> rw [optionMapOfWord_wordOfOptionMap]
    · by_cases hvr : v < r
      · simp [merge, hvr]
      · have hnot : v ∉ l1 := by
          simp only [l1, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]; exact hvr
        simp [hvr, (hp.1 v hnot).symm]
    · by_cases hsv : s < v
      · simp [merge, hsv, (hrs.trans hsv).not_gt, (hrs.trans hsv).ne', hsv.ne']
      · have hnot : v ∉ l3 := by
          simp only [l3, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]; exact hsv
        simp [hsv, (hp.2 v hnot).symm]
  · intro w hw; rw [← hmerge_word, hback w hw]

end OrderedProducts

/-! ### 2. Non-complexity of `cycleSubdigraphPerm r s T'` and $r = 1, s = 2$ example -/

section W1CycleNonComplexity

variable {V C : Type*}

/-- Every linear subdigraph `cycleSubdigraphPerm r s T'` constructed in the $W_1(r, s)$ matching
is non-complex. -/
theorem not_isComplex_cycleSubdigraphPerm [Fintype V] [LinearOrder V]
    {r s : V} (hrs : r < s) {T' : Finset V} (hT' : ∀ t ∈ T', r < t ∧ t < s) :
    ¬ LinearSubdigraph.IsComplex (cycleSubdigraphPerm r s T') := by
  let σ := cycleSubdigraphPerm r s T'
  let l := r :: s :: (T'.sort (· ≤ ·)).reverse
  have hl_nd : l.Nodup := by
    have hrev_nd := List.nodup_reverse.mpr (T'.sort_nodup (· ≤ ·))
    have hs_notMem : s ∉ (T'.sort (· ≤ ·)).reverse := by
      rw [List.mem_reverse, Finset.mem_sort]; exact fun hs ↦ (hT' s hs).2.ne rfl
    have hr_notMem : r ∉ s :: (T'.sort (· ≤ ·)).reverse := by
      rw [List.mem_cons, List.mem_reverse, Finset.mem_sort]
      rintro (rfl | hr)
      · exact hrs.ne rfl
      · exact (hT' r hr).1.ne rfl
    exact List.nodup_cons.mpr ⟨hr_notMem, List.nodup_cons.mpr ⟨hs_notMem, hrev_nd⟩⟩
  have hmem_of_ne : ∀ v : V, σ v ≠ v → v ∈ l := fun v hv ↦ by
    by_contra hnot; exact hv (List.formPerm_apply_of_notMem hnot)
  have hsame_of_mem : ∀ v ∈ l, σ.SameCycle r v := fun v hv ↦ by
    obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
    refine ⟨k, ?_⟩
    change (l.formPerm ^ (k : ℤ)) r = v
    rw [zpow_natCast]
    have hpow := List.formPerm_pow_apply_head r (s :: (T'.sort (· ≤ ·)).reverse) hl_nd k
    change (l.formPerm ^ k) r = l[k % l.length]'(Nat.mod_lt _ (by simp [l])) at hpow
    have hmod : l[k % l.length]'(Nat.mod_lt _ (by simp [l])) = l[k]'hk := by
      congr 1; exact Nat.mod_eq_of_lt hk
    rwa [hmod, hvk] at hpow
  have hr_min : LinearSubdigraph.cycleMin σ r = r := by
    refine (LinearSubdigraph.cycleMin_eq_iff).mpr ⟨.rfl, fun u hu ↦ ?_⟩
    by_cases hur : u = r
    · exact hur.symm.le
    · have hu_l := hmem_of_ne u fun hfix ↦ hur (hu.symm.eq_of_left hfix)
      simp only [l, List.mem_cons, List.mem_reverse, Finset.mem_sort] at hu_l
      rcases hu_l with rfl | rfl | huT
      exacts [le_rfl, hrs.le, (hT' u huT).1.le]
  intro hcomp
  rcases hcomp with ⟨v, w, henc⟩ | ⟨w, hidi⟩
  · have hv_ne : σ v ≠ v :=
      (LinearSubdigraph.cycleMin_lt_cycleMax_iff σ v).mp (henc.2.2.1.trans henc.2.2.2)
    exact henc.1 ((hsame_of_mem v (hmem_of_ne v hv_ne)).symm.trans
      (hsame_of_mem w (hmem_of_ne w henc.2.1)))
  · rcases hidi with ⟨p1, j, p2, p3, hinc1, _, hinc2, pre, post, hsub⟩
    have hp1_pos : 0 < p1.length := by
      have hlen := hinc1.1; simp only [List.length_append, List.length_singleton] at hlen; omega
    rcases p3 with _ | ⟨y, p3'⟩
    · exact absurd hinc2.1 (by simp)
    have hwy : w < y := (List.isChain_cons_cons.mp hinc2.2).1
    let S := LinearSubdigraph.permCycleStd σ w
    let L := LinearSubdigraph.permCycleVertices σ w
    let idx := (pre ++ p1 ++ j :: p2).length
    have hS_split : S = (pre ++ p1 ++ j :: p2) ++ w :: y :: (p3' ++ post) := by
      simpa [S, List.append_assoc, List.cons_append] using hsub.symm
    have hidx_pos : 0 < idx := by
      simp only [idx, List.length_append, List.length_cons]; omega
    have hidx1_lt : idx + 1 < S.length := by
      rw [hS_split]; simp only [idx, List.length_append, List.length_cons]; omega
    have hS_def : S = L ++ [LinearSubdigraph.cycleMin σ w] := rfl
    have hidx_lt_L : idx < L.length := by
      have hlen : S.length = L.length + 1 := by simp [hS_def]
      omega
    have hSi : S[idx]'(by omega) = w := by
      simp only [hS_split, idx, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
    have hSi1 : S[idx + 1]'hidx1_lt = y := by
      simp only [hS_split, List.getElem_append_right (Nat.le_succ idx),
        show idx + 1 - (pre ++ p1 ++ j :: p2).length = 1 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]
    have hLi : L[idx]'hidx_lt_L = w := by
      have heq : S[idx]'(by omega) = L[idx]'hidx_lt_L := by
        simp only [hS_def, List.getElem_append_left hidx_lt_L]
      exact heq.symm.trans hSi
    have hL0 : L[0]'(by omega) = LinearSubdigraph.cycleMin σ w := by
      have h0 := LinearSubdigraph.getElem_permCycleStd_eq_pow σ w 0
        (by rw [LinearSubdigraph.length_permCycleStd]; exact Nat.zero_lt_succ _)
      simpa [L, LinearSubdigraph.permCycleStd_def,
        List.getElem_append_left (by omega : 0 < L.length)] using h0
    have hw_ne_min : w ≠ LinearSubdigraph.cycleMin σ w := fun heq ↦ by
      rw [heq, ← hL0] at hLi
      exact absurd ((LinearSubdigraph.permCycleVertices_nodup σ w).getElem_inj_iff.mp hLi)
        (by omega)
    have hσw_eq : y = σ w := by
      have hchain := List.isChain_iff_getElem.mp (LinearSubdigraph.isChain_permCycleStd σ w)
        idx hidx1_lt
      change S[idx + 1]'hidx1_lt = σ (S[idx]'(by omega)) at hchain
      rwa [hSi1, hSi] at hchain
    have hw_lt_app : w < σ w := hσw_eq ▸ hwy
    have hw_l := hmem_of_ne w hw_lt_app.ne'
    simp only [l, List.mem_cons, List.mem_reverse, Finset.mem_sort] at hw_l
    rcases hw_l with rfl | rfl | hwT
    · exact hw_ne_min hr_min.symm
    · exact lt_asymm hw_lt_app (cycleSubdigraphPerm_apply_s_lt hrs hT')
    · exact lt_asymm hw_lt_app (cycleSubdigraphPerm_apply_mem_lt hrs hT' hwT)

/-- Concrete $r = 1, s = 2$ (0-based `0, 1`) single-subdigraph identity on `Fin (n + 2)`. -/
theorem example_r1_s2_subdigraph (n : ℕ) {R : Type*} [Fintype C] [CommRing R]
    (G : ColoredDigraph (Fin (n + 2)) C) (x : Fin (n + 2) → C → R) :
    (-1 : R) ^ ((n + 2) - TauCeti.orbitCount (cycleSubdigraphPerm (0 : Fin (n + 2)) 1 ∅)) *
        LinearSubdigraph.permWeight (G.coloredPathMatrix x)
          (cycleSubdigraphPerm (0 : Fin (n + 2)) 1 ∅) =
      - w1PairEval G x 0 1 := by
  have h01 : (0 : Fin (n + 2)) < 1 := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_one]; omega
  have hIoo : Finset.Ioo (0 : Fin (n + 2)) 1 = ∅ := by
    ext t
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and, not_lt, Fin.lt_def,
      Fin.val_zero, Fin.val_one]
    omega
  have hsum := sum_cycleSubdigraphPerm_eq_neg_w1PairEval G x h01
  rwa [hIoo, Finset.powerset_empty, Finset.sum_singleton, Fintype.card_fin] at hsum

end W1CycleNonComplexity

end

end ColoredDigraph

end Papers.arxiv_2204_03367
