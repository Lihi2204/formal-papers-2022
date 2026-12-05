module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04216.ProbTools
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Path Covering, Parallel-Round Query Primitives, and Pre-Sampled Random Tapes

This module provides reusable building blocks shared across the parallel randomized algorithms of
`arXiv:2208.04216` (`RootAndParent.lean`, `Separators.lean`, `SpanningTree.lean`):

## Main definitions

- `queryAncestorsIn`, `queryDescendantsIn`, `queryMinimalIn`, `queryMaximalIn`: 1-round parallel
  path-query primitives on `ParQueryAlg (V × V)`.
- `StepTape`, `ShrinkTape`, `stepTapePMF`, `shrinkTapePMF`: oracle-independent pre-sampled random
  tapes for adaptive uniform subset sampling.
- `rootEpsThreshold`: explicit size threshold `N₀(C, ε)` for `O(n)`-query `O(1)`-round root and
  parent learning.

## Main results

- `exists_dipath_cover_of_boundedRootPaths`, `restrict_dipath_cover`: cover `ancestors G v` (and
  any subset `Y`) by at most `c` duplicate-free `TransGen`-ordered lists.
- `shrink_ancestors_card_le`, `shrink_descendants_card_le`: deterministic scattering-shrinkage
  bounds `|Y'| ≤ 2 c s`.
- `two_mul_c_mul_s_le`, `rootEpsThreshold_spec`, `ceil_four_sqrt_sq_le`: analytic helpers.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

/-! ## Path-Covering and Scattering-Shrinkage Lemmas -/

section PathCovering

variable {V : Type*}

/-- Every chain in `G.Adj` is pairwise ordered under `Relation.TransGen G.Adj`. -/
theorem pairwise_transGen_of_isChain {G : Digraph V} {p : List V} (hch : p.IsChain G.Adj) :
    p.Pairwise (Relation.TransGen G.Adj) := by
  induction p with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    cases as with
    | nil => exact List.pairwise_singleton _ _
    | cons b bs =>
      rw [List.isChain_cons_cons] at hch
      have hpw := ih hch.2
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact .single hch.1
      · exact Relation.TransGen.head hch.1 ((List.pairwise_cons.mp hpw).1 z hz')

/-- Concatenating two dipaths `r →* x` and `x →* v` in a DAG yields a dipath `r →* v` through `x`.
-/
theorem isDipath_concat_of_isDAG {G : Digraph V} (hDAG : IsDAG G) {r x v : V} {p₁ p₂ : List V}
    (hp₁ : G.IsDipath r x p₁) (hp₂ : G.IsDipath x v p₂) :
    ∃ p : List V, G.IsDipath r v p ∧ x ∈ p := by
  rcases hp₁ with ⟨-, hhd₁, hlst₁, hch₁⟩
  rcases hp₂ with ⟨-, hhd₂, hlst₂, hch₂⟩
  cases p₂ with
  | nil => simp at hhd₂
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hhd₂
    subst hhd₂
    have hch : (p₁ ++ ys).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hch₁, hch₂.tail, fun a ha b hb => ?_⟩
      rw [hlst₁, Option.mem_some_iff] at ha
      subst ha
      cases ys with
      | nil => simp at hb
      | cons z zs =>
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst hb
        exact (List.isChain_cons_cons.mp hch₂).1
    refine ⟨p₁ ++ ys, ⟨hDAG.nodup_of_isChain hch, ?_, ?_, hch⟩,
      List.mem_append_left ys (List.mem_of_getLast? hlst₁)⟩
    · cases p₁ with
      | nil => simp at hhd₁
      | cons a as => simpa using hhd₁
    · cases ys with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlst₂
        simpa [hlst₂] using hlst₁
      | cons z zs =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z zs)]
        simpa using hlst₂

/-- In a finite DAG with `HasBoundedRootPaths G v c`, `ancestors G v` is covered by a set `P` of at
most `c` dipaths, all contained in `ancestors G v`. -/
theorem exists_dipath_cover_of_boundedRootPaths [Fintype V] {G : Digraph V}
    (hDAG : IsDAG G) {v : V} {c : ℕ} (hbp : HasBoundedRootPaths G v c) :
    ∃ P : Finset (List V), P.card ≤ c ∧
      (∀ p ∈ P, p.Nodup ∧ p.IsChain G.Adj ∧ ∀ x ∈ p, x ∈ ancestors G v) ∧
      ∀ x ∈ ancestors G v, ∃ p ∈ P, x ∈ p := by
  classical
  obtain ⟨P₀, hP₀card, hP₀⟩ := hbp
  refine ⟨P₀.filter fun p => ∃ r : V, IsRoot G r ∧ G.IsDipath r v p,
    (Finset.card_filter_le _ _).trans hP₀card, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, -, hp_dip⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨hp_dip.1, hp_dip.2.2.2, fun x hx =>
      mem_ancestors.mpr (mem_isDipath_reach hp_dip hx).2⟩
  · intro x hx
    have hxv : Relation.ReflTransGen G.Adj x v := mem_ancestors.mp hx
    obtain ⟨r, hr, hrx⟩ := hDAG.exists_root_ancestor x
    obtain ⟨p₁, hp₁⟩ := hDAG.reflTransGen_iff_exists_dipath.mp hrx
    obtain ⟨p₂, hp₂⟩ := hDAG.reflTransGen_iff_exists_dipath.mp hxv
    obtain ⟨p, hp, hxp⟩ := isDipath_concat_of_isDAG hDAG hp₁ hp₂
    exact ⟨p, Finset.mem_filter.mpr ⟨hP₀ r hr p hp, r, hr, hp⟩, hxp⟩

/-- Restricting a dipath cover of `ancestors G v` to any subset `Y ⊆ ancestors G v` yields at most
`c` duplicate-free `TransGen`-ordered lists covering `Y`. -/
theorem restrict_dipath_cover [Fintype V] {G : Digraph V}
    {v : V} {c : ℕ} {P : Finset (List V)}
    (hPcard : P.card ≤ c)
    (hP : ∀ p ∈ P, p.Nodup ∧ p.IsChain G.Adj ∧ ∀ x ∈ p, x ∈ ancestors G v)
    (hPcov : ∀ x ∈ ancestors G v, ∃ p ∈ P, x ∈ p)
    {Y : Finset V} (hYsub : Y ⊆ ancestors G v) :
    ∃ Q : Finset (List V), Q.card ≤ c ∧
      (∀ q ∈ Q, q.Nodup ∧ q.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ q, x ∈ Y) ∧
      ∀ x ∈ Y, ∃ q ∈ Q, x ∈ q := by
  classical
  refine ⟨P.image (fun p => p.filter fun x => decide (x ∈ Y)),
    Finset.card_image_le.trans hPcard, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hnd, hch, -⟩ := hP p hpP
    refine ⟨hnd.filter _, (pairwise_transGen_of_isChain hch).filter _, fun x hx => ?_⟩
    exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  · intro x hx
    obtain ⟨p, hpP, hxp⟩ := hPcov x (hYsub hx)
    exact ⟨p.filter fun z => decide (z ∈ Y), Finset.mem_image_of_mem _ hpP,
      List.mem_filter.mpr ⟨hxp, decide_eq_true hx⟩⟩

/-- Scattering shrinkage for `learn-root`: if `S : Fin m → V` hits every length-`2s` subsegment of
every ordered list `p ∈ P`, and `y` is minimal in `S`, then
`|{a ∈ Y | pathQuery G a y = true}| ≤ 2 * c * s`. -/
theorem shrink_ancestors_card_le {G : Digraph V} (hDAG : IsDAG G)
    {Y : Finset V} {P : Finset (List V)} {c m s : ℕ}
    (hPcard : P.card ≤ c)
    (hPord : ∀ p ∈ P, p.Nodup ∧ p.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ p, x ∈ Y)
    (hPcov : ∀ x ∈ Y, ∃ p ∈ P, x ∈ p)
    {S : Fin m → V}
    (hscat : ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
      b - a < 2 * s)
    {y : V} (hymin : ∀ j : Fin m, S j ≠ y → ¬Relation.ReflTransGen G.Adj (S j) y) :
    (Y.filter fun a => pathQuery G a y = true).card ≤ 2 * c * s := by
  classical
  set Y' := Y.filter fun a => pathQuery G a y = true
  have hsub : Y' ⊆ P.biUnion fun p => p.toFinset ∩ Y' := by
    intro x hx
    obtain ⟨p, hpP, hxp⟩ := hPcov x (Finset.mem_filter.mp hx).1
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxp, hx⟩⟩
  have hpath_le : ∀ p ∈ P, (p.toFinset ∩ Y').card ≤ 2 * s := by
    intro p hpP
    obtain ⟨-, hpw, -⟩ := hPord p hpP
    set I : Finset (Fin p.length) := Finset.univ.filter fun i : Fin p.length => p[i] ∈ Y'
    have himg : p.toFinset ∩ Y' ⊆ I.image fun i : Fin p.length => p[i] := by
      intro x hx
      obtain ⟨hxp, hxY'⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxp)
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY'⟩, rfl⟩
    have hcard_le : (p.toFinset ∩ Y').card ≤ I.card :=
      (Finset.card_le_card himg).trans Finset.card_image_le
    by_cases hI : I.Nonempty
    · let imax : Fin p.length := I.max' hI
      have himax_mem : imax ∈ I := Finset.max'_mem I hI
      have himax_Y' : p[imax] ∈ Y' := (Finset.mem_filter.mp himax_mem).2
      have himax_reach : Relation.ReflTransGen G.Adj p[imax] y :=
        pathQuery_eq_true.mp (Finset.mem_filter.mp himax_Y').2
      have hmiss : ∀ (i : ℕ) (hi : i < p.length), 0 ≤ i → i < imax.1 →
          ∀ j : Fin m, S j ≠ p[i] := by
        intro i hi _ hlt j hSj
        have htr : Relation.TransGen G.Adj p[i] p[imax] :=
          List.pairwise_iff_getElem.mp hpw i imax.1 hi imax.2 hlt
        have hSj_reach : Relation.ReflTransGen G.Adj (S j) y :=
          hSj ▸ htr.to_reflTransGen.trans himax_reach
        have hSj_ne : S j ≠ y := by
          intro hEq
          have hp_eq : p[i] = y := hSj.symm.trans hEq
          have htr_self : Relation.TransGen G.Adj p[i] p[i] := by
            have h1 : Relation.ReflTransGen G.Adj p[imax] p[i] :=
              Eq.ndrec (motive := fun z => Relation.ReflTransGen G.Adj p[imax] z)
                himax_reach hp_eq.symm
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with h2 | h2
            · exact Eq.ndrec (motive := fun z => Relation.TransGen G.Adj p[i] z) htr h2.symm
            · exact htr.trans h2
          exact hDAG.irrefl p[i] htr_self
        exact hymin j hSj_ne hSj_reach
      have hlt2s : imax.1 - 0 < 2 * s :=
        hscat p hpP 0 imax.1 (Nat.zero_le _) imax.2.le hmiss
      have hI_le : I.card ≤ imax.1 + 1 := by
        have hinj : I.card ≤ (Finset.range (imax.1 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin p.length => i.1) ?_ ?_
          · intro i hi
            have hle : i.1 ≤ imax.1 := Finset.le_max' I i (Finset.mem_coe.mp hi)
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          · intro i₁ _ i₂ _ hEq
            exact Fin.ext hEq
        simpa using hinj
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty] at hcard_le
      omega
  calc Y'.card ≤ (P.biUnion fun p => p.toFinset ∩ Y').card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (p.toFinset ∩ Y').card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, (2 * s) := Finset.sum_le_sum hpath_le
    _ = P.card * (2 * s) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ c * (2 * s) := Nat.mul_le_mul_right _ hPcard
    _ = 2 * c * s := by ring

/-- Scattering shrinkage for `learn-parent`: symmetric dual of `shrink_ancestors_card_le` for a
maximal element `y` of `S`, bounding `|{b ∈ Y | pathQuery G y b = true}| ≤ 2 * c * s`. -/
theorem shrink_descendants_card_le {G : Digraph V} (hDAG : IsDAG G)
    {Y : Finset V} {P : Finset (List V)} {c m s : ℕ}
    (hPcard : P.card ≤ c)
    (hPord : ∀ p ∈ P, p.Nodup ∧ p.Pairwise (Relation.TransGen G.Adj) ∧ ∀ x ∈ p, x ∈ Y)
    (hPcov : ∀ x ∈ Y, ∃ p ∈ P, x ∈ p)
    {S : Fin m → V}
    (hscat : ∀ p ∈ P, ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      (∀ (i : ℕ) (hi : i < p.length), a ≤ i → i < b → ∀ j : Fin m, S j ≠ p[i]) →
      b - a < 2 * s)
    {y : V} (hymax : ∀ j : Fin m, S j ≠ y → ¬Relation.ReflTransGen G.Adj y (S j)) :
    (Y.filter fun b => pathQuery G y b = true).card ≤ 2 * c * s := by
  classical
  set Y' := Y.filter fun b => pathQuery G y b = true
  have hsub : Y' ⊆ P.biUnion fun p => p.toFinset ∩ Y' := by
    intro x hx
    obtain ⟨p, hpP, hxp⟩ := hPcov x (Finset.mem_filter.mp hx).1
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxp, hx⟩⟩
  have hpath_le : ∀ p ∈ P, (p.toFinset ∩ Y').card ≤ 2 * s := by
    intro p hpP
    obtain ⟨-, hpw, -⟩ := hPord p hpP
    set I : Finset (Fin p.length) := Finset.univ.filter fun i : Fin p.length => p[i] ∈ Y'
    have himg : p.toFinset ∩ Y' ⊆ I.image fun i : Fin p.length => p[i] := by
      intro x hx
      obtain ⟨hxp, hxY'⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxp)
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxY'⟩, rfl⟩
    have hcard_le : (p.toFinset ∩ Y').card ≤ I.card :=
      (Finset.card_le_card himg).trans Finset.card_image_le
    by_cases hI : I.Nonempty
    · let imin : Fin p.length := I.min' hI
      have himin_mem : imin ∈ I := Finset.min'_mem I hI
      have himin_Y' : p[imin] ∈ Y' := (Finset.mem_filter.mp himin_mem).2
      have himin_reach : Relation.ReflTransGen G.Adj y p[imin] :=
        pathQuery_eq_true.mp (Finset.mem_filter.mp himin_Y').2
      have hmiss : ∀ (i : ℕ) (hi : i < p.length), imin.1 + 1 ≤ i → i < p.length →
          ∀ j : Fin m, S j ≠ p[i] := by
        intro i hi hge _ j hSj
        have htr : Relation.TransGen G.Adj p[imin] p[i] :=
          List.pairwise_iff_getElem.mp hpw imin.1 i imin.2 hi (by omega)
        have hSj_reach : Relation.ReflTransGen G.Adj y (S j) :=
          hSj ▸ himin_reach.trans htr.to_reflTransGen
        have hSj_ne : S j ≠ y := by
          intro hEq
          have hp_eq : p[i] = y := hSj.symm.trans hEq
          have htr_self : Relation.TransGen G.Adj p[imin] p[imin] := by
            have h1 : Relation.ReflTransGen G.Adj p[i] p[imin] :=
              Eq.ndrec (motive := fun z => Relation.ReflTransGen G.Adj z p[imin])
                himin_reach hp_eq.symm
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with h2 | h2
            · exact Eq.ndrec (motive := fun z => Relation.TransGen G.Adj p[imin] z) htr h2.symm
            · exact htr.trans h2
          exact hDAG.irrefl p[imin] htr_self
        exact hymax j hSj_ne hSj_reach
      have hlt2s : p.length - (imin.1 + 1) < 2 * s :=
        hscat p hpP (imin.1 + 1) p.length imin.2 le_rfl hmiss
      have hI_le : I.card ≤ p.length - imin.1 := by
        have hinj : I.card ≤ (Finset.range (p.length - imin.1)).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin p.length => i.1 - imin.1) ?_ ?_
          · intro i hi
            have hge : imin.1 ≤ i.1 := Finset.min'_le I i (Finset.mem_coe.mp hi)
            have hilt : i.1 < p.length := i.2
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.sub_lt_sub_right hge hilt))
          · intro i₁ hi₁ i₂ hi₂ hEq
            have h1 : imin.1 ≤ i₁.1 := Finset.min'_le I i₁ (Finset.mem_coe.mp hi₁)
            have h2 : imin.1 ≤ i₂.1 := Finset.min'_le I i₂ (Finset.mem_coe.mp hi₂)
            have hEq' : i₁.1 - imin.1 = i₂.1 - imin.1 := hEq
            exact Fin.ext (by omega)
        simpa using hinj
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty] at hcard_le
      omega
  calc Y'.card ≤ (P.biUnion fun p => p.toFinset ∩ Y').card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (p.toFinset ∩ Y').card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, (2 * s) := Finset.sum_le_sum hpath_le
    _ = P.card * (2 * s) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ c * (2 * s) := Nat.mul_le_mul_right _ hPcard
    _ = 2 * c * s := by ring

end PathCovering

/-! ## Reusable Parallel-Round Path-Query Primitives -/

section ParallelPrimitives

variable {V : Type}

/-- Membership characterization for zipping a query list with its oracle answers and filtering by
`true`. -/
theorem mem_filterMap_zip_map_iff {α : Type*} (f : α → Bool) (qs : List α) (a : α) :
    a ∈ ((qs.zip (qs.map f)).filterMap fun p => if p.2 then some p.1 else none) ↔
      a ∈ qs ∧ f a = true := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.mem_cons]
    cases hf : f q
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨ha, hfa⟩; exact ⟨Or.inr ha, hfa⟩
      · rintro ⟨rfl | ha, hfa⟩
        · rw [hf] at hfa; cases hfa
        · exact ⟨ha, hfa⟩
    · simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨ha, hfa⟩)
        · exact ⟨Or.inl rfl, hf⟩
        · exact ⟨Or.inr ha, hfa⟩
      · rintro ⟨rfl | ha, hfa⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ha, hfa⟩

/-- Query `path(u, v)` for all `u ∈ U` in 1 parallel round (`|U|` queries), returning
`{u ∈ U | path(u, v) = true}`. -/
noncomputable def queryAncestorsIn [DecidableEq V] (U : Finset V) (v : V) :
    ParQueryAlg (V × V) (Finset V) :=
  let us := U.toList
  (ParQueryAlg.queryBatch (us.map fun u => (u, v))).map fun ans =>
    (((us.zip ans).filterMap fun p => if p.2 then some p.1 else none)).toFinset

theorem eval_queryAncestorsIn [DecidableEq V] (G : Digraph V) (U : Finset V) (v : V) :
    ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn U v) =
      U.filter fun u => pathQuery G u v = true := by
  classical
  simp only [queryAncestorsIn, ParQueryAlg.eval_map, ParQueryAlg.eval_queryBatch, List.map_map]
  ext u
  rw [List.mem_toFinset, Finset.mem_filter]
  have h := mem_filterMap_zip_map_iff (fun x : V => pathQuery G x v) U.toList u
  have hfn : ((pairPathOracle G) ∘ fun x : V => (x, v)) = fun x : V => pathQuery G x v := rfl
  rw [hfn, h, Finset.mem_toList]

theorem numQueries_queryAncestorsIn [DecidableEq V] (oracle : V × V → Bool) (U : Finset V)
    (v : V) :
    ParQueryAlg.numQueries oracle (queryAncestorsIn U v) = U.card := by
  simp [queryAncestorsIn]

theorem numRounds_queryAncestorsIn [DecidableEq V] (oracle : V × V → Bool) (U : Finset V)
    (v : V) :
    ParQueryAlg.numRounds oracle (queryAncestorsIn U v) = 1 := by
  simp [queryAncestorsIn]

/-- Query `path(u, w)` for all `w ∈ U` in 1 parallel round (`|U|` queries), returning
`{w ∈ U | path(u, w) = true}`. -/
noncomputable def queryDescendantsIn [DecidableEq V] (U : Finset V) (u : V) :
    ParQueryAlg (V × V) (Finset V) :=
  let ws := U.toList
  (ParQueryAlg.queryBatch (ws.map fun w => (u, w))).map fun ans =>
    (((ws.zip ans).filterMap fun p => if p.2 then some p.1 else none)).toFinset

theorem eval_queryDescendantsIn [DecidableEq V] (G : Digraph V) (U : Finset V) (u : V) :
    ParQueryAlg.eval (pairPathOracle G) (queryDescendantsIn U u) =
      U.filter fun w => pathQuery G u w = true := by
  classical
  simp only [queryDescendantsIn, ParQueryAlg.eval_map, ParQueryAlg.eval_queryBatch, List.map_map]
  ext w
  rw [List.mem_toFinset, Finset.mem_filter]
  have h := mem_filterMap_zip_map_iff (fun x : V => pathQuery G u x) U.toList w
  have hfn : ((pairPathOracle G) ∘ fun x : V => (u, x)) = fun x : V => pathQuery G u x := rfl
  rw [hfn, h, Finset.mem_toList]

theorem numQueries_queryDescendantsIn [DecidableEq V] (oracle : V × V → Bool) (U : Finset V)
    (u : V) :
    ParQueryAlg.numQueries oracle (queryDescendantsIn U u) = U.card := by
  simp [queryDescendantsIn]

theorem numRounds_queryDescendantsIn [DecidableEq V] (oracle : V × V → Bool) (U : Finset V)
    (u : V) :
    ParQueryAlg.numRounds oracle (queryDescendantsIn U u) = 1 := by
  simp [queryDescendantsIn]

/-- Query all pairs `(a, b) ∈ L × L` in 1 parallel round (`L.length ^ 2` queries) and return the
first minimal element `y ∈ L` (no `a ∈ L \ {y}` satisfies `path(a, y) = true`), or `default`. -/
def queryMinimalIn [DecidableEq V] (L : List V) (default : V) : ParQueryAlg (V × V) V :=
  let pairs := L.flatMap fun a => L.map fun b => (a, b)
  (ParQueryAlg.queryBatch pairs).map fun ans =>
    let hits := (pairs.zip ans).filterMap fun p => if p.2 then some p.1 else none
    match L.find? fun y => L.all fun a => decide (a = y ∨ (a, y) ∉ hits) with
    | some y => y
    | none => default

theorem numQueries_queryMinimalIn [DecidableEq V] (oracle : V × V → Bool) (L : List V)
    (default : V) :
    ParQueryAlg.numQueries oracle (queryMinimalIn L default) = L.length * L.length := by
  simp only [queryMinimalIn, ParQueryAlg.numQueries_map, ParQueryAlg.numQueries_queryBatch,
    List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]

theorem numRounds_queryMinimalIn [DecidableEq V] (oracle : V × V → Bool) (L : List V)
    (default : V) :
    ParQueryAlg.numRounds oracle (queryMinimalIn L default) = 1 := by
  simp [queryMinimalIn]

theorem eval_queryMinimalIn_of_isDAG [Finite V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {L : List V} (hL : L ≠ []) (default : V) :
    let y := ParQueryAlg.eval (pairPathOracle G) (queryMinimalIn L default)
    y ∈ L ∧ ∀ a ∈ L, a ≠ y → ¬Relation.ReflTransGen G.Adj a y := by
  simp only [queryMinimalIn, ParQueryAlg.eval_map, ParQueryAlg.eval_queryBatch]
  set pairs := L.flatMap fun a => L.map fun b => (a, b)
  set hits := (pairs.zip (pairs.map (pairPathOracle G))).filterMap
    fun p => if p.2 then some p.1 else none
  have hhits : ∀ a b : V, (a, b) ∈ hits ↔ a ∈ L ∧ b ∈ L ∧ Relation.ReflTransGen G.Adj a b := by
    intro a b
    rw [mem_filterMap_zip_map_iff]
    simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, pairPathOracle_eq_pathQuery,
      pathQuery_eq_true]
    constructor
    · rintro ⟨⟨a', ha', b', hb', rfl, rfl⟩, hab⟩
      exact ⟨ha', hb', hab⟩
    · rintro ⟨ha, hb, hab⟩
      exact ⟨⟨a, ha, b, hb, rfl, rfl⟩, hab⟩
  set pred : V → Bool := fun y => L.all fun a => decide (a = y ∨ (a, y) ∉ hits)
  have hpred_iff : ∀ y ∈ L, pred y = true ↔ ∀ a ∈ L, a ≠ y → ¬Relation.ReflTransGen G.Adj a y := by
    intro y hy
    simp only [pred, List.all_eq_true, decide_eq_true_eq, hhits]
    constructor
    · intro h a ha hne hay
      exact ((h a ha).resolve_left hne) ⟨ha, hy, hay⟩
    · intro h a ha
      by_cases hEq : a = y
      · exact Or.inl hEq
      · exact Or.inr fun hc => h a ha hEq hc.2.2
  cases hfind : L.find? pred with
  | some y =>
    have hyL : y ∈ L := List.mem_of_find?_eq_some hfind
    have hyp : pred y = true := List.find?_some hfind
    exact ⟨hyL, (hpred_iff y hyL).mp hyp⟩
  | none =>
    exfalso
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil L hL
    have hne : L.toFinset.Nonempty := ⟨x₀, List.mem_toFinset.mpr hx₀⟩
    obtain ⟨y, hyF, hymin⟩ := hDAG.exists_minimal_in_finset hne
    have hyL : y ∈ L := List.mem_toFinset.mp hyF
    have hyp : pred y = true :=
      (hpred_iff y hyL).mpr fun a ha hne => hymin a (List.mem_toFinset.mpr ha) hne
    exact List.find?_eq_none.mp hfind y hyL hyp

/-- Query all pairs `(a, b) ∈ L × L` in 1 parallel round (`L.length ^ 2` queries) and return the
first maximal element `y ∈ L` (no `b ∈ L \ {y}` satisfies `path(y, b) = true`), or `default`. -/
def queryMaximalIn [DecidableEq V] (L : List V) (default : V) : ParQueryAlg (V × V) V :=
  let pairs := L.flatMap fun a => L.map fun b => (a, b)
  (ParQueryAlg.queryBatch pairs).map fun ans =>
    let hits := (pairs.zip ans).filterMap fun p => if p.2 then some p.1 else none
    match L.find? fun y => L.all fun b => decide (b = y ∨ (y, b) ∉ hits) with
    | some y => y
    | none => default

theorem numQueries_queryMaximalIn [DecidableEq V] (oracle : V × V → Bool) (L : List V)
    (default : V) :
    ParQueryAlg.numQueries oracle (queryMaximalIn L default) = L.length * L.length := by
  simp only [queryMaximalIn, ParQueryAlg.numQueries_map, ParQueryAlg.numQueries_queryBatch,
    List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]

theorem numRounds_queryMaximalIn [DecidableEq V] (oracle : V × V → Bool) (L : List V)
    (default : V) :
    ParQueryAlg.numRounds oracle (queryMaximalIn L default) = 1 := by
  simp [queryMaximalIn]

theorem eval_queryMaximalIn_of_isDAG [Finite V] [DecidableEq V] {G : Digraph V} (hDAG : IsDAG G)
    {L : List V} (hL : L ≠ []) (default : V) :
    let y := ParQueryAlg.eval (pairPathOracle G) (queryMaximalIn L default)
    y ∈ L ∧ ∀ b ∈ L, b ≠ y → ¬Relation.ReflTransGen G.Adj y b := by
  simp only [queryMaximalIn, ParQueryAlg.eval_map, ParQueryAlg.eval_queryBatch]
  set pairs := L.flatMap fun a => L.map fun b => (a, b)
  set hits := (pairs.zip (pairs.map (pairPathOracle G))).filterMap
    fun p => if p.2 then some p.1 else none
  have hhits : ∀ a b : V, (a, b) ∈ hits ↔ a ∈ L ∧ b ∈ L ∧ Relation.ReflTransGen G.Adj a b := by
    intro a b
    rw [mem_filterMap_zip_map_iff]
    simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, pairPathOracle_eq_pathQuery,
      pathQuery_eq_true]
    constructor
    · rintro ⟨⟨a', ha', b', hb', rfl, rfl⟩, hab⟩
      exact ⟨ha', hb', hab⟩
    · rintro ⟨ha, hb, hab⟩
      exact ⟨⟨a, ha, b, hb, rfl, rfl⟩, hab⟩
  set pred : V → Bool := fun y => L.all fun b => decide (b = y ∨ (y, b) ∉ hits)
  have hpred_iff : ∀ y ∈ L, pred y = true ↔ ∀ b ∈ L, b ≠ y → ¬Relation.ReflTransGen G.Adj y b := by
    intro y hy
    simp only [pred, List.all_eq_true, decide_eq_true_eq, hhits]
    constructor
    · intro h b hb hne hyb
      exact ((h b hb).resolve_left hne) ⟨hy, hb, hyb⟩
    · intro h b hb
      by_cases hEq : b = y
      · exact Or.inl hEq
      · exact Or.inr fun hc => h b hb hEq hc.2.2
  cases hfind : L.find? pred with
  | some y =>
    have hyL : y ∈ L := List.mem_of_find?_eq_some hfind
    have hyp : pred y = true := List.find?_some hfind
    exact ⟨hyL, (hpred_iff y hyL).mp hyp⟩
  | none =>
    exfalso
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil L hL
    have hne : L.toFinset.Nonempty := ⟨x₀, List.mem_toFinset.mpr hx₀⟩
    obtain ⟨y, hyF, hymax⟩ := hDAG.exists_maximal_in_finset hne
    have hyL : y ∈ L := List.mem_toFinset.mp hyF
    have hyp : pred y = true :=
      (hpred_iff y hyL).mpr fun b hb hne => hymax b (List.mem_toFinset.mpr hb) hne
    exact List.find?_eq_none.mp hfind y hyL hyp

end ParallelPrimitives

/-! ## Pre-Sampled Random Tapes and Analytic Bounds -/

section RandomTapes

/-- One step's pre-sampled random tape: an independent `m`-element uniform sample for every
nonempty subset `Y ⊆ V`. -/
abbrev StepTape (V : Type) (m : ℕ) :=
  ∀ _ : {Y : Finset V // Y.Nonempty}, Fin m → V

/-- Pre-sampled random tape for `T` independent shrink steps. -/
@[expose] def ShrinkTape (V : Type) (m : ℕ) : ℕ → Type
  | 0 => PUnit
  | T + 1 => StepTape V m × ShrinkTape V m T

/-- Product distribution on `StepTape V m`. -/
noncomputable def stepTapePMF (V : Type) [Fintype V] (m : ℕ) : PMF (StepTape V m) :=
  Cslib.Probability.PMF.pi fun Y : {Y : Finset V // Y.Nonempty} => sampleFinset Y.1 Y.2 m

/-- Product distribution on `ShrinkTape V m T`. -/
noncomputable def shrinkTapePMF (V : Type) [Fintype V] (m : ℕ) :
    (T : ℕ) → PMF (ShrinkTape V m T)
  | 0 => PMF.pure PUnit.unit
  | T + 1 =>
      (stepTapePMF V m).bind fun ω₀ =>
        (shrinkTapePMF V m T).map fun ωs => (ω₀, ωs)

theorem stepTapePMF_map_eval (V : Type) [Fintype V] (m : ℕ)
    (Y : {Y : Finset V // Y.Nonempty}) :
    (stepTapePMF V m).map (fun ω => ω Y) = sampleFinset Y.1 Y.2 m := by
  exact Cslib.Probability.PMF.pi_map_eval _ Y

theorem shrinkTapePMF_succ (V : Type) [Fintype V] (m T : ℕ) :
    shrinkTapePMF V m (T + 1) =
      (stepTapePMF V m).bind fun ω₀ =>
        (shrinkTapePMF V m T).map fun ωs => (ω₀, ωs) := by
  rfl

theorem mem_support_shrinkTapePMF_succ {V : Type} [Fintype V] {m T : ℕ}
    {ω₀ : StepTape V m} {ωs : ShrinkTape V m T} :
    (ω₀, ωs) ∈ (shrinkTapePMF V m (T + 1)).support ↔
      ω₀ ∈ (stepTapePMF V m).support ∧ ωs ∈ (shrinkTapePMF V m T).support := by
  change (ω₀, ωs) ∈ ((stepTapePMF V m).bind fun ω₀ =>
    (shrinkTapePMF V m T).map fun ωs => (ω₀, ωs)).support ↔ _
  rw [PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨a, ha, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨b, hb, hEq⟩ := hmap
    cases hEq
    exact ⟨ha, hb⟩
  · rintro ⟨h0, hs⟩
    exact ⟨ω₀, h0, by rw [PMF.mem_support_map_iff]; exact ⟨ωs, hs, rfl⟩⟩

theorem mem_support_stepTapePMF_iff {V : Type} [Fintype V] {m : ℕ} (ω : StepTape V m) :
    ω ∈ (stepTapePMF V m).support ↔
      ∀ Y : {Y : Finset V // Y.Nonempty}, ∀ i : Fin m, ω Y i ∈ Y.1 := by
  simp only [stepTapePMF, Cslib.Probability.PMF.mem_support_pi_iff, mem_support_sampleFinset_iff]

/-- Helper analytic bound: `1 / 2 ≤ Real.log n` for `n ≥ 2`. -/
theorem half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h3 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact hlog2.trans (Real.log_le_log (by norm_num) hn2)

/-- Helper: when `n ≥ 2`, `4 √n ≤ m`, and `m < Y.card`, the scattering block size satisfies
`2 * c * s ≤ (4 * c * log n / √n) * Y.card`. -/
theorem two_mul_c_mul_s_le {n c m ycard : ℕ} (hn : 2 ≤ n)
    (hm : 4 * Real.sqrt (n : ℝ) ≤ (m : ℝ)) (hy : m < ycard) :
    let s := max 1 ⌈(ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)⌉₊
    ((2 * c * s : ℕ) : ℝ) ≤
      (4 * (c : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * (ycard : ℝ) := by
  intro s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hy_ge : 4 * Real.sqrt (n : ℝ) ≤ (ycard : ℝ) := hm.trans (by exact_mod_cast hy.le)
  have hval_ge : (2 : ℝ) ≤ (ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ hsqrt_pos]
    nlinarith
  have hs_le : (s : ℝ) ≤ 2 * ((ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    have hceil_lt : (⌈(ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)⌉₊ : ℝ) <
        (ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hmax_le : (s : ℝ) ≤ max (1 : ℝ)
        (⌈(ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)⌉₊ : ℝ) := by
      simp only [s, Nat.cast_max, Nat.cast_one, le_rfl]
    have h1 : (1 : ℝ) ≤ 2 * ((ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by linarith
    have h2 : (⌈(ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)⌉₊ : ℝ) ≤
        2 * ((ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by linarith
    exact hmax_le.trans (max_le h1 h2)
  push_cast
  have hc0 : (0 : ℝ) ≤ 2 * (c : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hs_le hc0
  have heq : 2 * (c : ℝ) * (2 * ((ycard : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ))) =
      4 * (c : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) * (ycard : ℝ) := by ring
  linarith

/-- Elementary real inequality: for any `α > 0` and `x > 0`, `Real.log x ≤ x ^ α / α`. -/
theorem log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- Threshold size `N₀(C, ε)` above which `T = ⌈1 / ε⌉₊ + 1` iterations of `learn-root` /
`learn-parent` satisfy `c ≤ n`, `T / n² ≤ 1 / n`, and `ρ^T n ≤ m`. -/
noncomputable def rootEpsThreshold (C ε : ℝ) : ℕ :=
  let T := ⌈1 / ε⌉₊ + 1
  max 4 (max (T * T) ⌈(max 1 (16 * C / ε)) ^ (4 / ε)⌉₊)

/-- Analytic threshold lemma verifying `c ≤ n`, `T / n² ≤ 1 / n`, and `ρ ^ T * n ≤ m` above
`rootEpsThreshold C ε`. -/
theorem rootEpsThreshold_spec {C ε : ℝ} (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {n c : ℕ} (hn : rootEpsThreshold C ε < n)
    (hc : (c : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 - ε)) :
    let T := ⌈1 / ε⌉₊ + 1
    let m := ⌈4 * Real.sqrt (n : ℝ)⌉₊
    2 ≤ n ∧ c ≤ n ∧ (T : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ∧
    (4 * (c : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ^ T * (n : ℝ) ≤ (m : ℝ) := by
  intro T m
  have h4 : 4 ≤ n := by
    have : 4 ≤ rootEpsThreshold C ε := le_max_left _ _
    omega
  have hTT : T * T ≤ n := by
    have : T * T ≤ rootEpsThreshold C ε := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hpow_nat : ⌈(max 1 (16 * C / ε)) ^ (4 / ε)⌉₊ ≤ n := by
    have : ⌈(max 1 (16 * C / ε)) ^ (4 / ε)⌉₊ ≤ rootEpsThreshold C ε :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hbase_ge : (max 1 (16 * C / ε)) ^ (4 / ε) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hpow_nat)
  have hpow_eps4 : max 1 (16 * C / ε) ≤ (n : ℝ) ^ (ε / 4) := by
    have h1 : ((max 1 (16 * C / ε)) ^ (4 / ε)) ^ (ε / 4) ≤ (n : ℝ) ^ (ε / 4) :=
      Real.rpow_le_rpow (by positivity) hbase_ge (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hmul : (4 / ε) * (ε / 4) = 1 := by field_simp
    rwa [hmul, Real.rpow_one] at h1
  have h16C : 16 * C / ε ≤ (n : ℝ) ^ (ε / 4) := (le_max_right _ _).trans hpow_eps4
  have h4Clog : 4 * C * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have hlog := log_le_rpow_div hn_pos (show (0 : ℝ) < ε / 4 by positivity)
    have h1 : 4 * C * Real.log (n : ℝ) ≤ (16 * C / ε) * (n : ℝ) ^ (ε / 4) := by
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 4 * C by positivity)
      have heq : 4 * C * ((n : ℝ) ^ (ε / 4) / (ε / 4)) = (16 * C / ε) * (n : ℝ) ^ (ε / 4) := by
        field_simp; ring
      linarith
    have h2 : (16 * C / ε) * (n : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) :=
      mul_le_mul_of_nonneg_right h16C (by positivity)
    have h3 : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) = (n : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    linarith
  have hc_le_n : c ≤ n := by
    have h1 : C ≤ (n : ℝ) ^ (ε / 4) := by
      have : C ≤ 16 * C / ε := by
        rw [le_div_iff₀ hε0]; nlinarith
      exact this.trans h16C
    have h2 : (n : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have h3 : (n : ℝ) ^ (1 / 2 - ε) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have hcR : (c : ℝ) ≤ (n : ℝ) := by
      calc (c : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 - ε) := hc
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)
        _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) := by norm_num
    exact_mod_cast hcR
  have hT_div : (T : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (n : ℝ) := by
    have hTn : T ≤ n := (Nat.le_mul_self T).trans hTT
    have hTnR : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  have hρ_le : 4 * (c : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (-(ε / 2)) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.sqrt_eq_rpow]
    calc 4 * (c : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
        ≤ 4 * (C * (n : ℝ) ^ (1 / 2 - ε)) * Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = (4 * C * Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 2 - ε) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = (4 * C * Real.log (n : ℝ)) * (n : ℝ) ^ (-ε) := by
          rw [← Real.rpow_sub hn_pos]; congr 2; ring
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right h4Clog (by positivity)
      _ = (n : ℝ) ^ (-(ε / 2)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hT_ge : 1 / ε ≤ (T : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast Nat.le_succ _)
  have hTeps : (1 / 2 : ℝ) ≤ (T : ℝ) * (ε / 2) := by
    have := mul_le_mul_of_nonneg_right hT_ge (show (0 : ℝ) ≤ ε / 2 by positivity)
    have heq : (1 / ε) * (ε / 2) = 1 / 2 := by field_simp
    linarith
  have hshrink : (4 * (c : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ^ T * (n : ℝ) ≤ (m : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h1 : (4 * (c : ℝ) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ^ T ≤
        ((n : ℝ) ^ (-(ε / 2))) ^ T := pow_le_pow_left₀ (by positivity) hρ_le T
    have h2 : ((n : ℝ) ^ (-(ε / 2))) ^ T = (n : ℝ) ^ (-((T : ℝ) * (ε / 2))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    have h3 : (n : ℝ) ^ (-((T : ℝ) * (ε / 2))) * (n : ℝ) = (n : ℝ) ^ (1 - (T : ℝ) * (ε / 2)) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h4' : (n : ℝ) ^ (1 - (T : ℝ) * (ε / 2)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have h5 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (show Real.sqrt (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) by linarith).trans (Nat.le_ceil _)
    have h6 := mul_le_mul_of_nonneg_right h1 hn_pos.le
    rw [h2, h3] at h6
    exact h6.trans (h4'.trans h5)
  exact ⟨by omega, hc_le_n, hT_div, hshrink⟩

/-- Helper bounding `⌈4 √n⌉₊ ^ 2 ≤ 25 * n` for `n ≥ 1`. -/
theorem ceil_four_sqrt_sq_le {n : ℕ} (hn : 1 ≤ n) :
    ⌈4 * Real.sqrt (n : ℝ)⌉₊ * ⌈4 * Real.sqrt (n : ℝ)⌉₊ ≤ 25 * n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hceil : (⌈4 * Real.sqrt (n : ℝ)⌉₊ : ℝ) ≤ 5 * Real.sqrt (n : ℝ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.sqrt (n : ℝ) by positivity)
    linarith
  have hsq : ((⌈4 * Real.sqrt (n : ℝ)⌉₊ * ⌈4 * Real.sqrt (n : ℝ)⌉₊ : ℕ) : ℝ) ≤ 25 * (n : ℝ) := by
    push_cast
    calc (⌈4 * Real.sqrt (n : ℝ)⌉₊ : ℝ) * (⌈4 * Real.sqrt (n : ℝ)⌉₊ : ℝ)
        ≤ (5 * Real.sqrt (n : ℝ)) * (5 * Real.sqrt (n : ℝ)) :=
          mul_le_mul hceil hceil (by positivity) (by positivity)
      _ = 25 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 25 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  exact_mod_cast hsq

end RandomTapes

end Papers.arxiv_2208_04216
