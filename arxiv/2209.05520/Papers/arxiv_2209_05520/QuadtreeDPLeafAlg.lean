module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeDPLeafCost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf-Cell Micro-DP and Expansion for the Arora–Asano Bounded-Tours DP

Implements the leaf-cell layer of the bottom-up `K`-color Arora–Asano dynamic program:
- `allListOf`, `allColorStates`: finite state-space enumerators bounding DP table cardinalities.
- `leafAssignStep`, `leafAssignTerms`: polynomial-time subset-sum micro-DP partitioning the
  terminals snapped to a single leaf cell across `K` colors with per-color demand `≤ maxDem`,
  together with soundness, completeness, and `ComputableInPolyTime` via `foldlWith_spec`.
- `leafColorOptions`, `expandLeafK`, `leafBoxEntries`: expands leaf assignments into canonical
  `K`-color `DPEntry` tables using `leafPairsNatCost` and `leafDetourWalks`, with
  `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Finite State-Space Enumerators (`allListOf`, `allColorStates`) -/

/-- All length-`k` lists with elements drawn from `pool`. -/
@[expose] def allListOf {α : Type} (pool : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => pool.flatMap fun x => (allListOf pool k).map (x :: ·)

theorem allListOf_length {α : Type} (pool : List α) (k : ℕ) :
    (allListOf pool k).length = pool.length ^ k := by
  induction k with
  | zero => simp [allListOf]
  | succ k ih =>
    simp only [allListOf, List.length_flatMap, List.length_map, ih]
    have hsum : (pool.map fun _ => pool.length ^ k).sum = pool.length * pool.length ^ k := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [hsum, pow_succ']

theorem mem_allListOf_iff {α : Type} {pool : List α} {k : ℕ} {l : List α} :
    l ∈ allListOf pool k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ pool := by
  induction k generalizing l with
  | zero =>
    simp only [allListOf, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [allListOf, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      obtain ⟨hlen, hall⟩ := ih.mp htl
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hall y hy'
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons x xs =>
        refine ⟨x, hall x List.mem_cons_self, xs, ih.mpr ⟨by simpa using hlen,
          fun y hy => hall y (List.mem_cons_of_mem x hy)⟩, rfl⟩

/-- Finite enumeration of all valid single-color DP states for parameters `(m0, rSide, maxDem)`. -/
@[expose] def allColorStates (m0 rSide maxDem : ℕ) : List ColorState :=
  (((0, false), []), 0) ::
  ((List.range (maxDem + 1)).map fun d => (((1, true), []), d)) ++
  ((allValidPairs m0 rSide).flatMap fun ps =>
    [false, true].flatMap fun hd =>
      (List.range (maxDem + 1)).map fun d => (((2, hd), ps), d))

theorem allColorStates_eq (m0 rSide maxDem : ℕ) :
    allColorStates m0 rSide maxDem =
      (((0, false), []), 0) ::
      ((List.range (maxDem + 1)).map fun d => (((1, true), []), d)) ++
      ((allValidPairs m0 rSide).flatMap fun ps =>
        [false, true].flatMap fun hd =>
          (List.range (maxDem + 1)).map fun d => (((2, hd), ps), d)) := rfl

theorem mem_allColorStates_zero (m0 rSide maxDem : ℕ) :
    ((((0, false), []), 0) : ColorState) ∈ allColorStates m0 rSide maxDem := by
  unfold allColorStates; simp

theorem mem_allColorStates_closed {m0 rSide maxDem d : ℕ} (hd : d ≤ maxDem) :
    ((((1, true), []), d) : ColorState) ∈ allColorStates m0 rSide maxDem := by
  unfold allColorStates
  refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩

theorem mem_allColorStates_open {m0 rSide maxDem d : ℕ} {hd : Bool} {ps : List (ℕ × ℕ)}
    (hps : ps ∈ allValidPairs m0 rSide) (hd_le : d ≤ maxDem) :
    ((((2, hd), ps), d) : ColorState) ∈ allColorStates m0 rSide maxDem := by
  unfold allColorStates
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨ps, hps, ?_⟩)
  refine List.mem_flatMap.mpr ⟨hd, by cases hd <;> simp, ?_⟩
  exact List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩

theorem allColorStates_length_le (m0 rSide maxDem : ℕ) :
    (allColorStates m0 rSide maxDem).length ≤
      1 + (maxDem + 1) + 2 * (allValidPairs m0 rSide).length * (maxDem + 1) := by
  unfold allColorStates
  simp only [List.length_append, List.length_cons, List.length_map, List.length_range,
    List.length_flatMap]
  have hflat : ((allValidPairs m0 rSide).map fun _ =>
      (([false, true] : List Bool).map fun _ => maxDem + 1).sum).sum =
      2 * (allValidPairs m0 rSide).length * (maxDem + 1) := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
    ring
  rw [hflat]; omega

/-! ### Leaf-Cell Micro-DP (`leafAssignStep`, `leafAssignTerms`) -/

/-- Key of a leaf-cell terminal assignment: `(hasTermPerColor, demandPerColor)`. -/
abbrev AssignKey := List Bool × List ℕ

/-- Entry of the leaf-cell micro-DP: `(key, (dummyCost, assignedTerminalsPerColor))`. -/
abbrev AssignEntry := AssignKey × (ℕ × List (List (Option ℕ)))

/-- Encoding of `AssignKey`. -/
abbrev encAssignKey : AssignKey ↪ List Bool := encPair (encList encBool) (encList encNat)

/-- Encoding of `AssignEntry`. -/
abbrev encAssignEntry : AssignEntry ↪ List Bool :=
  encPair encAssignKey (encPair encNat (encList (encList encOptionNat)))

/-- Initial leaf assignment table before processing any terminal in the cell. -/
@[expose] def leafAssignInit (K : ℕ) : List AssignEntry :=
  [((List.replicate K false, List.replicate K 0), (0, List.replicate K []))]

/-- One step of the leaf-cell micro-DP assigning terminal `(idx, dem)` to one of the `K` colors
while preserving per-color demand `≤ maxDem` and deduplicating by `(hasTerm, ds)`. -/
@[expose] def leafAssignStep (K maxDem : ℕ) (tbl : List AssignEntry) (it : ℕ × ℕ) :
    List AssignEntry :=
  dedupKeepMin (tbl.flatMap fun e =>
    (List.range K).flatMap fun c =>
      let d' := e.1.2.getD c 0 + it.2
      if d' ≤ maxDem then
        [((e.1.1.set c true, e.1.2.set c d'),
          (0, e.2.2.set c (some it.1 :: e.2.2.getD c [])))]
      else [])

/-- Leaf-cell micro-DP assigning all terminals `termsIn` in a leaf cell across `K` colors. -/
@[expose] def leafAssignTerms (K maxDem : ℕ) (termsIn : List (ℕ × ℕ)) : List AssignEntry :=
  termsIn.foldl (leafAssignStep K maxDem) (leafAssignInit K)

/-- Invariant maintained by `leafAssignTerms` over any prefix `consumed` of `termsIn`. -/
@[expose] def LeafAssignInv (K maxDem : ℕ) (consumed : List (ℕ × ℕ)) (tbl : List AssignEntry) :
    Prop :=
  (tbl.map Prod.fst).Nodup ∧
  ∀ e ∈ tbl,
    e.1.1.length = K ∧ e.1.2.length = K ∧ e.2.2.length = K ∧ e.2.1 = 0 ∧
    (∀ c < K,
      e.1.1.getD c false = !(e.2.2.getD c []).isEmpty ∧
      e.1.2.getD c 0 ≤ maxDem) ∧
    (∀ c ∈ e.2.2, ∀ o ∈ c, ∃ j ∈ consumed.map Prod.fst, o = some j) ∧
    e.2.2.flatten.Perm (consumed.map fun it => some it.1) ∧
    (∀ (demMap : ℕ → ℕ), (∀ it ∈ consumed, it.2 = demMap it.1) →
      ∀ c < K,
        e.1.2.getD c 0 = (((e.2.2.getD c []).filterMap id).map demMap).sum)

private theorem set_flatten_perm {α : Type*} (L : List (List α)) {c : ℕ} (hc : c < L.length)
    (a : α) :
    (L.set c (a :: L.getD c [])).flatten.Perm (a :: L.flatten) := by
  induction L generalizing c with
  | nil => simp at hc
  | cons hd tl ih =>
    cases c with
    | zero =>
      simp only [List.set_cons_zero, List.getD_cons_zero, List.flatten_cons, List.cons_append]
      exact List.Perm.refl _
    | succ c =>
      simp only [List.set_cons_succ, List.getD_cons_succ, List.flatten_cons]
      have h1 := (ih (by simpa using hc)).append_left hd
      exact h1.trans List.perm_middle

private theorem getD_set_self {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (x d : α) :
    (l.set i x).getD i d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

private theorem getD_set_ne {α : Type*} (l : List α) {i j : ℕ} (h : i ≠ j) (x d : α) :
    (l.set i x).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

private theorem getD_replicate_lt {α : Type*} (n : ℕ) (a d : α) {c : ℕ} (hc : c < n) :
    (List.replicate n a).getD c d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hc]

theorem leafAssignInit_inv (K maxDem : ℕ) : LeafAssignInv K maxDem [] (leafAssignInit K) := by
  refine ⟨by simp [leafAssignInit], fun e he => ?_⟩
  simp only [leafAssignInit, List.mem_singleton] at he
  subst he
  refine ⟨by simp, by simp, by simp, rfl, fun c hc => ?_, fun c hc o ho => ?_, by simp,
    fun _ _ c hc => ?_⟩
  · rw [getD_replicate_lt K false false hc, getD_replicate_lt K [] [] hc,
      getD_replicate_lt K 0 0 hc]
    simp
  · rw [List.mem_replicate] at hc; rw [hc.2] at ho; simp at ho
  · rw [getD_replicate_lt K 0 0 hc, getD_replicate_lt K [] [] hc]; simp

theorem leafAssignStep_inv {K maxDem : ℕ} {consumed : List (ℕ × ℕ)} {tbl : List AssignEntry}
    (hinv : LeafAssignInv K maxDem consumed tbl) (it : ℕ × ℕ) :
    LeafAssignInv K maxDem (consumed ++ [it]) (leafAssignStep K maxDem tbl it) := by
  unfold leafAssignStep
  refine ⟨nodup_map_fst_dedupKeepMin _, fun e he => ?_⟩
  have hmem := mem_dedupKeepMin_imp he
  rw [List.mem_flatMap] at hmem
  obtain ⟨e0, he0, hmem2⟩ := hmem
  rw [List.mem_flatMap] at hmem2
  obtain ⟨c0, hc0, hmem3⟩ := hmem2
  have hc0_lt : c0 < K := List.mem_range.mp hc0
  by_cases hle : e0.1.2.getD c0 0 + it.2 ≤ maxDem
  · simp only [hle, ↓reduceIte, List.mem_singleton] at hmem3
    subst hmem3
    obtain ⟨hl1, hl2, hl3, _, hcol, hmem_o, hfl, hdem⟩ := hinv.2 e0 he0
    have hget_w : e0.2.2.getD c0 [] = e0.2.2[c0]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    refine ⟨by simp [hl1], by simp [hl2], by simp [hl3], rfl, ?_, ?_, ?_, ?_⟩
    · intro c hc
      by_cases hcc : c = c0
      · subst hcc
        rw [getD_set_self _ (by omega), getD_set_self _ (by omega), getD_set_self _ (by omega)]
        exact ⟨by simp, hle⟩
      · rw [getD_set_ne _ (Ne.symm hcc), getD_set_ne _ (Ne.symm hcc), getD_set_ne _ (Ne.symm hcc)]
        exact hcol c hc
    · intro w hw o ho
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hw
      simp only [List.length_set] at hc
      by_cases hcc : c = c0
      · subst hcc
        simp only [List.getElem_set_self, List.mem_cons] at ho
        rcases ho with rfl | ho'
        · exact ⟨it.1, by simp, rfl⟩
        · rw [hget_w] at ho'
          obtain ⟨j, hj, hjeq⟩ := hmem_o _ (List.getElem_mem _) o ho'
          exact ⟨j, by simp [hj], hjeq⟩
      · simp only [List.getElem_set_ne (Ne.symm hcc)] at ho
        obtain ⟨j, hj, hjeq⟩ := hmem_o _ (List.getElem_mem _) o ho
        exact ⟨j, by simp [hj], hjeq⟩
    · have hperm1 := set_flatten_perm e0.2.2 (c := c0) (by omega) (some it.1)
      have hperm2 : (some it.1 :: e0.2.2.flatten).Perm
          ((consumed ++ [it]).map fun x => some x.1) := by
        rw [List.map_append, List.map_singleton]
        exact (hfl.cons (some it.1)).trans (by
          simpa using List.perm_append_comm (l₁ := [some it.1])
            (l₂ := consumed.map fun x => some x.1))
      exact hperm1.trans hperm2
    · intro demMap hdm c hc
      have hdm0 : ∀ x ∈ consumed, x.2 = demMap x.1 := fun x hx =>
        hdm x (List.mem_append_left _ hx)
      have hdm_it : it.2 = demMap it.1 := hdm it (by simp)
      by_cases hcc : c = c0
      · subst hcc
        rw [getD_set_self _ (by omega), getD_set_self _ (by omega),
          List.filterMap_cons_some (f := id) rfl, List.map_cons, List.sum_cons,
          hdem demMap hdm0 c hc, hdm_it, Nat.add_comm]
      · rw [getD_set_ne _ (Ne.symm hcc), getD_set_ne _ (Ne.symm hcc)]
        exact hdem demMap hdm0 c hc
  · simp only [hle, ↓reduceIte] at hmem3; simp at hmem3

theorem leafAssignTerms_inv (K maxDem : ℕ) (termsIn : List (ℕ × ℕ)) :
    LeafAssignInv K maxDem termsIn (leafAssignTerms K maxDem termsIn) := by
  unfold leafAssignTerms
  have hgen : ∀ (pre suf : List (ℕ × ℕ)) (tbl : List AssignEntry),
      LeafAssignInv K maxDem pre tbl →
      LeafAssignInv K maxDem (pre ++ suf) (suf.foldl (leafAssignStep K maxDem) tbl) := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro tbl h; simpa using h
    | cons a as ih =>
      intro tbl h
      simp only [List.foldl_cons]
      have h1 := leafAssignStep_inv h a
      have h2 := ih (pre ++ [a]) _ h1
      simpa [List.append_assoc] using h2
  simpa using hgen [] termsIn (leafAssignInit K) (leafAssignInit_inv K maxDem)

/-- Completeness of `leafAssignTerms`: any feasible `K`-color partition of `termsIn` (with per-color
demand `≤ maxDem`) has its exact `(hasTerm, ds)` key represented in `leafAssignTerms`. -/
theorem leafAssignTerms_complete {K maxDem : ℕ} {demMap : ℕ → ℕ} :
    ∀ (termsIn : List (ℕ × ℕ)) (visLists : List (List (Option ℕ))),
      (∀ it ∈ termsIn, it.2 = demMap it.1) →
      visLists.length = K →
      visLists.flatten.Perm (termsIn.map fun it => some it.1) →
      (∀ c < K, (((visLists.getD c []).filterMap id).map demMap).sum ≤ maxDem) →
      ∃ e ∈ leafAssignTerms K maxDem termsIn,
        e.1.1 = visLists.map (fun v => !v.isEmpty) ∧
        e.1.2 = visLists.map (fun v => ((v.filterMap id).map demMap).sum) := by
  have hgen : ∀ (suf : List (ℕ × ℕ)) (pre : List (ℕ × ℕ)) (tbl : List AssignEntry),
      LeafAssignInv K maxDem pre tbl →
      (∀ it ∈ pre ++ suf, it.2 = demMap it.1) →
      ∀ (visPre visSuf : List (List (Option ℕ))),
        visPre.length = K → visSuf.length = K →
        visPre.flatten.Perm (pre.map fun it => some it.1) →
        visSuf.flatten.Perm (suf.map fun it => some it.1) →
        (∀ c < K,
          ((((visPre.getD c []) ++ (visSuf.getD c [])).filterMap id).map demMap).sum ≤
            maxDem) →
        (∃ e ∈ tbl,
          e.1.1 = visPre.map (fun v => !v.isEmpty) ∧
          e.1.2 = visPre.map (fun v => ((v.filterMap id).map demMap).sum)) →
        ∃ e ∈ suf.foldl (leafAssignStep K maxDem) tbl,
          e.1.1 = (visPre.zipWith (· ++ ·) visSuf).map (fun v => !v.isEmpty) ∧
          e.1.2 = (visPre.zipWith (· ++ ·) visSuf).map
            (fun v => ((v.filterMap id).map demMap).sum) := by
    intro suf
    induction suf with
    | nil =>
      intro pre tbl _ _ visPre visSuf hlp hls _ hflS _ hex
      have hsuf_nil : ∀ w ∈ visSuf, w = [] := by
        have hfl0 : visSuf.flatten = [] := List.Perm.eq_nil (by simpa using hflS)
        exact List.flatten_eq_nil_iff.mp hfl0
      have hzip_eq : visPre.zipWith (· ++ ·) visSuf = visPre := by
        apply List.ext_getElem (by simp [hlp, hls])
        intro i h1 h2
        simp only [List.getElem_zipWith]
        rw [hsuf_nil _ (List.getElem_mem _), List.append_nil]
      simpa [hzip_eq] using hex
    | cons it rest ih =>
      intro pre tbl hinv hdm visPre visSuf hlp hls hflP hflS hdem_le ⟨e0, he0, he0_1, he0_2⟩
      have hmem_fl : some it.1 ∈ visSuf.flatten :=
        hflS.symm.mem_iff.mp (by simp)
      obtain ⟨w0, hw0_mem, hit_w0⟩ := List.mem_flatten.mp hmem_fl
      obtain ⟨c0, hc0_lt, hw0_eq⟩ := List.getElem_of_mem hw0_mem
      have hc0K : c0 < K := by omega
      obtain ⟨l1, l2, hw0_split⟩ := List.append_of_mem (hw0_eq ▸ hit_w0)
      let visPre' := visPre.set c0 (some it.1 :: visPre.getD c0 [])
      let visSuf' := visSuf.set c0 (l1 ++ l2)
      have hflP' : visPre'.flatten.Perm ((pre ++ [it]).map fun x => some x.1) := by
        have h1 := set_flatten_perm visPre (c := c0) (by omega) (some it.1)
        rw [List.map_append, List.map_singleton]
        exact h1.trans ((hflP.cons (some it.1)).trans (by
          simpa using List.perm_append_comm (l₁ := [some it.1])
            (l₂ := pre.map fun x => some x.1)))
      have hflS' : visSuf'.flatten.Perm (rest.map fun x => some x.1) := by
        have hrem : (some it.1 :: visSuf'.flatten).Perm visSuf.flatten := by
          have hset : visSuf'.set c0 (some it.1 :: visSuf'.getD c0 []) =
              visSuf.set c0 (some it.1 :: (l1 ++ l2)) := by
            dsimp only [visSuf']
            rw [List.set_set, getD_set_self _ hc0_lt]
          have hperm1 := set_flatten_perm visSuf' (c := c0) (by simp [visSuf', hls]; omega)
            (some it.1)
          rw [hset] at hperm1
          have hperm2 : (visSuf.set c0 (some it.1 :: (l1 ++ l2))).flatten.Perm visSuf.flatten := by
            have hgen_set : ∀ (L : List (List (Option ℕ))) (i : ℕ) (hi : i < L.length)
                (u : List (Option ℕ)), u.Perm L[i] → (L.set i u).flatten.Perm L.flatten := by
              intro L; induction L with
              | nil => intro i hi; simp at hi
              | cons x xs ihL =>
                intro i hi u hu
                cases i with
                | zero =>
                  simp only [List.set_cons_zero, List.flatten_cons]
                  exact hu.append_right _
                | succ i =>
                  simp only [List.set_cons_succ, List.flatten_cons]
                  exact (ihL i (by simpa using hi) u (by simpa using hu)).append_left x
            refine hgen_set visSuf c0 hc0_lt _ ?_
            rw [hw0_split]
            exact List.perm_middle.symm
          exact hperm1.symm.trans hperm2
        exact (List.perm_cons (some it.1)).mp (hrem.trans hflS)
      have hdm_it : it.2 = demMap it.1 := hdm it (by simp)
      have hget_suf0 : visSuf.getD c0 [] = visSuf[c0]'hc0_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc0_lt]; rfl
      have hget_pre0 : visPre.getD c0 [] = visPre[c0]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hcand_d_le : e0.1.2.getD c0 0 + it.2 ≤ maxDem := by
        have hget : e0.1.2.getD c0 0 =
            (((visPre.getD c0 []).filterMap id).map demMap).sum := by
          rw [he0_2, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : c0 < visPre.length), hget_pre0]
          rfl
        rw [hget, hdm_it]
        have htot := hdem_le c0 hc0K
        rw [List.filterMap_append, List.map_append, List.sum_append, hget_suf0] at htot
        have hit_mem : it.1 ∈ (visSuf[c0]'hc0_lt).filterMap id := by
          rw [hw0_split, List.filterMap_append, List.filterMap_cons_some (f := id) rfl]
          simp
        have hle_suf : demMap it.1 ≤ (((visSuf[c0]'hc0_lt).filterMap id).map demMap).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) (demMap it.1) (List.mem_map_of_mem hit_mem)
        omega
      let cand : AssignEntry :=
        ((e0.1.1.set c0 true, e0.1.2.set c0 (e0.1.2.getD c0 0 + it.2)),
          (0, e0.2.2.set c0 (some it.1 :: e0.2.2.getD c0 [])))
      have hcand_mem : cand ∈ tbl.flatMap fun e => (List.range K).flatMap fun c =>
          let d' := e.1.2.getD c 0 + it.2
          if d' ≤ maxDem then
            [((e.1.1.set c true, e.1.2.set c d'), (0, e.2.2.set c (some it.1 :: e.2.2.getD c [])))]
          else [] := by
        refine List.mem_flatMap.mpr
          ⟨e0, he0, List.mem_flatMap.mpr ⟨c0, List.mem_range.mpr hc0K, ?_⟩⟩
        simp only [hcand_d_le, ↓reduceIte, List.mem_singleton]; rfl
      obtain ⟨e1, he1_mem, he1_key, _⟩ := exists_dedupKeepMin_le hcand_mem
      have he1_k1 : e1.1.1 = visPre'.map (fun v => !v.isEmpty) := by
        rw [congrArg Prod.fst he1_key]; dsimp only [cand, visPre']
        rw [he0_1, List.map_set]; simp
      have he1_k2 : e1.1.2 = visPre'.map (fun v => ((v.filterMap id).map demMap).sum) := by
        rw [congrArg Prod.snd he1_key]; dsimp only [cand, visPre']
        have hget : e0.1.2.getD c0 0 =
            (((visPre.getD c0 []).filterMap id).map demMap).sum := by
          rw [he0_2, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : c0 < visPre.length), hget_pre0]
          rfl
        rw [hget, he0_2, List.map_set, hdm_it]
        congr 1
        rw [List.filterMap_cons_some (f := id) rfl, List.map_cons, List.sum_cons, Nat.add_comm]
      have hdem_le' : ∀ c < K,
          ((((visPre'.getD c []) ++ (visSuf'.getD c [])).filterMap id).map demMap).sum ≤
            maxDem := by
        intro c hc
        by_cases hcc : c = c0
        · subst hcc
          dsimp only [visPre', visSuf']
          rw [getD_set_self _ (by omega), getD_set_self _ hc0_lt]
          have hp : ((some it.1 :: visPre.getD c []) ++ (l1 ++ l2)).Perm
              (visPre.getD c [] ++ visSuf.getD c []) := by
            rw [hget_suf0, hw0_split, List.cons_append]
            exact List.perm_middle.symm.trans ((List.perm_middle.symm).append_left _)
          have hsum := ((hp.filterMap id).map demMap).sum_eq
          rw [hsum]; exact hdem_le c hc
        · dsimp only [visPre', visSuf']
          rw [getD_set_ne _ (Ne.symm hcc), getD_set_ne _ (Ne.symm hcc)]
          exact hdem_le c hc
      have hstep := ih (pre ++ [it]) (leafAssignStep K maxDem tbl it)
        (leafAssignStep_inv hinv it)
        (by intro x hx; exact hdm x (by simpa [List.append_assoc] using hx))
        visPre' visSuf' (by simp [visPre', hlp]) (by simp [visSuf', hls])
        hflP' hflS' hdem_le' ⟨e1, he1_mem, he1_k1, he1_k2⟩
      obtain ⟨eF, heF_mem, heF_1, heF_2⟩ := hstep
      refine ⟨eF, heF_mem, ?_, ?_⟩
      · rw [heF_1]; apply List.ext_getElem (by simp [visPre', visSuf', hlp, hls])
        intro c h1 h2
        simp only [List.getElem_map, List.getElem_zipWith]
        by_cases hcc : c = c0
        · subst hcc
          dsimp only [visPre', visSuf']
          simp only [List.getElem_set_self, List.cons_append, List.isEmpty_cons, Bool.not_false]
          rw [hw0_split]; simp
        · dsimp only [visPre', visSuf']
          simp only [List.getElem_set_ne (Ne.symm hcc)]
      · rw [heF_2]; apply List.ext_getElem (by simp [visPre', visSuf', hlp, hls])
        intro c h1 h2
        simp only [List.getElem_map, List.getElem_zipWith]
        by_cases hcc : c = c0
        · subst hcc
          dsimp only [visPre', visSuf']
          simp only [List.getElem_set_self]
          have hp : ((some it.1 :: visPre.getD c []) ++ (l1 ++ l2)).Perm
              (visPre[c]'(by omega) ++ visSuf[c]'hc0_lt) := by
            rw [hget_pre0, hw0_split, List.cons_append]
            exact List.perm_middle.symm.trans ((List.perm_middle.symm).append_left _)
          exact ((hp.filterMap id).map demMap).sum_eq
        · dsimp only [visPre', visSuf']
          simp only [List.getElem_set_ne (Ne.symm hcc)]
  intro termsIn visLists hdm hlen hfl hdem_le
  have hres := hgen termsIn [] (leafAssignInit K) (leafAssignInit_inv K maxDem)
    (by simpa using hdm) (List.replicate K []) visLists (by simp) hlen (by simp) hfl
    (by intro c hc; rw [getD_replicate_lt K [] [] hc, List.nil_append]; exact hdem_le c hc)
    ⟨((List.replicate K false, List.replicate K 0), (0, List.replicate K [])),
      by simp [leafAssignInit], by simp, by simp⟩
  have hzip :
      (List.replicate K ([] : List (Option ℕ))).zipWith (· ++ ·) visLists = visLists := by
    apply List.ext_getElem (by simp [hlen])
    intro c h1 h2; simp
  simpa [leafAssignTerms, hzip] using hres

private abbrev LeafAssignStepP := (ℕ × List AssignEntry) × (ℕ × ℕ)
private abbrev LeafAssignStepQ := LeafAssignStepP × AssignEntry
private abbrev LeafAssignP := ℕ × List (ℕ × ℕ)

private theorem computableInPolyTime_listSet_const {α : Type} (encA : α ↪ List Bool) (c : ℕ) :
    ComputableInPolyTime (fun p : List α × α => p.1.set c p.2)
      (encPair (encList encA) encA) (encList encA) := by
  let encL := encList encA
  let encIn := encPair encL encA
  induction c with
  | zero =>
    have hhd := (ComputableInPolyTime.head? encA).comp (ComputableInPolyTime.fst encL encA)
    have htl := (ComputableInPolyTime.listTail encA).comp (ComputableInPolyTime.fst encL encA)
    have hbody : ComputableInPolyTime
        (fun q : (List α × α) × α => q.1.2 :: q.1.1.tail)
        (encPair encIn encA) encL :=
      ComputableInPolyTime.cons'
        ((ComputableInPolyTime.snd encL encA).comp (ComputableInPolyTime.fst encIn encA))
        (htl.comp (ComputableInPolyTime.fst encIn encA))
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (p : List α × α) (_ : α) => p.2 :: p.1.tail)
      hhd (ComputableInPolyTime.const []) hbody
    exact computableInPolyTime_congr helim fun p => by
      rcases p with ⟨l, x⟩; cases l <;> rfl
  | succ c ih =>
    have hhd := (ComputableInPolyTime.head? encA).comp (ComputableInPolyTime.fst encL encA)
    have htl := (ComputableInPolyTime.listTail encA).comp (ComputableInPolyTime.fst encL encA)
    have hrec := ih.comp (htl.prod (ComputableInPolyTime.snd encL encA))
    have hbody : ComputableInPolyTime
        (fun q : (List α × α) × α => q.2 :: q.1.1.tail.set c q.1.2)
        (encPair encIn encA) encL :=
      ComputableInPolyTime.cons'
        (ComputableInPolyTime.snd encIn encA)
        (hrec.comp (ComputableInPolyTime.fst encIn encA))
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (p : List α × α) (hd : α) => hd :: p.1.tail.set c p.2)
      hhd (ComputableInPolyTime.const []) hbody
    exact computableInPolyTime_congr helim fun p => by
      rcases p with ⟨l, x⟩; cases l <;> rfl

private theorem computableInPolyTime_leafAssignStep (K : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List AssignEntry) × (ℕ × ℕ) => leafAssignStep K p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encAssignEntry)) (encPair encNat encNat))
      (encList encAssignEntry) := by
  let encIn := encPair (encPair encUnary (encList encAssignEntry)) (encPair encNat encNat)
  let encQ := encPair encIn encAssignEntry
  let perEFn : LeafAssignStepP → AssignEntry → List AssignEntry := fun p e =>
    (List.range K).flatMap fun c =>
      let d' := e.1.2.getD c 0 + p.2.2
      if d' ≤ p.1.1 then
        [((e.1.1.set c true, e.1.2.set c d'),
          (0, e.2.2.set c (some p.2.1 :: e.2.2.getD c [])))]
      else []
  have hper_e : ComputableInPolyTime (fun q : LeafAssignStepQ => perEFn q.1 q.2)
      encQ (encList encAssignEntry) := by
    refine ComputableInPolyTime.flatMapConst (List.range K) fun c _ => ?_
    have hmaxD : ComputableInPolyTime (fun q : LeafAssignStepQ => q.1.1.1) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (by fun_prop : ComputableInPolyTime (fun q : LeafAssignStepQ => q.1.1.1) encQ encUnary)
    have hidx : ComputableInPolyTime (fun q : LeafAssignStepQ => q.1.2.1) encQ encNat := by fun_prop
    have hitd : ComputableInPolyTime (fun q : LeafAssignStepQ => q.1.2.2) encQ encNat := by fun_prop
    have hne : ComputableInPolyTime (fun q : LeafAssignStepQ => q.2.1.1) encQ (encList encBool) :=
      by fun_prop
    have hds : ComputableInPolyTime (fun q : LeafAssignStepQ => q.2.1.2) encQ (encList encNat) := by
      fun_prop
    have hvs : ComputableInPolyTime (fun q : LeafAssignStepQ => q.2.2.2) encQ encWalks := by
      fun_prop
    have hdc := ComputableInPolyTime.listGetDWithInput hds (ComputableInPolyTime.const c) 0
    have hd' := ComputableInPolyTime.binary_add' hdc hitd
    have hcond := ComputableInPolyTime.binary_le' hd' hmaxD
    have hne' := (computableInPolyTime_listSet_const encBool c).comp
      (hne.prod (ComputableInPolyTime.const true))
    have hds' := (computableInPolyTime_listSet_const encNat c).comp (hds.prod hd')
    have hvc := ComputableInPolyTime.listGetDWithInput hvs (ComputableInPolyTime.const c) []
    have hsome := (ComputableInPolyTime.optionSome encNat).comp hidx
    have hvs' := (computableInPolyTime_listSet_const (encList encOptionNat) c).comp
      (hvs.prod (ComputableInPolyTime.cons' hsome hvc))
    have h0 : ComputableInPolyTime (fun _ : LeafAssignStepQ => (0 : ℕ)) encQ encNat :=
      ComputableInPolyTime.const 0
    have hentry := (hne'.prod hds').prod (h0.prod hvs')
    exact computableInPolyTime_congr
      (hcond.ite (ComputableInPolyTime.cons' hentry (ComputableInPolyTime.const []))
        (ComputableInPolyTime.const []))
      fun _ => by simp
  have htbl : ComputableInPolyTime (fun p : LeafAssignStepP => p.1.2) encIn
      (encList encAssignEntry) := by fun_prop
  have hraw := ComputableInPolyTime.flatMapWithInput (f := perEFn) htbl hper_e
  exact computableInPolyTime_congr
    ((computableInPolyTime_dedupKeepMin encAssignKey encWalks).comp hraw)
    fun _ => rfl

theorem computableInPolyTime_leafAssignTerms (K : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => leafAssignTerms K p.1 p.2)
      (encPair encUnary (encList (encPair encNat encNat)))
      (encList encAssignEntry) := by
  let encIn := encPair encUnary (encList (encPair encNat encNat))
  -- Polynomial bound on encoded size of any `LeafAssignInv` table
  let maxKeyCard : LeafAssignP → ℕ := fun p => 2 ^ K * (p.1 + 1) ^ K
  let entryBound : LeafAssignP → ℕ := fun p =>
    2 * (2 * (K * 5) + 1 + K * (2 * (p.1 + 1) + 1)) + 1 +
    (2 * 2 + 1 + K * (2 * (p.2.length * (2 * ((encIn p).length + 1) + 1)) + 1))
  let sizeBound : LeafAssignP → ℕ := fun p => maxKeyCard p * (2 * entryBound p + 1)
  have hlen_p1 : PolyBounded (fun p : LeafAssignP => (encIn p).length) (fun p => p.1) :=
    (ComputableInPolyTime.fst encUnary (encList (encPair encNat encNat))).polyBounded
  have hlen_p2 : PolyBounded (fun p : LeafAssignP => (encIn p).length) (fun p => p.2.length) :=
    ((ComputableInPolyTime.length (encPair encNat encNat)).comp
      (ComputableInPolyTime.snd encUnary (encList (encPair encNat encNat)))).polyBounded
  have hpoly_mkc : PolyBounded (fun p : LeafAssignP => (encIn p).length) maxKeyCard := by
    dsimp only [maxKeyCard]
    exact (PolyBounded.const (2 ^ K)).mul ((hlen_p1.add (PolyBounded.const 1)).pow K)
  have hpoly_eb : PolyBounded (fun p : LeafAssignP => (encIn p).length) entryBound := by
    dsimp only [entryBound]
    have h1 := ((PolyBounded.const 2).mul
      ((PolyBounded.const (2 * (K * 5) + 1)).add
        ((PolyBounded.const K).mul
          (((PolyBounded.const 2).mul (hlen_p1.add (PolyBounded.const 1))).add
            (PolyBounded.const 1))))).add (PolyBounded.const 1)
    have h2 := (PolyBounded.const (2 * 2 + 1)).add
      ((PolyBounded.const K).mul
        (((PolyBounded.const 2).mul
          (hlen_p2.mul (((PolyBounded.const 2).mul
            (PolyBounded.self.add (PolyBounded.const 1))).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1)))
    exact h1.add h2
  have hpoly_sz : PolyBounded (fun p : LeafAssignP => (encIn p).length) sizeBound :=
    hpoly_mkc.mul (((PolyBounded.const 2).mul hpoly_eb).add (PolyBounded.const 1))
  refine (ComputableInPolyTime.foldlWith_spec
    (par := fun p : LeafAssignP => p.1)
    (list := fun p : LeafAssignP => p.2)
    (init := fun _ : LeafAssignP => leafAssignInit K)
    (step := fun maxDem tbl it => leafAssignStep K maxDem tbl it)
    (ComputableInPolyTime.fst encUnary (encList (encPair encNat encNat)))
    (ComputableInPolyTime.snd encUnary (encList (encPair encNat encNat)))
    (ComputableInPolyTime.const (leafAssignInit K))
    (computableInPolyTime_leafAssignStep K)
    (fun p consumed tbl => LeafAssignInv K p.1 consumed tbl)
    (fun p => leafAssignInit_inv K p.1)
    (fun _ _ _ it _ hinv => leafAssignStep_inv hinv it)
    hpoly_sz ?_).1
  intro p consumed tbl hpref hinv
  -- 1. Bound `tbl.length ≤ maxKeyCard p`
  have hpool : ∀ k ∈ tbl.map Prod.fst,
      k ∈ (allListOf [false, true] K).flatMap fun bs =>
        (allListOf (List.range (p.1 + 1)) K).map fun ds => (bs, ds) := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hl1, hl2, _, _, hcol, _, _, _⟩ := hinv.2 e he
    refine List.mem_flatMap.mpr
      ⟨e.1.1, mem_allListOf_iff.mpr ⟨hl1, fun b _ => by cases b <;> simp⟩,
      List.mem_map.mpr ⟨e.1.2, mem_allListOf_iff.mpr ⟨hl2, fun d hd => ?_⟩, rfl⟩⟩
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hd
    have hget : e.1.2[c]'hc = e.1.2.getD c 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
    exact List.mem_range.mpr (by have := (hcol c (by omega)).2; omega)
  have htbl_len : tbl.length ≤ maxKeyCard p := by
    have h1 := nodup_length_le_of_subset hinv.1 hpool
    rw [List.length_map] at h1
    have h2 : ((allListOf [false, true] K).flatMap fun bs =>
        (allListOf (List.range (p.1 + 1)) K).map fun ds => (bs, ds)).length = maxKeyCard p := by
      rw [List.length_flatMap]
      have hmap : ∀ bs : List Bool,
          ((allListOf (List.range (p.1 + 1)) K).map fun ds => (bs, ds)).length =
          (p.1 + 1) ^ K := fun _ => by simp [allListOf_length]
      simp only [hmap, List.map_const', List.sum_replicate, smul_eq_mul, allListOf_length]
      rfl
    omega
  -- 2. Bound each entry's encoded length by `entryBound p`
  have hentry_le : ∀ e ∈ tbl, (encAssignEntry e).length ≤ entryBound p := by
    intro e he
    obtain ⟨hl1, hl2, hl3, hcost0, hcol, hmem_o, hfl, _⟩ := hinv.2 e he
    have hne_len : (encList encBool e.1.1).length ≤ K * 5 := by
      have h1 := length_encList_le_mul encBool e.1.1 2 (fun b _ => by cases b <;> decide)
      rw [hl1] at h1; exact h1
    have hds_len : (encList encNat e.1.2).length ≤ K * (2 * (p.1 + 1) + 1) := by
      have h1 := length_encList_le_mul encNat e.1.2 (p.1 + 1) fun d hd => by
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hd
        have hget : e.1.2[c]'hc = e.1.2.getD c 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
        have := (hcol c (by omega)).2
        have := length_encNat_le_add_one (e.1.2[c]'hc)
        omega
      rw [hl2] at h1; exact h1
    have hcost_len : (encNat e.2.1).length ≤ 2 := by
      rw [hcost0]; exact (length_encNat_le_add_one 0).trans (by omega)
    have hws_len : (encWalks e.2.2).length ≤
        K * (2 * (p.2.length * (2 * ((encIn p).length + 1) + 1)) + 1) := by
      have hsub_fl : ∀ (L : List (List (Option ℕ))) (w : List (Option ℕ)),
          w ∈ L → w.length ≤ L.flatten.length := by
        intro L; induction L with
        | nil => intro _ hw; simp at hw
        | cons a as ihL =>
          intro w hw
          simp only [List.flatten_cons, List.length_append]
          rcases List.mem_cons.mp hw with rfl | hw'
          · omega
          · have := ihL w hw'; omega
      have h1 := length_encList_le_mul (encList encOptionNat) e.2.2
        (p.2.length * (2 * ((encIn p).length + 1) + 1)) fun w hw => by
        have hw_len : w.length ≤ p.2.length := by
          have hsub := hsub_fl e.2.2 w hw
          have hfl_len : e.2.2.flatten.length = consumed.length := by
            simpa using hfl.length_eq
          have hpre_len := hpref.length_le
          omega
        have ho_len : ∀ o ∈ w, (encOptionNat o).length ≤ (encIn p).length + 1 :=
            fun o ho => by
          refine length_encOption_le encNat o (encIn p).length fun j hj => ?_
          obtain ⟨j', hj', heq⟩ := hmem_o w hw o ho
          rw [hj] at heq; injection heq with hjj; subst hjj
          obtain ⟨it, hit_c, rfl⟩ := List.mem_map.mp hj'
          have hit_p : it ∈ p.2 := hpref.subset hit_c
          have hit_len :
              (encPair encNat encNat it).length ≤
                (encList (encPair encNat encNat) p.2).length := by
            rw [length_encList]
            have hle := List.single_le_sum (fun _ _ => Nat.zero_le _)
              (2 * (encPair encNat encNat it).length + 1)
              (List.mem_map_of_mem (f := fun a => 2 * (encPair encNat encNat a).length + 1) hit_p)
            omega
          have hfst_le : (encNat it.1).length ≤ (encPair encNat encNat it).length := by
            simp only [length_encPair]; omega
          have hsnd_le : (encList (encPair encNat encNat) p.2).length ≤ (encIn p).length := by
            simp only [encIn, length_encPair]; omega
          omega
        exact (length_encList_le_mul encOptionNat w ((encIn p).length + 1) ho_len).trans
          (Nat.mul_le_mul_right _ hw_len)
      rw [hl3] at h1; exact h1
    change (encList (encList encOptionNat) e.2.2).length ≤ _ at hws_len
    simp only [encAssignEntry, encAssignKey, length_encPair, entryBound]
    omega
  exact (length_encList_le_mul encAssignEntry tbl (entryBound p) hentry_le).trans
    (Nat.mul_le_mul_right _ htbl_len)

/-! ### Leaf-Cell Expansion (`leafColorOptions`, `expandLeafK`, `leafBoxEntries`) -/

/-- Single-color leaf-cell options given `isDepot`, `hasTerm`, total cell demand `d`, and assigned
terminals `vis`. -/
@[expose] def leafColorOptions (prec m0 : ℕ) (b : DBox) (allVP : List (List (ℕ × ℕ)))
    (isDepot hasTerm : Bool) (d : ℕ) (vis : List (Option ℕ)) :
    List (ColorState × (ℕ × List (List (Option ℕ)))) :=
  if isDepot then
    let vis' := none :: vis
    ((((1, true), []), d), (0, [vis'])) ::
      allVP.map fun ps =>
        ((((2, true), ps), d),
          (leafPairsNatCost prec m0 b ps true, leafDetourWalks prec m0 b ps true vis'))
  else if !hasTerm then
    ((((0, false), []), 0), (0, [])) ::
      allVP.map fun ps =>
        ((((2, false), ps), 0),
          (leafPairsNatCost prec m0 b ps false, leafDetourWalks prec m0 b ps false []))
  else
    allVP.map fun ps =>
      ((((2, false), ps), d),
        (leafPairsNatCost prec m0 b ps true, leafDetourWalks prec m0 b ps true vis))

theorem leafColorOptions_eq (prec m0 : ℕ) (b : DBox) (allVP : List (List (ℕ × ℕ)))
    (isDepot hasTerm : Bool) (d : ℕ) (vis : List (Option ℕ)) :
    leafColorOptions prec m0 b allVP isDepot hasTerm d vis =
      if isDepot then
        let vis' := none :: vis
        ((((1, true), []), d), (0, [vis'])) ::
          allVP.map fun ps =>
            ((((2, true), ps), d),
              (leafPairsNatCost prec m0 b ps true, leafDetourWalks prec m0 b ps true vis'))
      else if !hasTerm then
        ((((0, false), []), 0), (0, [])) ::
          allVP.map fun ps =>
            ((((2, false), ps), 0),
              (leafPairsNatCost prec m0 b ps false, leafDetourWalks prec m0 b ps false []))
      else
        allVP.map fun ps =>
          ((((2, false), ps), d),
            (leafPairsNatCost prec m0 b ps true, leafDetourWalks prec m0 b ps true vis)) := rfl

/-- Expands a `K`-color leaf terminal assignment into `K`-color `DPEntry` tuples by recursing on
the constant color count `K`. -/
@[expose] def expandLeafK (prec m0 : ℕ) (b : DBox) (allVP : List (List (ℕ × ℕ)))
    (isDepot : Bool) : ℕ → List Bool → List ℕ → List (List (Option ℕ)) → List DPEntry
  | 0, _, _, _ => [([], (0, []))]
  | k + 1, bs, ds, vs =>
    let opts := leafColorOptions prec m0 b allVP isDepot (bs.headD false) (ds.headD 0) (vs.headD [])
    let rest := expandLeafK prec m0 b allVP isDepot k bs.tail ds.tail vs.tail
    opts.flatMap fun o => rest.map fun r => (o.1 :: r.1, (o.2.1 + r.2.1, o.2.2 :: r.2.2))

@[simp] theorem expandLeafK_zero (prec m0 : ℕ) (b : DBox) (allVP : List (List (ℕ × ℕ)))
    (isDepot : Bool) (bs : List Bool) (ds : List ℕ) (vs : List (List (Option ℕ))) :
    expandLeafK prec m0 b allVP isDepot 0 bs ds vs = [([], (0, []))] := rfl

theorem expandLeafK_succ (prec m0 : ℕ) (b : DBox) (allVP : List (List (ℕ × ℕ)))
    (isDepot : Bool) (k : ℕ) (bs : List Bool) (ds : List ℕ) (vs : List (List (Option ℕ))) :
    expandLeafK prec m0 b allVP isDepot (k + 1) bs ds vs =
      let opts := leafColorOptions prec m0 b allVP isDepot
        (bs.headD false) (ds.headD 0) (vs.headD [])
      let rest := expandLeafK prec m0 b allVP isDepot k bs.tail ds.tail vs.tail
      opts.flatMap fun o => rest.map fun r => (o.1 :: r.1, (o.2.1 + r.2.1, o.2.2 :: r.2.2)) := rfl

/-- Builds the deduplicated `K`-color DP table for leaf cell `b`. -/
@[expose] def leafBoxEntries (K rSide prec m0 maxDem : ℕ) (depotCell : ℕ × ℕ)
    (items : List ((ℕ × ℕ) × (ℕ × ℕ))) (b : DBox) : List DPEntry :=
  let termsIn := (items.filter fun it => decide (it.1 = b.1)).map Prod.snd
  let assigns := leafAssignTerms K maxDem termsIn
  let allVP := allValidPairs m0 rSide
  let isDep := decide (b.1 = depotCell)
  dedupKeepMin (assigns.flatMap fun a => expandLeafK prec m0 b allVP isDep K a.1.1 a.1.2 a.2.2)

theorem leafBoxEntries_eq (K rSide prec m0 maxDem : ℕ) (depotCell : ℕ × ℕ)
    (items : List ((ℕ × ℕ) × (ℕ × ℕ))) (b : DBox) :
    leafBoxEntries K rSide prec m0 maxDem depotCell items b =
      let termsIn := (items.filter fun it => decide (it.1 = b.1)).map Prod.snd
      let assigns := leafAssignTerms K maxDem termsIn
      let allVP := allValidPairs m0 rSide
      let isDep := decide (b.1 = depotCell)
      dedupKeepMin
        (assigns.flatMap fun a => expandLeafK prec m0 b allVP isDep K a.1.1 a.1.2 a.2.2) := rfl

private abbrev LeafOptP :=
  ((ℕ × ℕ) × (DBox × List (List (ℕ × ℕ)))) × ((Bool × Bool) × (ℕ × List (Option ℕ)))
private abbrev LeafOptQ := LeafOptP × List (ℕ × ℕ)
private abbrev ExpandLeafP := (((ℕ × ℕ) × (DBox × List (List (ℕ × ℕ)))) × Bool) ×
  ((List Bool × List ℕ) × List (List (Option ℕ)))
private abbrev LeafBoxP := (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))) × DBox

private theorem computableInPolyTime_leafColorOptions :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (List (ℕ × ℕ)))) ×
          ((Bool × Bool) × (ℕ × List (Option ℕ))) =>
        leafColorOptions p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encNat encNat)
        (encPair encDBox (encList (encList (encPair encNat encNat)))))
        (encPair (encPair encBool encBool) (encPair encNat (encList encOptionNat))))
      (encList (encPair encColorState (encPair encNat encWalks))) := by
  let encPairs := encList (encPair encNat encNat)
  let encCfg := encPair (encPair encNat encNat) (encPair encDBox (encList encPairs))
  let encA := encPair (encPair encBool encBool) (encPair encNat (encList encOptionNat))
  let encIn := encPair encCfg encA
  let encOut := encPair encColorState (encPair encNat encWalks)
  let encQ := encPair encIn encPairs
  have hvp : ComputableInPolyTime (fun p : LeafOptP => p.1.2.2) encIn (encList encPairs) := by
    fun_prop
  have hisDep : ComputableInPolyTime (fun p : LeafOptP => p.2.1.1) encIn encBool := by fun_prop
  have hnotHT : ComputableInPolyTime (fun p : LeafOptP => !p.2.1.2) encIn encBool := by fun_prop
  have hd : ComputableInPolyTime (fun p : LeafOptP => p.2.2.1) encIn encNat := by fun_prop
  have hvis : ComputableInPolyTime (fun p : LeafOptP => p.2.2.2) encIn (encList encOptionNat) := by
    fun_prop
  have mkOpen : ∀ (hdFlag visFlag : Bool)
      (hdVal : LeafOptQ → ℕ) (hvisVal : LeafOptQ → List (Option ℕ)),
      ComputableInPolyTime hdVal encQ encNat →
      ComputableInPolyTime hvisVal encQ (encList encOptionNat) →
      ComputableInPolyTime
        (fun p : LeafOptP =>
          p.1.2.2.map fun ps =>
            ((((2, hdFlag), ps), hdVal (p, ps)),
              (leafPairsNatCost p.1.1.1 p.1.1.2 p.1.2.1 ps visFlag,
                leafDetourWalks p.1.1.1 p.1.1.2 p.1.2.1 ps visFlag (hvisVal (p, ps)))))
        encIn (encList encOut) := fun hdFlag visFlag hdVal hvisVal hdv hvv => by
    have hpm : ComputableInPolyTime (fun q : LeafOptQ => q.1.1.1) encQ (encPair encNat encNat) := by
      fun_prop
    have hbx : ComputableInPolyTime (fun q : LeafOptQ => q.1.1.2.1) encQ encDBox := by fun_prop
    have hps : ComputableInPolyTime (fun q : LeafOptQ => q.2) encQ encPairs := by fun_prop
    have hcfg := hpm.prod (hbx.prod hps)
    have hcost := computableInPolyTime_leafPairsNatCost.comp
      (hcfg.prod (ComputableInPolyTime.const visFlag))
    have hwalks := computableInPolyTime_leafDetourWalks.comp
      (hcfg.prod ((ComputableInPolyTime.const visFlag).prod hvv))
    have hst : ComputableInPolyTime
        (fun q : LeafOptQ => ((((2, hdFlag), q.2), hdVal q) : ColorState)) encQ encColorState :=
      (((ComputableInPolyTime.const (2, hdFlag)).prod hps).prod hdv)
    exact ComputableInPolyTime.mapWithInput hvp (hst.prod (hcost.prod hwalks))
  have hopenDep := mkOpen true true (fun q => q.1.2.2.1) (fun q => none :: q.1.2.2.2)
    (by fun_prop)
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const none) (by fun_prop))
  have hclosedDep : ComputableInPolyTime
      (fun p : LeafOptP => ((((1, true), []), p.2.2.1), (0, [none :: p.2.2.2])))
      encIn encOut :=
    (((ComputableInPolyTime.const ((1, true), ([] : List (ℕ × ℕ)))).prod hd).prod
      ((ComputableInPolyTime.const 0).prod
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.cons' (ComputableInPolyTime.const none) hvis)
          (ComputableInPolyTime.const []))))
  have hbr1 := ComputableInPolyTime.cons' hclosedDep hopenDep
  have hopenZero := mkOpen false false (fun _ => 0) (fun _ => [])
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.const [])
  have hbr2 := ComputableInPolyTime.cons'
    (ComputableInPolyTime.const ((((0, false), []), 0), (0, []))) hopenZero
  have hbr3 := mkOpen false true (fun q => q.1.2.2.1) (fun q => q.1.2.2.2)
    (by fun_prop) (by fun_prop)
  exact computableInPolyTime_congr (hisDep.ite hbr1 (hnotHT.ite hbr2 hbr3)) fun _ => rfl

private theorem computableInPolyTime_expandLeafK (K : ℕ) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (DBox × List (List (ℕ × ℕ)))) × Bool) ×
          ((List Bool × List ℕ) × List (List (Option ℕ))) =>
        expandLeafK p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 K p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair (encPair encNat encNat)
        (encPair encDBox (encList (encList (encPair encNat encNat))))) encBool)
        (encPair encAssignKey encWalks))
      (encList encDPEntry) := by
  let encPairs := encList (encPair encNat encNat)
  let encCfg := encPair (encPair encNat encNat) (encPair encDBox (encList encPairs))
  let encIn := encPair (encPair encCfg encBool) (encPair encAssignKey encWalks)
  induction K with
  | zero =>
    exact computableInPolyTime_congr
      (ComputableInPolyTime.const [(([] : List ColorState), (0, []))])
      fun _ => rfl
  | succ k ih =>
    have hcfg : ComputableInPolyTime (fun p : ExpandLeafP => p.1.1) encIn encCfg := by fun_prop
    have hdep : ComputableInPolyTime (fun p : ExpandLeafP => p.1.2) encIn encBool := by fun_prop
    have hbs : ComputableInPolyTime (fun p : ExpandLeafP => p.2.1.1) encIn (encList encBool) := by
      fun_prop
    have hds : ComputableInPolyTime (fun p : ExpandLeafP => p.2.1.2) encIn (encList encNat) := by
      fun_prop
    have hvs : ComputableInPolyTime (fun p : ExpandLeafP => p.2.2) encIn encWalks := by fun_prop
    have hhd_b := ComputableInPolyTime.listGetDWithInput hbs (ComputableInPolyTime.const 0) false
    have hhd_d := ComputableInPolyTime.listGetDWithInput hds (ComputableInPolyTime.const 0) 0
    have hhd_v := ComputableInPolyTime.listGetDWithInput hvs (ComputableInPolyTime.const 0) []
    have hopts : ComputableInPolyTime
        (fun p : ExpandLeafP =>
          leafColorOptions p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2
            (p.2.1.1.headD false) (p.2.1.2.headD 0) (p.2.2.headD []))
        encIn (encList (encPair encColorState (encPair encNat encWalks))) :=
      computableInPolyTime_congr
        (computableInPolyTime_leafColorOptions.comp
          (hcfg.prod ((hdep.prod hhd_b).prod (hhd_d.prod hhd_v))))
        fun p => by
          dsimp only [Function.comp_apply]
          congr 1 <;>
            first | (cases p.2.1.1 <;> rfl) | (cases p.2.1.2 <;> rfl) | (cases p.2.2 <;> rfl)
    have hrest : ComputableInPolyTime
        (fun p : ExpandLeafP =>
          expandLeafK p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 k
            p.2.1.1.tail p.2.1.2.tail p.2.2.tail)
        encIn (encList encDPEntry) :=
      ih.comp
        ((ComputableInPolyTime.fst (encPair encCfg encBool) (encPair encAssignKey encWalks)).prod
        ((((ComputableInPolyTime.listTail encBool).comp hbs).prod
          ((ComputableInPolyTime.listTail encNat).comp hds)).prod
          ((ComputableInPolyTime.listTail (encList encOptionNat)).comp hvs)))
    let encOpt := encPair encColorState (encPair encNat encWalks)
    let encPO := encPair encIn encOpt
    let encPOR := encPair encPO encDPEntry
    let combFn : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) →
        DPEntry → DPEntry := fun po r =>
      (po.2.1 :: r.1, (po.2.2.1 + r.2.1, po.2.2.2 :: r.2.2))
    have hcomb : ComputableInPolyTime
        (fun q : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) × DPEntry =>
          combFn q.1 q.2)
        encPOR encDPEntry := by
      have ho1 : ComputableInPolyTime
          (fun q : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) × DPEntry =>
            q.1.2.1)
          encPOR encColorState := by fun_prop
      have hr1 : ComputableInPolyTime
          (fun q : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) × DPEntry => q.2.1)
          encPOR (encList encColorState) := by fun_prop
      have ho2 : ComputableInPolyTime
          (fun q : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) × DPEntry =>
            q.1.2.2.1)
          encPOR encNat := by fun_prop
      have hr2 : ComputableInPolyTime
          (fun q : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) × DPEntry =>
            q.2.2.1)
          encPOR encNat := by fun_prop
      have ho3 : ComputableInPolyTime
          (fun q : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) × DPEntry =>
            q.1.2.2.2)
          encPOR encWalks := by fun_prop
      have hr3 : ComputableInPolyTime
          (fun q : (ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ))))) × DPEntry =>
            q.2.2.2)
          encPOR (encList encWalks) := by fun_prop
      exact (ComputableInPolyTime.cons' ho1 hr1).prod
        ((ComputableInPolyTime.binary_add' ho2 hr2).prod
          (ComputableInPolyTime.cons' ho3 hr3))
    let innerFn : ExpandLeafP → (ColorState × (ℕ × List (List (Option ℕ)))) → List DPEntry :=
      fun p o =>
        (expandLeafK p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 k
          p.2.1.1.tail p.2.1.2.tail p.2.2.tail).map fun r => combFn (p, o) r
    have hinner : ComputableInPolyTime
        (fun q : ExpandLeafP × (ColorState × (ℕ × List (List (Option ℕ)))) => innerFn q.1 q.2)
        encPO (encList encDPEntry) :=
      computableInPolyTime_congr
        (ComputableInPolyTime.mapWithInput (f := combFn)
          (hrest.comp (ComputableInPolyTime.fst encIn encOpt)) hcomb)
        fun _ => rfl
    exact computableInPolyTime_congr
      (ComputableInPolyTime.flatMapWithInput (f := innerFn) hopts hinner)
      fun _ => rfl

theorem computableInPolyTime_leafBoxEntries (K rSide : ℕ) :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) ×
          ((ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))) × DBox =>
        leafBoxEntries K rSide p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair encNat encUnary) encUnary)
        (encPair (encPair encNat encNat)
          (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))
        encDBox)
      (encList encDPEntry) := by
  let encItem := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encIn := encPair (encPair (encPair (encPair encNat encUnary) encUnary)
    (encPair (encPair encNat encNat) (encList encItem))) encDBox
  have hprec : ComputableInPolyTime (fun p : LeafBoxP => p.1.1.1.1) encIn encNat := by fun_prop
  have hm0U : ComputableInPolyTime (fun p : LeafBoxP => p.1.1.1.2) encIn encUnary := by fun_prop
  have hm0B : ComputableInPolyTime (fun p : LeafBoxP => p.1.1.1.2) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hm0U
  have hmaxD : ComputableInPolyTime (fun p : LeafBoxP => p.1.1.2) encIn encUnary := by fun_prop
  have hdepC : ComputableInPolyTime (fun p : LeafBoxP => p.1.2.1) encIn (encPair encNat encNat) :=
    by fun_prop
  have hitems : ComputableInPolyTime (fun p : LeafBoxP => p.1.2.2) encIn (encList encItem) := by
    fun_prop
  have hbx : ComputableInPolyTime (fun p : LeafBoxP => p.2) encIn encDBox := by fun_prop
  have hcell : ComputableInPolyTime (fun p : LeafBoxP => p.2.1) encIn (encPair encNat encNat) := by
    fun_prop
  have hterms : ComputableInPolyTime
      (fun p : LeafBoxP => (p.1.2.2.filter fun it => decide (it.1 = p.2.1)).map Prod.snd)
      encIn (encList (encPair encNat encNat)) := by
    have htest : ComputableInPolyTime
        (fun q : LeafBoxP × ((ℕ × ℕ) × (ℕ × ℕ)) => decide (q.2.1 = q.1.2.1))
        (encPair encIn encItem) encBool :=
      ComputableInPolyTime.decide_eq'
        (by fun_prop : ComputableInPolyTime (fun q : LeafBoxP × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.1)
          (encPair encIn encItem) (encPair encNat encNat))
        (by fun_prop : ComputableInPolyTime (fun q : LeafBoxP × ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.2.1)
          (encPair encIn encItem) (encPair encNat encNat))
    exact (ComputableInPolyTime.map (ComputableInPolyTime.snd (encPair encNat encNat)
      (encPair encNat encNat))).comp
      (ComputableInPolyTime.filterWithInput hitems htest)
  have hassigns := (computableInPolyTime_leafAssignTerms K).comp (hmaxD.prod hterms)
  have hallVP := (computableInPolyTime_allValidPairs rSide).comp hm0U
  have hisDep := ComputableInPolyTime.decide_eq' hcell hdepC
  have hbase := ((hprec.prod hm0B).prod (hbx.prod hallVP)).prod hisDep
  let expFn : LeafBoxP → AssignEntry → List DPEntry := fun p a =>
    expandLeafK p.1.1.1.1 p.1.1.1.2 p.2 (allValidPairs p.1.1.1.2 rSide)
      (decide (p.2.1 = p.1.2.1)) K a.1.1 a.1.2 a.2.2
  have hexpStep : ComputableInPolyTime (fun q : LeafBoxP × AssignEntry => expFn q.1 q.2)
      (encPair encIn encAssignEntry) (encList encDPEntry) :=
    computableInPolyTime_congr
      ((computableInPolyTime_expandLeafK K).comp
        ((hbase.comp (ComputableInPolyTime.fst encIn encAssignEntry)).prod
          (((ComputableInPolyTime.fst encAssignKey (encPair encNat encWalks)).comp
              (ComputableInPolyTime.snd encIn encAssignEntry)).prod
            ((ComputableInPolyTime.snd encNat encWalks).comp
              ((ComputableInPolyTime.snd encAssignKey (encPair encNat encWalks)).comp
                (ComputableInPolyTime.snd encIn encAssignEntry))))))
      fun _ => rfl
  have hexp := ComputableInPolyTime.flatMapWithInput (f := expFn) hassigns hexpStep
  exact computableInPolyTime_congr
    ((computableInPolyTime_dedupKeepMin (encList encColorState) (encList encWalks)).comp hexp)
    fun _ => rfl

end Papers.arxiv_2209_05520
